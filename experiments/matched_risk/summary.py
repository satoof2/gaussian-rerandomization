"""Aggregate saved risks, pairing by replication before computing intervals."""
import csv
from collections import defaultdict
from functools import lru_cache
from math import sqrt
from statistics import mean, stdev

from scipy.stats import t

from experiments.matched_risk.run import FAMILIES, H2, HERE, write

PAIRS = (("joint", "floor"), ("sum", "floor"), ("joint", "sum"))
METRICS = ("bias", "bias2", "variance", "mse", "cross")


@lru_cache(None)
def critical(n):
    return float(t.ppf(.975, n-1)) / sqrt(n)


def interval(values):
    n = len(values)
    avg = mean(values) if n else None
    if n < 2:
        return avg, None, None
    radius = critical(n) * stdev(values)
    return avg, avg-radius, avg+radius


def summarize(rows):
    groups = defaultdict(dict)
    for row in rows:
        key = row["margin"], row["model"], row["estimator"]
        idx = row["seed"], row["family"]
        if idx in groups[key]:
            raise ValueError((key, idx))
        groups[key][idx] = row
    means, pairs = [], []
    for (margin, model, est), group in groups.items():
        info = dict(margin=margin, model=model, estimator=est)
        seeds = sorted({s for s, _ in group})
        for family in FAMILIES:
            data = [group[s, family] for s in seeds]
            avg = {k: mean(float(r[k]) for r in data) if data[0][k] != "" else None
                   for k in METRICS}
            means.append(dict(info, family=family, n=len(data), **avg,
                              point=sum(int(r["point"]) for r in data),
                              interval=sum(int(r["interval"]) for r in data)))
        for left, right in PAIRS:
            both = [(group[s, left], group[s, right]) for s in seeds]
            for subset in ("all", "point", "interval"):
                kept = [(a, b) for a, b in both if subset == "all" or int(a[subset]) and int(b[subset])]
                for metric in METRICS:
                    if both[0][0][metric] == "":
                        continue
                    delta, lo, hi = interval([float(a[metric])-float(b[metric]) for a, b in kept])
                    small = zero = None
                    if lo is not None:
                        zero = lo <= 0 <= hi
                        if metric == "mse":
                            small = max(abs(lo), abs(hi)) <= .01*H2
                    pairs.append(dict(info, left=left, right=right, subset=subset,
                                      metric=metric, n=len(kept), delta=delta,
                                      lo=lo, hi=hi, includes_zero=zero, small=small))
    return means, pairs


if __name__ == "__main__":
    with (HERE / "results.csv").open() as src:
        means, pairs = summarize(csv.DictReader(src))
    write(HERE / "means.csv", means)
    write(HERE / "paired.csv", pairs)
