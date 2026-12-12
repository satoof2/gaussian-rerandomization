"""Rebuild tables from the saved repetitions without drawing assignments."""
import csv
from itertools import combinations
import json

import numpy as np
from scipy.stats import t

from .run import ROOT, SEEDS, TAU

METRICS = ("F", "V", "L", "mu2")


def describe(values):
    n = len(values)
    mean = np.mean(values) if n else None
    sd = np.std(values, ddof=1) if n >= 2 else None
    lo = hi = None
    if n >= 2:
        radius = t.ppf(.975, n-1) * sd / np.sqrt(n)
        lo, hi = mean - radius, mean + radius
    return dict(mean=mean, sd=sd, lo=lo, hi=hi)


def components(a, b):
    """Repeated evaluations, conditionally independent given the fitted rule."""
    within = np.mean((np.asarray(a) - b)**2) / 2 if len(a) else None
    between = np.cov(a, b)[0, 1] if len(a) >= 2 else None
    return dict(evaluation_var=within, calibration_var=between)


def summarize(items):
    rows = [r["A"] for r in items]
    valid = [r for r in rows if r["status"] == "ok"]
    both = [r for r in items if r["A"]["status"] == r["B"]["status"] == "ok"]
    result = dict(total=len(rows), no_candidate=sum(r["status"] == "no_eligible_candidate"
                                                    for r in rows),
                  insufficient=sum(r["status"] == "insufficient" for r in rows),
                  measured=len(valid), joint=sum(r["joint"] for r in valid),
                  joint95=sum(r["joint95"] for r in valid), replicated=len(both))
    result["F_interval_ok"] = sum(.009 <= r["F_interval"][0] and r["F_interval"][1] <= .011
                                  for r in valid)
    result["V_upper_ok"] = sum(r["V_upper"] <= TAU for r in valid)
    for metric in METRICS:
        values = describe([r[metric] for r in valid])
        values.update(components([r["A"][metric] for r in both],
                                 [r["B"][metric] for r in both]))
        result.update({f"{metric}_{k}": v for k, v in values.items()})
    return result


def paired(records, left, right, condition):
    pairs = []
    for row in records:
        a, b = (row["rules"][name]["A"] for name in (left, right))
        if a["status"] != "ok" or b["status"] != "ok":
            continue
        if condition == "all" or (a[condition] and b[condition]):
            pairs.append((a, b))
    result = dict(left=left, right=right, condition=condition, n=len(pairs))
    result["lower_V_higher_L"] = sum(a["V"] < b["V"] and a["L"] > b["L"] for a, b in pairs)
    for metric in METRICS:
        stats = describe([a[metric] - b[metric] for a, b in pairs])
        result.update({f"{metric}_{k}": v for k, v in stats.items()})
    return result


def tables(records):
    if [r["seed"] for r in records] != list(SEEDS):
        raise ValueError("expected exactly one row per planned seed, in order")
    names = list(records[0]["rules"])
    yield "summary", [dict(method=name, **summarize([r["rules"][name] for r in records]))
                      for name in names]
    yield "paired", [paired(records, left, right, condition)
                     for right, left in combinations(names, 2)
                     for condition in ("all", "joint", "joint95")]
    yield "cost", [dict(step=step, median_s=np.median([r["seconds"][step] for r in records]))
                   for step in records[0]["seconds"]]


def main():
    with (ROOT / "results.jsonl").open() as source:
        records = list(map(json.loads, source))
    for name, rows in tables(records):
        with (ROOT / f"{name}.csv").open("w", newline="") as out:
            writer = csv.DictWriter(out, fieldnames=rows[0], lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)


if __name__ == "__main__":
    main()
