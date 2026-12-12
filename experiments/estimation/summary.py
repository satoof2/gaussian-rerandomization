"""Recompute paired comparisons from the saved evaluation rows."""
import csv
from collections import defaultdict

import numpy as np
from scipy.stats import t

from .run import HERE, write


def summarize():
    groups = defaultdict(dict)
    with (HERE / "results.csv").open() as src:
        for row in csv.DictReader(src):
            key = (row["treated"], row["model"], row["estimator"], row["rule"])
            groups[key][row["seed"]] = row
    critical = {n: t.ppf(.975, n-1) for n in range(2, 6)}
    means, pairs = [], []
    for (m, model, est, rule), data in groups.items():
        for subset in ("all", "pass"):
            def eligible(row):
                return subset == "all" or row["rule"] == "random" or row["joint"] == "True"

            keep = [r for r in data.values() if eligible(r)]
            base = dict(treated=m, model=model, estimator=est, rule=rule, subset=subset)
            means.append(dict(base, repetitions=len(keep), **{
                k: np.mean([float(r[k]) for r in keep]) if keep else None
                for k in ("F", "L", "V", "R", "mu2", "bias", "bias2", "variance", "mse")}))
            # Each rule selects its own worst direction. No shared-outcome contrast there.
            if model.startswith("worst"):
                continue
            for ref in ("random", "joint", "refit"):
                if ref == rule or rule == "random":
                    continue
                other = groups[m, model, est, ref]
                common = [(r, other[r["seed"]]) for r in keep if eligible(other[r["seed"]])]
                n = len(common)
                delta = np.array([float(r["mse"])-float(o["mse"]) for r, o in common])
                avg = delta.mean() if n else None
                radius = critical[n] * delta.std(ddof=1) / np.sqrt(n) if n > 1 else None
                pairs.append(dict(base, reference=ref, repetitions=n, mse_difference=avg,
                                  lower=avg-radius if n > 1 else None,
                                  upper=avg+radius if n > 1 else None))
    write("means.csv", means)
    write("paired.csv", pairs)


if __name__ == "__main__":
    summarize()
