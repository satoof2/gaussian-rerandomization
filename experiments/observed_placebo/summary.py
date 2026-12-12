"""Recompute descriptive tables and paired intervals from saved aggregate rows."""
import csv
import json
from itertools import product

import numpy as np
from scipy.stats import t

from .design import HERE, METHODS, MARGINS, RULES, SEEDS, N, digest
from .run import ESTIMATORS, OUTCOMES, METRICS, achieved, write

ALL = ("random", *METHODS)
PAIRS = (("floor", "random"), ("joint", "random"), ("sum", "random"),
         ("joint", "floor"), ("sum", "floor"), ("sum", "joint"))


def eligible(r, subset):
    return r["status"] == "ok" and (subset == "all" or r["method"] == "random"
                                     or r["passed"] == "True")


def describe(values):
    n = len(values)
    avg = np.mean(values) if n else None
    if n < 2:
        return avg, None, None
    radius = t.ppf(.975, n-1)*np.std(values, ddof=1)/np.sqrt(n)
    return avg, avg-radius, avg+radius


def paired(left, right, subset):
    keep = [(a, right[s]) for s,a in left.items()
            if eligible(a, subset) and eligible(right[s], subset)]
    row = dict(n=len(keep))
    for k in METRICS:
        vals = [float(a[k])-float(b[k]) for a,b in keep]
        for suffix, v in zip(("diff", "lo", "hi"), describe(vals)):
            row[f"{k}_{suffix}"] = v
    return row


def aggregate(data):
    summary, pairs = [], []
    for outcome, estimator in product(OUTCOMES, ESTIMATORS):
        by_method = {method: {s: data[s,method,outcome,estimator] for s in SEEDS}
                     for method in ALL}
        for subset in ("all", "pass"):
            base = dict(outcome=outcome, estimator=estimator, subset=subset)
            for method, rows in by_method.items():
                values = [r for r in rows.values() if eligible(r, subset)]
                passed = sum(r["passed"] == "True" for r in rows.values())
                fail = None if method == "random" else 1-passed/len(rows)
                row = dict(base, method=method, total=len(rows), n=len(values),
                           no_candidate=sum(r["status"] == "no_candidate" for r in rows.values()),
                           insufficient=sum(r["status"] == "insufficient" for r in rows.values()),
                           passed=None if method == "random" else passed, failure_rate=fail)
                for k in ("F", "V", "L", *METRICS):
                    row[k] = np.mean([float(r[k]) for r in values]) if values else None
                summary.append(row)
            for m, (a, b) in product(MARGINS, PAIRS):
                left = f"{a}_{m}"
                right = b if b == "random" else f"{b}_{m}"
                pairs.append(dict(base, left=left, right=right,
                                  **paired(by_method[left], by_method[right], subset)))
    return summary, pairs


def read():
    meta = json.loads((HERE / "evaluation.json").read_text())
    path = HERE / "results.csv"
    if meta["results_sha256"] != digest(path) or meta["rules_sha256"] != digest(RULES):
        raise ValueError("results and rules must match the recorded evaluation")
    data = {}
    with path.open() as f:
        for r in csv.DictReader(f):
            key = int(r["seed"]), r["method"], r["outcome"], r["estimator"]
            if key in data or r["status"] not in ("ok", "insufficient", "no_candidate"):
                raise ValueError(key)
            data[key] = r
            if r["status"] == "ok":
                fval, v = float(r["F"]), float(r["V"])
                assert int(r["count"])/N == fval
                if r["method"] == "random":
                    assert fval == 1 and not r["passed"]
                else:
                    assert str(achieved(fval, fval, v)) == r["passed"]
                bias, var, mse, rmse = (float(r[k]) for k in METRICS)
                np.testing.assert_allclose([bias**2+var, rmse**2], mse, atol=1e-14, rtol=1e-12)
            else:
                assert all(not r[k] for k in METRICS)
    if set(data) != set(product(SEEDS, ALL, OUTCOMES, ESTIMATORS)):
        raise ValueError("unexpected keys in results")
    return data


if __name__ == "__main__":
    summary, pairs = aggregate(read())
    write("summary.csv", summary)
    write("paired.csv", pairs)
