"""Recheck the interior candidates with product Gauss-Jacobi quadrature."""
import json
from math import nextafter
from time import perf_counter

import numpy as np
from scipy.optimize import brentq
from scipy.special import gammainc, gammaincinv, roots_jacobi

from experiments.spectra.run import evaluate
from .joint import ROOT, records


def angular(case, row, order):
    counts = np.array(case["n"])
    d, p = sum(case["n"]), case["p"]
    # Sequential beta fractions of the unallocated share of squared radius.
    mass = np.ones(1)
    shares = np.ones((1, 1))
    for i, n in enumerate(counts[:-1]):
        x, w = roots_jacobi(order, counts[i+1:].sum()/2-1, n/2-1)
        mass = np.kron(mass, w/w.sum())
        shares = np.repeat(shares, order, axis=0)
        part = shares[:, -1]*np.tile((x+1)/2, len(shares)//order)
        shares[:, -1] -= part
        shares = np.column_stack((shares[:, :-1], part, shares[:, -1]))
    scale = 2*(shares @ row["weights"])

    def cdf(t):
        return float(mass @ gammainc(d/2, t/scale))

    t = brentq(lambda s: cdf(s)-p, 0, 4*max(row["weights"])*gammaincinv(d/2, p),
               xtol=1e-300, rtol=2e-15)
    v = (mass*gammainc(d/2+1, t/scale)) @ shares * d/(p*counts)
    return dict(t=t, F=cdf(row["t"]), v=v.tolist(), V=float(max(v)),
                L=float((counts*v) @ case["lam"]))


def check(case, row):
    a, b = (angular(case, row, order) for order in (40, 64))

    def error(other):
        return max(*(abs(b[k]-other[k]) for k in ("F", "V", "L", "t")),
                   *(abs(x-y) for x, y in zip(b["v"], other["v"], strict=True)))

    return dict(low=a, high=b, order_diff=error(a), solver_diff=error(row))


def move(rec):
    case, base = rec["case"], rec["results"]["floor"]["point"]
    start = perf_counter()
    prev = check(case, base)
    trials = []
    result = dict(boundary=prev, trials=trials, status="pending", reason="retry budget")
    lo, ball = base["c"], max(case["lam"])
    hi, step = None, lo*1e-8
    for _ in range(24):
        c = min(ball, max(nextafter(lo, ball), base["c"]+step)) if hi is None else (lo+hi)/2
        if c <= lo or c == hi:
            result["reason"] = "resolution exhausted"
            break
        step *= 2
        row = evaluate(case, "floor", c)
        test = check(case, row)
        row.update(check=test, delta_L=row["L"]-base["L"],
                   angular_delta=test["high"]["L"]-prev["high"]["L"])
        trials.append(row)
        if any(max(t["solver_diff"], t["order_diff"]) > 1e-11 for t in (test, prev)):
            result["reason"] = "quadrature disagreement"
            break
        if max(row["V"], test["high"]["V"])+1e-11 > case["tau"]-1e-8:
            lo = c
        elif max(abs(row["delta_L"]), abs(row["angular_delta"]))+1e-11 > 1e-7:
            hi = c
        elif abs(row["F"]-case["p"]) > 1e-12:
            result["reason"] = "CDF residual"
            break
        else:
            result.update(status="numerical", reason="angular agreement and numerical slack")
            break
    return dict(result, seconds=perf_counter()-start)


if __name__ == "__main__":
    results = {k: move(r) for k, r in records().items()
               if r["results"]["floor"]["status"] == "pending"}
    (ROOT/"floor.json").write_text(json.dumps(results, allow_nan=False, indent=2)+"\n")
