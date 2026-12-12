"""Reproduce six Gaussian designs at p=.01 in the three-block pilot.

Only the six-dimensional example with two coordinates per block is covered.
Solving the two boundary equations gives candidates, not a global search.
"""
import csv
import sys
from math import isclose

import numpy as np
from mpmath import mp
from scipy.optimize import root
from scipy.stats import chi2

from experiments.reference.integral import WEIGHTS, X, Y, integrate


LAM = np.array(WEIGHTS, dtype=float)
P, TAU = .01, .18
FIELDS = ("rule", "x", "c", "threshold", "F", "v1", "v2", "v3", "L", "V", "cap")


def evaluate(weights, x, t, *, refine=False):
    # For a single ellipsoid, X <= t / min(weights) is redundant.
    if x is None:
        x = 2 * t / weights.min()
    digits, order = (45, 32) if refine else (24, 14)
    f, *m, _, _ = integrate([str(w) for w in weights], str(x), str(t), digits, order)
    return float(f), np.array(m, dtype=float) / (2 * float(f))


def row(rule, w, x, c, t):
    f, v = evaluate(w, x, t, refine=True)
    # Always measure the loss using the original eigenvalues.
    loss = 2 * LAM @ v
    if not isclose(f, P, abs_tol=1e-12, rel_tol=0):
        raise ArithmeticError((rule, f))
    gap = v.max() - TAU
    cap = "boundary" if abs(gap) <= 1e-10 else ("over" if gap > 0 else "below")
    return dict(zip(FIELDS, (rule, x, c, t, f, *v, loss, v.max(), cap), strict=True))


def boundary(rule, start):
    def params(a):
        if rule == "joint":
            return LAM, a, None
        if rule == "sum":
            return LAM + a, None, a
        if rule == "floor":
            return np.maximum(LAM, a), None, a
        raise ValueError(rule)

    def residual(pair):
        a, t = pair
        w, x, _ = params(a)
        f, v = evaluate(w, x, t)
        return [f / P - 1, v.max() - TAU]

    fit = root(residual, start, tol=1e-11)
    if not fit.success or max(abs(fit.fun)) > 1e-10:
        raise ArithmeticError(fit.message)
    a, t = fit.x
    w, x, c = params(a)
    result = row(rule, w, x, c, t)
    if result["cap"] != "boundary":
        raise ArithmeticError(result)
    return result


def exponential_cdf(t, w):
    # For distinct weights, the sum is hypoexponential.
    return 1 - sum(mp.exp(-t/(2*a)) * mp.fprod(a/(a-b) for b in w if a != b)
                   for a in w)


def rows():
    with mp.workdps(50):
        w = list(map(mp.mpf, WEIGHTS))
        t = mp.findroot(lambda s: exponential_cdf(s, w) - mp.mpf(".01"), .5)
    yield row("Mahalanobis", np.ones(3), None, None, chi2.ppf(P, 6))
    yield row("Euclidean", LAM, None, None, float(t))
    yield row("pilot", LAM, float(X), None, float(Y))
    yield boundary("joint", [1.18, .68])
    yield boundary("sum", [.3, .9])
    yield boundary("floor", [.4, .7])


if __name__ == "__main__":
    out = csv.DictWriter(sys.stdout, fieldnames=FIELDS, lineterminator="\n")
    out.writeheader()
    out.writerows(rows())
