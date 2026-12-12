"""Calibrate the eigenvalue floor in a Gaussian model."""
from math import fsum, isfinite
from numbers import Integral
from time import perf_counter

import numpy as np
from scipy.optimize import brentq
from scipy.signal import lfilter
from scipy.special import gammainc, gammaincinv
from scipy.stats import nbinom


def _quantile(weights, counts, p, tol, max_terms):
    """Cumulative gamma mixture and size-biased CDFs, in input order."""
    groups = {}
    for w, n in zip(weights, counts, strict=True):
        groups[w] = groups.get(w, 0) + n
    beta = min(groups)
    shape = sum(counts) / 2
    z = gammaincinv(shape, p)
    if len(groups) == 1:
        return 2 * beta * z, gammainc(shape, z), [gammainc(shape + 1, z)] * len(weights), 1

    # Expand each gamma at the smallest scale. The extra two degrees of
    # freedom for a moment convolve its coefficients with a geometric law.
    terms = min(32, max_terms)
    while True:
        indices = np.arange(terms)
        shapes = shape + indices
        coeff = np.array([1.])
        for w, n in groups.items():
            if w != beta:
                mass = nbinom.pmf(indices, n / 2, beta / w)
                coeff = np.convolve(coeff, mass)[:terms]

        def residual(u):
            return float(coeff @ gammainc(shapes, u)) - p

        upper = 2 * z * (max(groups) / beta)
        if residual(upper) >= 0:
            u = brentq(residual, 0, upper, xtol=np.finfo(float).tiny, rtol=2e-15)
            # All omitted components have shape at least shape + terms.
            if gammainc(shape + terms, u) <= p * tol / 100:
                cdf = gammainc(shapes + 1, u)
                moments = {}
                for w in groups:
                    r = beta / w
                    shifted = lfilter([r], [1., r - 1], coeff)
                    moments[w] = float(shifted @ cdf)
                return 2 * beta * u, residual(u) + p, [moments[w] for w in weights], terms
        if terms == max_terms:
            raise ArithmeticError("gamma mixture term budget exhausted")
        terms = min(terms * 2, max_terms)


def _validate(weights, counts, p, tol, max_terms):
    weights, counts = tuple(map(float, weights)), tuple(counts)
    if not weights or len(weights) != len(counts) or not all(
            isfinite(w) and w > 0 for w in weights):
        raise ValueError("positive finite weights and matching counts required")
    if not all(isinstance(n, Integral) and not isinstance(n, bool) and n > 0 for n in counts):
        raise ValueError("positive integer counts required")
    if not (0 < p < 1 and 0 < tol < 1 and isinstance(max_terms, int) and max_terms > 0):
        raise ValueError("require p,tol in (0,1) and a positive term budget")
    return weights, tuple(map(int, counts))


def quantile(weights, counts, p, tol=1e-10, *, max_terms=8192):
    """Return threshold, probability, per-coordinate ratios and series length."""
    weights, counts = _validate(weights, counts, p, tol, max_terms)
    t, F, moments, terms = _quantile(weights, counts, p, tol, max_terms)
    if not (0 < t < np.inf and 0 < F <= 1 and abs(F - p) <= tol * p
            and all(0 < m <= F * (1 + tol) for m in moments)):
        raise ArithmeticError("quantile or moment precision failure")
    return dict(t=float(t), F=float(F), v=[float(m / F) for m in moments], terms=terms)


def solve(lam, counts, p, tau, tol=1e-10, *, max_iter=100, max_terms=8192):
    """Calibrate max(lam, c). Status is numerical, never an interval certificate."""
    start = perf_counter()
    lam, counts = _validate(lam, counts, p, tol, max_terms)
    if not isfinite(tau) or not isinstance(max_iter, int) or max_iter < 0:
        raise ValueError("finite tau and nonnegative iteration budget required")
    lo, hi = min(lam), max(lam)
    info = dict(lam=list(lam), counts=list(counts), p=float(p), tau=float(tau),
                tol=float(tol), certified=False, evaluations=0, max_iter=max_iter,
                max_terms=max_terms)

    def evaluate(c):
        info["evaluations"] += 1
        weights = [max(x, c) for x in lam]
        row = quantile(weights, counts, p, tol, max_terms=max_terms)
        v = row["v"]
        L = fsum(n * x * r for n, x, r in zip(counts, lam, v))
        B = fsum(n * (w * r - (w - x) * tau)
                 for n, w, x, r in zip(counts, weights, lam, v))
        if not all(map(isfinite, (L, B, L - B))):
            raise ArithmeticError("nonfinite objective")
        return dict(row, c=c, weights=weights, V=max(v), L=L, B=B, gap=L - B,
                    F_minus_p=row["F"] - p, V_minus_tau=max(v) - tau)

    def finish(case, status, reason, row=None):
        return dict(info, **(row or {}), case=case, status=status, reason=reason,
                    elapsed_s=perf_counter() - start)

    try:
        ball = evaluate(hi)
        info["m_p"] = ball["V"]
        if ball["V_minus_tau"] > tol:
            return finish("infeasible", "infeasible", "tau below ball minimum", ball)
        if lo == hi:
            status = "pending" if abs(ball["V_minus_tau"]) <= tol else "feasible"
            return finish("isotropic", status, "one distinct eigenvalue", ball)
        if abs(ball["V_minus_tau"]) <= tol:
            return finish("ball", "pending", "within tolerance of ball minimum", ball)

        euclidean = evaluate(lo)
        info["v_E"] = euclidean["V"]
        if euclidean["V_minus_tau"] <= tol:
            if abs(euclidean["V_minus_tau"]) <= tol:
                return finish("euclidean", "pending", "within tolerance of v_E", euclidean)
            return finish("euclidean", "feasible", "inactive constraint", euclidean)

        # Keep the numerically feasible side, even when M rounds to tau.
        upper = ball
        for _ in range(max_iter):
            c = lo + (hi - lo) / 2
            if c == lo or c == hi:
                raise ArithmeticError("floor bracket reached floating-point resolution")
            row = evaluate(c)
            if row["V_minus_tau"] > 0:
                lo = c
            else:
                hi, upper = c, row
            info["bracket"] = [lo, hi]
            if hi - lo <= tol * hi and abs(upper["V_minus_tau"]) <= tol:
                return finish("interior", "pending", "active boundary within tolerance", upper)
        raise ArithmeticError("floor iteration budget exhausted")
    except (ArithmeticError, RuntimeError) as exc:
        return finish("unresolved", "failed", str(exc))
