"""Independent six-dimensional calibration and rational endpoint checks."""
import csv
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path

from mpmath import mp

BASE = ("0.1", "0.5", "2.4")


def components(weights):
    """Partial fractions of prod (1+2*w*s)^-1, including repeated poles."""
    for w in dict.fromkeys(weights):
        m = weights.count(w)
        # Taylor coefficients in u=1+2*w*s, through degree m-1.
        a = [1] + [0] * (m - 1)
        for b in weights:
            if b != w:
                for k in range(m):
                    a[k] = (w*a[k] - (b*a[k-1] if k else 0)) / (w-b)
        yield w, a[::-1]  # coefficients of Erlang shapes 1,...,m


def survival_terms(t, parts):
    for w, coefficients in parts:
        x = t / (2*w)
        term = series = 1
        factor = 0
        for k, a in enumerate(coefficients):
            if k:
                term = term*x/k
                series += term
            factor += a*series
        yield factor, -x


def cdf(t, parts):
    return 1 - mp.fsum(a*mp.exp(x) for a, x in survival_terms(t, parts))


def calibrate(weights, p, eps):
    parts = list(components(weights))
    low, high = mp.zero, max(weights)
    while cdf(high, parts) < p:
        high *= 2
    while high-low > eps:
        mid = (low+high)/2
        if cdf(mid, parts) < p:
            low = mid
        else:
            high = mid
    t = (low+high)/2
    t = mp.mpf(mp.nstr(t, mp.dps-4))
    f = cdf(t, parts)
    # Size biasing R_i/2 adds one independent exponential of the same scale.
    v = [cdf(t, components(weights+[w]))/f for w in weights]
    return t, f, v


def cdf_bounds(t, weights, digits):
    """Exact rational arithmetic except for outward bounds on exp."""
    lo = hi = Fraction(1)
    with localcontext() as ctx:
        ctx.prec = digits
        for a, x in survival_terms(t, components(weights)):
            # Decimal division and exp are correctly rounded to nearest.
            z = Decimal(x.numerator)/Decimal(x.denominator)
            left = Fraction(z.next_minus().exp().next_minus())
            right = Fraction(z.next_plus().exp().next_plus())
            lo -= max(a*left, a*right)
            hi -= min(a*left, a*right)
    return lo, hi


def verify(row, lam, digits):
    """Enclose exact p-quantile moments at the printed c, including rounding."""
    p, tau, c, t, tol = (Fraction(row[k]) for k in ("p", "tau", "c", "t", "tol"))
    lam = list(map(Fraction, lam))
    w = [max(x, c) for x in lam]
    left, right = t-tol, t+tol
    if not (0 < left and cdf_bounds(left, w, digits)[1] < p
            and cdf_bounds(right, w, digits)[0] > p):
        raise ArithmeticError("quantile bracket failed")
    bounds = []
    for endpoint, side in ((left, 0), (right, 1)):
        v = [cdf_bounds(endpoint, w+[x], digits)[side]/p for x in w]
        loss = 2*sum(x*y for x, y in zip(lam, v))
        dual = 2*sum(x*y-tau*(x-b) for x, b, y in zip(w, lam, v))
        bounds.append([*v, max(v), loss, dual])
    low, high = bounds
    low.append(low[4]-high[5])
    high.append(high[4]-low[5])
    for key, a, b in zip(("v1", "v2", "v3", "V", "L", "B", "gap"), low, high):
        value = Fraction(row[key])
        if a < value-100*tol or b > value+100*tol:
            raise ArithmeticError(f"enclosure too wide for {key}")
    if high[3] <= tau:
        if high[6] < 0:
            raise ArithmeticError("negative gap for a feasible quantile")
        return "feasible"
    if low[3] > tau:
        return "infeasible" if len(set(w)) == 1 else "violates"
    return "pending"


def solve(name, p_text, cap, digits, lam=BASE):
    with mp.workdps(digits):
        p, tau = mp.mpf(p_text), mp.mpf(cap)
        original = list(map(mp.mpf, lam))
        tol = mp.mpf(10)**(10-digits)
        eps = tol/1000

        def evaluate(c):
            return calibrate([max(c, x) for x in original], p, eps)

        def record(kind, c):
            fmt = lambda x: mp.nstr(x, digits-4)
            c = mp.mpf(fmt(c))
            t, f, v = evaluate(c)
            w = [max(c, x) for x in original]
            loss = 2*mp.fdot(original, v)
            dual = 2*(mp.fdot(w, v)-tau*sum(x-b for x, b in zip(w, original)))
            row = dict(case=name, digits=digits, kind=kind, p=p_text, tau=cap,
                       tol=fmt(tol), c=fmt(c), t=fmt(t), F=fmt(f),
                       F_minus_p=fmt(f-p), V_minus_tau=fmt(max(v)-tau),
                       v1=fmt(v[0]), v2=fmt(v[1]), v3=fmt(v[2]),
                       V=fmt(max(v)), L=fmt(loss), B=fmt(dual), gap=fmt(loss-dual))
            row["status"] = verify(row, lam, digits)
            return row

        lo, hi = min(original), max(original)
        if max(evaluate(lo)[2]) <= tau:
            return [record("unfloored", lo)]
        if max(evaluate(hi)[2]) >= tau:
            return [record("ball", hi)]
        while hi-lo > tol:
            mid = (lo+hi)/2
            if max(evaluate(mid)[2]) > tau:
                lo = mid
            else:
                hi = mid
        root = (lo+hi)/2
        return [record("boundary", root), record("interior", min(max(original), root+mp.sqrt(tol)))]


def rows():
    for digits in (30, 50):
        yield from solve("base", "0.01", "0.18", digits)
        yield from solve("other_p", "0.02", "0.18", digits)
        yield from solve("isotropic", "0.01", "0.18", digits, ("1",)*3)
        yield from solve("inactive", "0.01", "0.5", digits)
        yield from solve("impossible", "0.01", "0.1", digits)


if __name__ == "__main__":
    results = list(rows())
    with Path(__file__).with_name("results.csv").open("w", newline="") as stream:
        writer = csv.DictWriter(stream, fieldnames=results[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(results)
