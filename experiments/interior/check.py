"""Independent checks at a saved floor. Decimal strings define exact inputs."""
from decimal import Decimal, localcontext
from fractions import Fraction
from math import fsum, isfinite

from scipy.optimize import brentq
from scipy.special import gammainc, gammaincinv, roots_jacobi

from experiments.floor_check.check import cdf_bounds


def rational(x):
    return Fraction(str(x))


def outward(x, upper):
    scale = 10**24
    units = -((-x * scale) // 1) if upper else (x * scale) // 1
    with localcontext() as ctx:
        ctx.prec = len(str(abs(units))) + 1
        return str(Decimal(units).scaleb(-24))


def enclose(base, row):
    """Certified bounds for three chi-square(2) blocks, also at repeated poles."""
    lam = list(map(rational, base["lam"]))
    p, tau = map(rational, (base["p"], base["tau"]))
    t, c = map(rational, (row["t"], row["c"]))
    w = [max(x, c) for x in lam]
    radius = t / 10**13
    left, right = t - radius, t + radius
    if not cdf_bounds(left, w, 50)[1] < p < cdf_bounds(right, w, 50)[0]:
        raise ArithmeticError("floor certificate quantile bracket failed")
    bounds = {}
    for side, endpoint in enumerate((left, right)):
        v = [cdf_bounds(endpoint, w + [x], 50)[side] / p for x in w]
        loss = 2 * sum(x*r for x, r in zip(lam, v))
        dual = 2 * sum(x*r - tau*(x-b) for x, b, r in zip(w, lam, v))
        for key, value in dict(t=endpoint, V=max(v), L=loss, B=dual).items():
            bounds.setdefault(key, []).append(outward(value, side))
    return bounds


def angular(base, row, order):
    """Recalibrate by integrating the share of the lighter group over Beta."""
    a, b = sorted(set(row["weights"]))
    counts = base["counts"]
    d = sum(counts)
    m = sum(n for n, w in zip(counts, row["weights"]) if w == a)
    nodes, mass = roots_jacobi(order, (d-m)/2 - 1, m/2 - 1)
    mass /= mass.sum()
    s = (nodes+1)/2
    scale = 2*(s*a + (1-s)*b)
    p = base["p"]

    def residual(t):
        return float(mass @ gammainc(d/2, t/scale)) - p

    t = brentq(residual, 0, 4*b*gammaincinv(d/2, p), xtol=1e-300, rtol=2e-15)
    moment = mass * gammainc(d/2+1, t/scale) * d/p
    ratios = {a: float(moment @ s)/m, b: float(moment @ (1-s))/(d-m)}
    v = [ratios[w] for w in row["weights"]]
    loss = fsum(x*n*r for x, n, r in zip(base["lam"], counts, v))
    values = dict(t=t, V=max(v), L=loss, F_minus_p=residual(row["t"]))
    if not all(map(isfinite, (*values.values(), *v))):
        raise ArithmeticError("nonfinite angular integral")
    return dict(values, v=v, order=order)


def compare(base, row):
    low, high = (angular(base, row, n) for n in (16, 32))

    def errors(other):
        return dict(t=abs(high["t"]-other["t"]), L=abs(high["L"]-other["L"]),
                    F=abs(high["F_minus_p"]-other["F_minus_p"]),
                    v=max(abs(x-y) for x, y in zip(high["v"], other["v"])))

    return dict(reference=high, order_diff=errors(low), solver_diff=errors(row))
