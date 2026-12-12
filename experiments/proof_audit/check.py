"""Independent rational certificates. Run without any project imports."""
import csv
from fractions import Fraction as Q
from math import factorial, lcm, prod
from pathlib import Path

BASE = tuple(map(Q, (".1", ".5", "2.4")))
P, TAU = Q(".01"), Q(".18")


def require(ok, context):
    if not ok:
        raise ArithmeticError(context)


def simplex(axes, order=64):
    """Bounds on the CDF of a sum of exponentials, axes = t/(2*w)."""
    n = len(axes)
    scale = lcm(*(x.denominator for x in axes))
    h = [1] + [0] * order
    for x in axes:
        a = int(x * scale)
        for j in range(1, order + 1):
            h[j] += a * h[j - 1]
    # Combine partial sums using one integer denominator.
    num, den = 1, factorial(n)
    for j in range(1, order + 1):
        factor = scale * (n + j)
        num = num * factor + (-1)**j * h[j]
        den *= factor
    unit = prod(axes) / den
    return (num - h[-1]) * unit, num * unit


def moments(w, t):
    axes = tuple(t / (2*x) for x in w)
    return [simplex(axes)] + [simplex(axes + (x,)) for x in axes]


def floor(row):
    label = (row["case"], row["digits"], row["kind"])
    p, tau, c, t, tol = (Q(row[k]) for k in ("p", "tau", "c", "t", "tol"))
    lam = (Q(1),)*3 if label[0] == "isotropic" else BASE
    w = tuple(max(c, x) for x in lam)
    left, right = (moments(w, t + sign*tol) for sign in (-1, 1))
    require(left[0][1] < p < right[0][0], (label, "quantile"))
    bounds = []
    for i, end in enumerate((left, right)):
        v = [pair[i]/p for pair in end[1:]]
        loss = 2*sum(x*y for x, y in zip(lam, v))
        dual = 2*sum(x*y - tau*(x-a) for x, a, y in zip(w, lam, v))
        bounds.append([*v, max(v), loss, dual, loss-dual])
    for k, a, b in zip(("v1", "v2", "v3", "V", "L", "B", "gap"), *bounds):
        require(max(abs(x-Q(row[k])) for x in (a, b)) <= 100*tol, (label, k))
    lo, hi = (b[3]-tau for b in bounds)
    status = "feasible" if hi <= 0 else "pending" if lo <= 0 else "infeasible"
    require(status == row["status"] and (lo <= 0 or c == max(lam)), label)
    gap_hi = bounds[0][-1]  # slack decreases with all moments
    if label[1:] == ("50", "interior"):
        require(gap_hi < Q({"base": "1.70e-21", "other_p": "1.62e-21"}[label[0]]), label)
    print(*label, status, *(f"{float(x):.7g}" for x in (lo, hi, gap_hi)))


def check_floor():
    print("case digits kind status V-tau(lo) V-tau(hi) gap(hi) [display rounded]")
    with (Path(__file__).parents[1]/"floor_check/results.csv").open() as f:
        rows = list(csv.DictReader(f))
    require(len(rows) == 14, "row count")
    for row in rows:
        floor(row)

def section(z, x, degree):
    """Integrate radial cross sections against a Taylor polynomial."""
    a, b, c = BASE
    start = z*x/c
    u, v = c/(c-a), c/(c-b)
    # Integral of (s-start)^power s^j, by integration by parts.
    def integral(start, power):
        val = (x-start)**(power+1)/(power+1)
        total = val
        for j in range(1, degree+1):
            val = (x**j*(x-start)**(power+1) + j*start*val)/(power+j+1)
            total += val/((-2)**j*factorial(j))
        return total

    mass = (integral(0, 2) - u*v*integral(start, 2))/16
    full = integral(0, 3)
    cut = u*v*integral(start, 3)
    first = (full-u*cut)/48
    loss = ((a+b+c)*full - c*(cut+3*start*u*v*integral(start, 2)))/48
    return mass, first, loss


def check_joint():
    for side, values in enumerate([
        (".57705602121", "1.187624239060", "1.187624239061", ".42399037622625"),
        (".57705602123", "1.187624239041", "1.187624239042", ".42399037623246"),
    ]):
        z, lo, hi, limit = map(Q, values)
        require(section(z, lo, 24)[0] < P < section(z, hi, 25)[0], values)
        _, first, loss = section(z, hi if side else lo, 24 if side else 25)
        sign = -1 if side else 1
        require(sign*(first-2*P*TAU) > 0 and sign*(loss-P*limit) > 0, values)
        print("joint z", values[0], "V-tau bound", float(first/(2*P)-TAU),
              "L bound", float(loss/P))


def check_dual():
    for name, value, limit in [
        ("common", ".03268399315314483", ".34633551897522"),
        ("directional", ".4824421946404227", ".40695593184219"),
    ]:
        c = Q(value)
        w = tuple(x+c if name == "common" else max(x, c) for x in BASE)
        lo, hi = Q(0), Q(2)
        for _ in range(40):
            t = (lo+hi)/2
            if simplex(tuple(t/(2*x) for x in w))[1] < P:
                lo = t
            else:
                hi = t
        mass, *terms = moments(w, t)
        moment = sum(2*x*pair[0] for x, pair in zip(w, terms))
        lower = t+(moment-t*mass[1])/P-2*TAU*(sum(w)-sum(BASE))
        require(lower > Q(limit), name)
        print(name, "t", t, "lower >", limit)


if __name__ == "__main__":
    check_floor()
    check_joint()
    check_dual()
