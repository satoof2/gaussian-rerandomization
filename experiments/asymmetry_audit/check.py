"""Recompute asymmetric examples and exercise (1)-(4), without project imports."""
from fractions import Fraction as F
from itertools import combinations
from math import exp, factorial, fsum, log, log1p, pi, sqrt
from statistics import mean, pvariance

from scipy.integrate import quad
from scipy.optimize import root
from scipy.special import ndtr, ndtri


def require(ok, context):
    if not ok:
        raise ArithmeticError(context)


def density(x):
    return exp(-x*x/2) / sqrt(2*pi)


def integral(f, lo, hi, points=()):
    cuts = sorted(x for x in points if lo < x < hi)
    return quad(f, lo, hi, points=cuts, epsabs=1e-13, epsrel=1e-13)[0]


def check_intervals(name, intervals):
    """Compare unnormalised gaps via direct moments, tails and positive parts."""
    def on_a(f, cuts=()):
        return fsum(integral(lambda x: f(x)*density(x), l, u, cuts)
                    for l, u in intervals)

    p = on_a(lambda x: 1)
    h = on_a(lambda x: x) / p
    r = ndtri((1+p)/2)
    lo, hi = h-r, h+r
    direct = on_a(lambda x: (x-h)**2) - integral(lambda x: x*x*density(x), -r, r)

    # s = u^2. Intersect each interval with [h-u,h+u] before subtracting.
    def tail(u):
        inside = sum(max(0, ndtr(min(b, h+u))-ndtr(max(a, h-u))) for a, b in intervals)
        return 2*u*(p-inside-max(0, p-(2*ndtr(u)-1)))

    cuts = [abs(x-h) for pair in intervals for x in pair]
    tails = integral(tail, 0, max(r, *cuts), [r, *cuts])
    outside = on_a(lambda x: max(0, (x-h)**2-r*r), [lo, hi])
    holes = [(lo, intervals[0][0]), (intervals[-1][1], hi)]
    holes.extend((x[1], y[0]) for x, y in zip(intervals, intervals[1:]))
    missing = fsum(integral(lambda x: (r*r-(x-h)**2)*density(x), max(lo, a), min(hi, b))
                   for a, b in holes if max(lo, a) < min(hi, b))
    shift = integral(lambda u: 2*u*(2*ndtr(u)-1-ndtr(h+u)+ndtr(h-u)), 0, r)
    moved = ndtr(hi)-ndtr(lo)
    parts = outside + missing + shift
    require(max(abs(direct-tails), abs(direct-parts)) < 1e-12,
            (name, direct, tails, parts))
    if name == "shifted":
        require(moved < p and min(shift, outside, missing) > 0, name)
    else:
        require(max(abs(h), abs(shift), abs(moved-p)) < 1e-12, name)
        require(abs(direct) < 1e-12 if name == "ball" else direct > 0, name)
    print(name, *(f"{x:.10f}" for x in
                  (p, h, moved, direct, tails, outside, missing, shift, parts)))


def disk_moment(i, j):
    """Integral of u^(2i) v^(2j) on the unit disk, divided by pi."""
    return (factorial(2*i)*factorial(2*j) /
            (4**(i+j)*factorial(i)*factorial(j)*factorial(i+j+1)))


def ellipse(c, t, order):
    # Squared semiaxes. Integrate the Taylor polynomial of the Gaussian density.
    a, b = t/c, t/1.5
    terms = [(i, j, (-a/2)**i*(-b/2)**j/(factorial(i)*factorial(j)))
             for i in range(order+1) for j in range(order+1-i)]

    def moment(k, l):
        return (sqrt(a*b)/2 * a**k * b**l *
                fsum(w*disk_moment(i+k, j+l) for i, j, w in terms))

    return moment(0, 0), moment(1, 0), moment(0, 1)


def check_rectangle():
    def raw(l, u, k):
        return integral(lambda x: density(x)*x**k, l, u)

    px, py = raw(0, 1, 0), raw(-.4, .4, 0)
    p = px*py
    h = raw(0, 1, 1)/px
    xx, yy = raw(0, 1, 2)/px, raw(-.4, .4, 2)/py
    tau = xx-h*h
    require(xx > tau > yy, (xx, tau, yy))

    def equations(ct):
        mass, m1, _ = ellipse(*ct, order=14)
        return mass-p, m1-p*tau

    fit = root(equations, (.9, .3), tol=1e-12)
    c, t = fit.x
    mass, m1, m2 = ellipse(c, t, order=20)
    v1, v2 = m1/p, m2/p
    require(fit.success and .5 < c < 1.5 and t > 0 and v2 < v1, fit)
    require(max(abs(mass-p), abs(v1-tau)) < 1e-12, (mass, v1))
    loss, best, penalty = .5*xx+1.5*yy, .5*v1+1.5*v2, .5*h*h
    gap = loss-best-penalty
    require(gap > 0 and abs(gap - (c*(tau-v1)+1.5*(yy-v2))) < 1e-12, gap)
    values = (p, h, tau, yy, c, t, v1, v2, loss, best, penalty, gap)
    printed = (.106104790, .459862229, .079651825, .052204315, .699269508,
               .230706807, .079651825, .038226745, .223869019, .097166030,
               .105736635, .020966355)
    for x, target in zip(values, printed, strict=True):
        require(abs(x-target) < 5e-10, (x, target))
    print("rectangle p h1 K11 K22 c t v1 v2 L best H gap")
    print(*(f"{x:.12f}" for x in values))

    # Rotate the rectangle so that K has cross terms. Choose mu=(1,0),
    # hence Q_mu = 1.5 X, with a positive complementary slackness term.
    u, v = 3/5, 4/5
    k11 = u*u*tau+v*v*yy
    k12 = u*v*(tau-yy)
    rotated_loss = .5*(u*u*xx+v*v*yy)+1.5*(v*v*xx+u*u*yy)
    rotated_h = (.5*u*u+1.5*v*v)*h*h
    q = -2*log1p(-p)
    ball = 1.5*integral(lambda x: x*exp(-x/2)/2, 0, q)/p
    dual = ball-tau
    comparison = 1.5*(tau+yy)-ball
    slack = tau-k11
    lhs = rotated_loss-dual
    require(min(k12, rotated_h, comparison, slack) > 0, (k12, rotated_h, comparison, slack))
    require(abs(lhs-rotated_h-comparison-slack) < 1e-12, lhs)
    print("rotated K12 L-b H comparison slack")
    print(*(f"{x:.12f}" for x in (k12, lhs, rotated_h, comparison, slack)))


def check_finite():
    # Means and differences in units of s, squared quantities in original units.
    w = (3, -2, -1, 0)
    y1 = y0 = w
    s2, tau = F(3, 14), F(1, 18)
    require(mean(w) == 0 and s2*sum(x*x for x in w)/3 == 1, w)
    ate = mean(y1)-mean(y0)
    assignments = {}
    for treated in combinations(range(4), 2):
        control = set(range(4))-set(treated)

        def diff(t, c):
            return F(sum(t[i] for i in treated)-sum(c[i] for i in control), 2)

        d = diff(w, w)  # sqrt(N_T*N_C/N) = 1
        assignments[d] = (treated, diff(y1, y0))
    require(sorted(assignments) == [-3, -2, -1, 1, 2, 3], assignments)
    require(s2*pvariance(assignments.keys()) == 1, assignments)
    print("D/s -> treated (one-based)")
    for d, (treated, _) in sorted(assignments.items()):
        print(d, *(i+1 for i in treated))

    print("a b symmetric feasible V L bias/s")
    rows = {}
    for pair in combinations(sorted(assignments), 2):
        first, second = (assignments[d][0] for d in pair)
        symmetric = set(first).isdisjoint(second)
        require(symmetric == (sum(pair) == 0), pair)
        v = s2*pvariance(pair)
        loss = s2*mean(d*d for d in pair)
        bias = mean(assignments[d][1] for d in pair)-ate
        require(loss-s2*bias*bias == v, pair)
        rows[pair] = symmetric, v, loss, bias
        print(*pair, int(symmetric), int(v <= tau), v, loss, bias)

    symmetric = [v for sym, v, _, _ in rows.values() if sym]
    feasible = {pair for pair, (_, v, _, _) in rows.items() if v <= tau}
    require(len(rows) == 15 and len(symmetric) == 3 and min(symmetric) == s2 > tau, rows)
    require(feasible == {(-3, -2), (-2, -1), (1, 2), (2, 3)}, feasible)
    require({rows[x][1] for x in feasible} == {F(3, 56)}, feasible)
    best = min(rows[x][2] for x in feasible)
    biases = {x: rows[x][3] for x in feasible if rows[x][2] == best}
    require(best == F(15, 28) and biases == {(-2, -1): F(-3, 2), (1, 2): F(3, 2)}, biases)
    r = ndtri(2/3)
    mp = 3*integral(lambda x: x*x*density(x), -r, r)
    require(abs(mp-.060326) < 5e-7 and mp > pi/54 > float(tau), mp)
    print(f"Gaussian d=1 p=1/3 m_p={mp:.12f} pi/54={pi/54:.12f} tau={tau}")


if __name__ == "__main__":
    print("case p h F_h(t) direct tails outside missing shift sum")
    check_intervals("shifted", [(0, 1), (1.3, 2)])
    b = sqrt(-2*log((1+exp(-2))/2))
    check_intervals("zero-mean", [(-2, -b), (0, b)])
    check_intervals("ball", [(-1, 1)])
    check_rectangle()
    check_finite()
