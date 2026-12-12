"""Three independent chi-square(2) blocks. All inputs are decimal strings."""
from mpmath import mp

WEIGHTS = ("0.1", "0.5", "2.4")
X = "1.134419243394843"
Y = "0.7248337129728717"


def integrate(weights, x, y, digits=40, order=24):
    """Return F, three unnormalized first moments, L and V in ascending weight order."""
    with mp.workdps(digits):
        a, b, c = map(mp.mpf, weights)
        x, y = mp.mpf(x), mp.mpf(y)
        if not (0 < a <= b <= c and x > 0 and y > 0):
            raise ValueError("Expected positive thresholds and sorted positive weights")
        nodes, coeff = mp.gauss_quadrature(order, "legendre")

        def pieces(limit, cuts):
            edges = sorted({mp.zero, limit, *(t for t in cuts if 0 < t < limit)})
            for lo, hi in zip(edges, edges[1:]):
                half = (hi - lo) / 2
                for node, weight in zip(nodes, coeff):
                    t = lo + half * (1 + node)
                    yield t, half * weight * mp.exp(-t / 2) / 2

        # At fixed u, the two remaining budget lines meet at v=(cR-S)/(c-b).
        # The intersection enters/leaves the feasible triangle at S=bR or cR.
        cuts = [(w*x - y)/(w-a) for w in (b, c) if w > a]
        f = m1 = m2 = m3 = mp.zero
        for u, du in pieces(min(x, y/a), cuts):
            r, s = x-u, y-a*u
            inner = [(c*r-s)/(c-b)] if c > b else []
            for v, dv in pieces(min(r, s/b), inner):
                h = min(r-v, (s-b*v)/c) / 2
                p = -mp.expm1(-h)
                mass = du * dv * p
                f += mass
                m1 += u * mass
                m2 += v * mass
                m3 += du * dv * 2 * (p - h * mp.exp(-h))
        return f, m1, m2, m3, (a*m1+b*m2+c*m3)/f, max(m1,m2,m3)/(2*f)
