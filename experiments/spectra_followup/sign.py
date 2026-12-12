"""Integer bounds for the sign of dV/dz on a specified interval. See local.md."""
from fractions import Fraction
from math import isqrt

SCALE = 10**16
BINS = 4096
ORDERS = (64, 128, 256, 512, 1024)


def sqrt_floor(q):
    return isqrt(q.numerator * SCALE**2 // q.denominator)


def cdf_bounds(counts, r, middle=None):
    """CDF of the normalized residual direction (T-b)/(d-b), times SCALE."""
    if r in (0, 1):
        return int(r)*SCALE, int(r)*SCALE
    if counts == (2, 3) or counts == (2, 1):
        v = SCALE - sqrt_floor((1-r)**counts[1])
        return v-1, v
    if counts == (4, 4):
        v = int(SCALE * r**2 * (3-2*r))
        return v, v+1
    if counts == (2, 2, 1):
        a = sqrt_floor(r**3)
        b = sqrt_floor(max(0, r-middle)**3 / (1-middle))
        return int((a-b-1)//middle), int(-((b-a-1)//middle))
    raise ValueError("unsupported residual distribution")


def cells(lam, counts, n):
    """Unnormalized product masses. P and T are scaled by n² and n²*D."""
    a, b, d = lam[0], lam[1], lam[-1]
    middle = Fraction(lam[2]-b, d-b) if len(lam) == 4 else None
    residual, first = [], []
    prev = (0, 0)
    for j in range(n):
        r = Fraction((j+1)**2, n*n)
        cur = cdf_bounds(counts[1:], r, middle)
        residual.append((b*n*n+(d-b)*j*j, b*n*n+(d-b)*(j+1)**2,
                         max(0, cur[0]-prev[1]), cur[1]-prev[0]))
        prev = cur
        if counts[0] == 1:
            power = sum(counts)-3
            low = sqrt_floor((1-r)**power)
            high = sqrt_floor((1-Fraction(j*j, n*n))**power)+1
            first.append((j*j, (j+1)**2, low, high))
        elif counts == (4, 4, 4):
            low = SCALE*(j*(n-j-1)**3)//n**4
            high = SCALE*((j+1)*(n-j)**3)//n**4 + 1
            first.append((j*n, (j+1)*n, low, high))
        else:
            raise ValueError("unsupported first block")
    return first, residual


def check(lam, counts, left, right, n):
    """Return sufficient bounds, or None. Treat input floats as exact dyadics."""
    counts = tuple(counts)
    if counts not in ((1, 2, 1), (1, 2, 3), (1, 2, 2, 1), (4, 4, 4)):
        raise ValueError("unsupported shape")
    if not (len(lam) == len(counts) and 0 < lam[0] < left <= right < lam[-1]
            and all(x < y for x, y in zip(lam, lam[1:])) and n > 0):
        raise ValueError("interior ratio interval required")
    values = [Fraction(x) for x in (*lam, left, right)]
    den = max(x.denominator for x in values)
    if any(den % x.denominator for x in values):
        raise ValueError("expected dyadic inputs")
    *weights, l, u = [int(x*den) for x in values]
    first, residual = cells(weights, counts, n)
    m = n*n
    a, end = weights[0]*m, weights[-1]*m*m
    l, u = l*m*m, u*m*m

    # X boundary. Lower numerator, upper probability.
    num = prob = 0
    for p0, p1, w0, w1 in first:
        for t0, t1, v0, v1 in residual:
            if a*p1 + t0*(m-p1) >= u:
                break
            prob += w1*v1
            if a*p0 + t1*(m-p0) <= l:
                num += p0*w0*v0
    h = num*SCALE//(m*prob)
    if not h:
        return None

    # Y boundary. Bound all signed upper tails simultaneously.
    power = sum(counts)//2
    drops = [0]*(BINS+1)
    for p0, p1, w0, w1 in first:
        for t0, t1, v0, v1 in residual:
            hi = a*p0 + t1*(m-p0)
            if hi <= l:
                continue
            lo = max(l, a*p1 + t0*(m-p1))
            divisor = m*max(lo, u)
            diff = SCALE*p1*u - h*divisor
            if diff > 0:
                index = -(-((hi-l)*BINS)//(end-l))
                mass, s = w1*v1, lo
            else:
                index = (lo-l)*BINS//(end-l)
                mass, s = w0*v0, hi
            drops[index] += -((-diff*mass*l**power)//(divisor*s**power))

    tail = worst = 0
    for change in reversed(drops[1:]):
        tail += change
        worst = max(worst, tail)
    if worst > 0 or tail >= 0:
        return None
    return dict(n=n, H_scaled=h, tail_upper=tail, max_tail_upper=worst)
