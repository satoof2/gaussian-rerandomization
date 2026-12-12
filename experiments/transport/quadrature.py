"""Radial CDF and moments on one ray, including singular rays and endpoints."""
from functools import lru_cache

import numpy as np
from scipy.optimize import brentq
from scipy.special import betaln, gammainc, gammaincinv, gammaln, roots_legendre


@lru_cache
def rule(order):
    t, w = roots_legendre(order)
    return (t+1)/2, w/2


def triangle(delta, lam):
    """Uniform Dirichlet(1,1,1). Each slice is a segment with uniform mass."""
    a, b, c = lam
    left = delta[:, 1] >= 0
    r = np.where(left, -delta[:, 0], delta[:, 2])
    short = r / np.where(left, b-a, c-b)
    long = r / (c-a)
    near = 1 - (short+long)/2
    mean = np.column_stack((np.where(left, near, long/2), short/2,
                            np.where(left, long/2, near)))
    return mean * (2*short/(c-a))[:, None]


def fourier(delta, alpha, span):
    """Weighted direction densities by log-frequency inversion as in hgm.fourier_init."""
    # delta = lambda - s. Keep sub-ulp distances to the ends of narrow panels.
    scaled = delta/span
    step = 0.13
    freq = np.exp(np.arange(-37, 37-np.log(np.min(abs(scaled))), step))
    out = np.empty_like(delta)
    for start in range(0, len(delta), 32):
        block = scaled[start:start+32]
        den = 1 + 1j*block[:, None, :]*freq[None, :, None]
        phi = np.exp(-(alpha*np.log(den)).sum(axis=2))
        out[start:start+32] = (step/(np.pi*span))*alpha*(
            (phi*freq)[:, :, None]/den).real.sum(axis=1)
    return out


class Model:
    def __init__(self, lam, counts, p=0.01):
        self.lam, self.n = np.array(lam, float), np.array(counts, float)
        if (self.lam.ndim != 1 or not self.lam.size or self.lam.shape != self.n.shape
                or not np.isfinite(self.lam).all() or not np.isfinite(self.n).all()
                or np.any(self.lam <= 0) or np.any(np.diff(self.lam) <= 0)
                or np.any(self.n < 1) or np.any(self.n != np.floor(self.n))
                or not 0 < p < 1):
            raise ValueError("Require distinct increasing positive eigenvalues, positive "
                             "integer counts, and p in (0,1)")
        self.k = len(self.n)
        self.p = p
        self.shape = self.n.sum()/2
        self.q = 2*gammaincinv(self.shape, p)
        self.uniform = self.k == 3 and np.all(self.n == 2)

    def density(self, delta):
        if self.k == 2:
            # (P1,P2) is (1-t,t) with t ~ Beta(n2/2,n1/2).
            span = np.ptp(self.lam)
            frac = np.abs(delta[:, ::-1])/span
            a = self.n/2
            pdf = np.exp(np.log(frac)@(a-1)-betaln(*a))/span
            return frac*pdf[:, None]
        if self.uniform:
            return triangle(delta, self.lam)
        return fourier(delta, self.n/2, np.ptp(self.lam))


def panels(lam, z, uniform):
    """Split at z and resolve the boundary layer on the longer side of a close split."""
    edges = list(lam)
    if lam[0] < z < lam[-1] and z not in lam:
        edges.append(z)
    if not uniform:
        # Both a nearby ray and a nearby eigenvalue can create a thin
        # boundary layer in the adjacent, much wider integration panel.
        cuts = sorted(edges)
        for a, b, c in zip(cuts, cuts[1:], cuts[2:]):
            offset = (a if b-a < c-b else c)-b
            while 16*abs(offset) < max(b-a, c-b):
                offset *= 16
                edges.append(b-offset)
    # Resolve the radial factor y/s for highly unequal eigenvalues.
    for a, b in zip(lam, lam[1:]):
        while b > 16*a:
            a *= 16
            edges.append(a)
    return np.unique(edges)


class Ray:
    """Cache the direction quadrature during Brent iterations. No mixed moment at knots."""
    def __init__(self, model, z):
        self.model, self.z = model, z
        self.calls = 0
        lam = model.lam
        if model.k == 1 or z >= lam[-1]:
            self.s = lam[:1]
            self.weights = (model.n/model.n.sum())[None, :]
        else:
            edges = panels(lam, z, model.uniform)
            lo, hi = edges[:-1, None], edges[1:, None]
            width = hi-lo
            t, w = rule(48 if model.uniform else 64)
            if not model.uniform:
                # Flatten both endpoints twice for square-root and log singularities.
                for _ in range(2):
                    w = w*np.pi/2*np.sin(np.pi*t)
                    t = np.sin(np.pi*t/2)**2
            self.s = (lo + width*t).ravel()
            delta = np.where(t[:, None] < 0.5,
                             (lam-lo)[:, None, :]-width[:, :, None]*t[:, None],
                             (lam-hi)[:, None, :]+width[:, :, None]*t[::-1, None])
            density = model.density(delta.reshape(-1, model.k))
            self.weights = density*(width*w).reshape(-1, 1)
        if not np.allclose(self.weights.sum(axis=0), model.n/model.n.sum(),
                           atol=2e-11, rtol=0):
            raise ArithmeticError("Direction quadrature failed normalization")
        self.mass = self.weights.sum(axis=1)
        self.scale = np.minimum(1., z/self.s)/2

    def probability(self, x):
        self.calls += 1
        return self.mass @ gammainc(self.model.shape, x*self.scale)

    def root(self):
        model = self.model
        if model.k == 1 or self.z >= model.lam[-1]:
            return model.q * max(1., model.lam[0]/self.z)
        # Slightly expand the quantile bounds for roundoff close to the endpoints.
        lower = model.q * max(1., model.lam[0]/self.z)
        upper = model.q * model.lam[-1]/self.z
        return brentq(lambda x: self.probability(x)-model.p, lower*0.999, upper*1.001,
                      xtol=1e-15, rtol=2e-14)

    def warm_root(self, previous):
        """Safeguard Newton from the previous x using monotonicity of x and y."""
        lo, hi = sorted((previous.x, previous.y/self.z))
        x = previous.x
        for _ in range(8):
            err = self.probability(x)-self.model.p
            if abs(err) <= 1e-13*self.model.p:
                return x
            if err > 0:
                hi = x
            else:
                lo = x
            h = self.slope(x)
            trial = x-err/h if h > 0 else np.nan
            x = trial if lo < trial < hi else (lo+hi)/2
        return self.root()

    def slope(self, x):
        r = x*self.scale
        a = self.model.shape
        return self.mass @ np.exp(a*np.log(r)-r-gammaln(a))/x

    def evaluate(self, x):
        """Return F, v and the radial slope, using positive (d+2) CDF integrals."""
        m = self.model
        r = x*self.scale
        f = self.probability(x)
        v = (2*m.shape/(m.n*f)) * (gammainc(m.shape+1, r) @ self.weights)
        return f, v, self.slope(x)

    def initial(self, x):
        m = self.model
        if not m.lam[0] < self.z < m.lam[-1] or self.z in m.lam:
            raise ValueError("Mixed moments require a regular interior ray")
        r = x*self.scale
        q = np.exp(m.shape*np.log(r)-r-gammaln(m.shape))
        below = self.s < self.z
        t = (q*below) @ self.weights
        s = (q*(~below)/self.s) @ self.weights
        mixed = np.exp(m.shape*np.log(x/2)-x/2-gammaln(m.shape))/x
        g = m.density((m.lam-self.z)[None, :])[0]
        return np.r_[self.probability(x), t, s, mixed*g[:-1]]


class SharedRule:
    """Uniform three-block case. Reuse fixed direction nodes even when z moves."""
    def __init__(self, model):
        if not model.uniform:
            raise ValueError("The fixed-node comparator requires three blocks of size 2")
        self.full = Ray(model, model.lam[0])
        self.edges = panels(model.lam, model.lam[0], True)
        t, _ = rule(48)
        # Integral of a cardinal polynomial up to a moving upper limit.
        # In Legendre coordinates the degree-j coefficient uses P_(j+1)-P_(j-1).
        self.basis = np.polynomial.legendre.legvander(2*t-1, len(t)-1)[:, 1:]

    def ray(self, z):
        from scipy.special import eval_legendre

        i = np.searchsorted(self.edges, z)-1
        lo, hi = self.edges[i:i+2]
        t = 2*(z-lo)/(hi-lo)-1
        size = len(self.basis)
        p = eval_legendre(np.arange(size+1), t)
        fraction = (1+t+self.basis@(p[2:]-p[:-2]))/2
        # Integrate the two smooth branches separately. Clip the integral
        # at z, not the nodes: some of the effective weights are negative.
        start, end = i*size, (i+1)*size
        w = self.full.weights
        below = w[:start].sum(axis=0)+fraction@w[start:end]
        above = w[start:].copy()
        above[:size] *= (1-fraction)[:, None]
        weights = np.vstack((below, above))
        scale = np.r_[1., z/self.full.s[start:]]/2
        return SharedRay(self.full.model, z, scale, weights)


class SharedRay(Ray):
    def __init__(self, model, z, scale, weights):
        self.model, self.z = model, z
        self.calls = 0
        self.scale, self.weights = scale, weights
        self.mass = self.weights.sum(axis=1)
