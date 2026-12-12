"""Reproduce the Gaussian and finite-population pilot examples."""
import hashlib
import sys
from pathlib import Path

import numpy as np
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
from scipy.stats import chi2

from hgm.moment_system import derivative, initial

P = 0.01
X = chi2.ppf(0.02, 6)


def calibrate(lam, counts):
    def residual(y):
        return initial(X, y, lam, counts)[0] - P

    y = brentq(residual, X * (lam[0] + 1e-5), X * (lam[-1] - 1e-5))
    u = initial(X, y, lam, counts)
    k = len(lam)
    v = 1 - 2 * (u[1:k+1] + lam*u[k+1:2*k+1]) / (counts*u[0])
    print("spectrum", lam, "x,y", X, y, "F,L,V", u[0], (counts*lam)@v, max(v))
    return y, u


def gaussian():
    lam = np.array([0.1, 0.5, 2.4])
    counts = np.array([2, 2, 2])
    y, u = calibrate(lam, counts)

    def rhs(z, state):
        x = state[0]
        a, b = map(np.asarray, derivative(x, x*z, state[1:], lam, counts))
        scale = x / (a[0] + z*b[0])
        return scale * np.r_[-b[0], a[0]*b - b[0]*a]

    start = y/X
    sol = solve_ivp(rhs, (start, 1.2), np.r_[X, u], method="DOP853",
                    t_eval=np.linspace(start, 1.2, 21), rtol=1e-11, atol=1e-13)
    if not sol.success:
        raise RuntimeError(sol.message)
    ref = np.array([initial(x, x*z, lam, counts) for x,z in zip(sol.y[0], sol.t)])
    print("max direct probability error, max state difference",
          max(abs(ref[:,0]-P)), np.max(abs(sol.y[1:].T-ref)))

    # For multiplicities of two, Y is a sum of three independent exponentials.
    def cdf(t, weights):
        return 1 - sum(np.exp(-t/(2*w))*np.prod([w/(w-v) for v in weights if v != w])
                       for w in weights)

    t = brentq(lambda s: cdf(s, lam)-P, 0, 10)
    h = 1e-5
    grad = np.array([(cdf(t,lam+h*e)-cdf(t,lam-h*e))/(2*h) for e in np.eye(3)])
    ratios = 1 + lam*grad/P
    print("Euclidean y,L,V", t, (counts*lam)@ratios, max(ratios))
    ratio = chi2.cdf(chi2.ppf(P, 6), 8)/P
    print("Mahalanobis L,V", 6*ratio, ratio)


def finite(path):
    sha = "4e5416394a1ee08939ab9001dbc563c05fa0956757acf2976c857991fb845631"
    if hashlib.sha256(path.read_bytes()).hexdigest() != sha:
        raise ValueError("Unexpected jtrain2 CSV version")
    data = np.genfromtxt(path, names=True, delimiter=",")
    w = np.column_stack([data[c] for c in ("age","educ","married","nodegree","re74","re75")])
    w = (w-w.mean(axis=0))/w.std(axis=0, ddof=1)
    lam, q = np.linalg.eigh(np.cov(w.T))
    y, _ = calibrate(lam, np.ones(6))
    n, m = len(w), 185
    rng = np.random.default_rng(20261212)
    accepted = []
    for _ in range(200):
        keys = rng.random((1000, n))
        ix = np.argpartition(keys, m-1, axis=1)[:,:m]
        d = w[ix].sum(axis=1)*np.sqrt(n/(m*(n-m)))
        z = (d@q)/np.sqrt(lam)
        accepted.append(z[((d*d).sum(axis=1)<=y) & ((z*z).sum(axis=1)<=X)])
    z = np.vstack(accepted)
    print("accepted / 200000, L, V", len(z), ((z*z)@lam).mean(),
          np.linalg.eigvalsh(np.cov(z.T, ddof=0))[-1])


if __name__ == "__main__":
    gaussian()
    if len(sys.argv) > 1:
        finite(Path(sys.argv[1]))
