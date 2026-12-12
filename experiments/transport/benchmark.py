"""Reproduce pilot and compare checked runs. python -m experiments.transport.benchmark"""
import platform
from time import perf_counter

import numpy as np
import scipy
from hgm.moment_system import initial
from scipy.optimize import brentq
from scipy.special import gammainc, roots_legendre

from experiments.reference.integral import WEIGHTS, X, Y, integrate
from .contour import trace

P = 0.01
TOL = 1e-8
LAM = np.array(WEIGHTS, float)
PILOT = np.linspace(float(Y)/float(X), 1.2, 21)


class Reference:
    """reference conditional integral in double precision, rescaled by x on a fixed ray."""
    def __init__(self, z, order=16):
        a, b, c = LAM
        t, w = roots_legendre(order)
        t, w = (t+1)/2, w/2
        # u=R1/x, v=R2/x. Breakpoints are independent of x.
        cuts = np.unique(np.clip([0, (b-z)/(b-a), (c-z)/(c-a), 1], 0, 1))
        du = np.diff(cuts)[:, None]
        u = (cuts[:-1, None]+du*t).reshape(-1, 1)
        wu = (du*w).reshape(-1, 1)
        r, s = 1-u, z-a*u
        upper = np.minimum(r, s/b)
        split = np.clip((c*r-s)/(c-b), 0, upper)
        lo = np.hstack((np.zeros_like(u), split))
        dv = np.hstack((split, upper-split))
        v = (lo[:, :, None]+dv[:, :, None]*t).reshape(len(u), -1)
        self.weight = wu*(dv[:, :, None]*w).reshape(v.shape)/4
        self.u, self.v = u, v
        self.rate = -(u+v)/2
        self.h = np.maximum(0, np.minimum(r-v, (s-b*v)/c))/2

    def evaluate(self, x):
        w = x*x*self.weight*np.exp(x*self.rate)
        h = x*self.h
        mass = -np.expm1(-h)*w
        f = mass.sum()
        g = np.array([x*(mass*self.u).sum(), x*(mass*self.v).sum(),
                      2*(w*gammainc(2, h)).sum()])
        return np.array([f, LAM@g/f, max(g)/(2*f), *(g/(2*f))])

    def root(self):
        def residual(x):
            return -x*x*(self.weight*np.exp(x*self.rate)*np.expm1(-x*self.h)).sum()-P
        return brentq(residual, 0., 8., xtol=1e-14)


def audit(points):
    """Independent threshold roots and residuals at actual output points."""
    errors = []
    for pt in points:
        ref = Reference(pt.z)
        x = ref.root()
        _, loss, worst, *v = ref.evaluate(x)
        f, *_ = ref.evaluate(pt.x)
        errors.append([f-P, pt.x-x, pt.y-pt.z*x, pt.loss-loss, pt.worst-worst, *(pt.v-v)])
    errors = np.abs(errors)
    failed = (~np.isfinite(errors) | (errors > TOL*np.array([P, 1, 1, 1, 1, 1, 1, 1]))).any(axis=1)
    return errors.max(axis=0), failed.sum()


def pilot():
    result = trace(PILOT)
    states = np.array([initial(pt.x, pt.y, LAM, np.full(3, 2)) for pt in result.points])
    diff = np.max(abs(states-np.array([pt.state for pt in result.points])))
    print("pilot 21: max abs(F-p), max component error vs hgm.initial",
          max(abs(states[:, 0]-P)), diff)
    # Spot-check vectorization against the multiprecision implementation.
    errors = []
    for z in [0.1, 0.499999, 0.5, 0.500001, PILOT[0], 2.4]:
        ray = Reference(z)
        x = ray.root()
        f, *g, loss, worst = integrate(WEIGHTS, str(x), str(x*z), 40, 24)
        errors.append(abs(ray.evaluate(x)-np.array([f, loss, worst, *(r/(2*f) for r in g)], float)))
    print("reference spot check max abs(F,L,V,v1,v2,v3)", np.max(errors, axis=0))


def compare(name, zs):
    methods = ("direct", "warm", "reuse", "interpolate", "hgm")
    runs = {m: [] for m in methods}
    for m in methods:
        trace(zs, method=m, tol=TOL)  # warm up imports and quadrature nodes
    for i in range(5):
        for method in methods[i:]+methods[:i]:
            runs[method].append(trace(zs, method=method, tol=TOL))
    print(f"\n{name} n={len(zs)}")
    for method in methods:
        samples = sorted(runs[method], key=lambda r: r.times["total"])
        result = samples[2]
        start = perf_counter()
        errors, failures = audit(result.points)
        seconds = perf_counter()-start
        print(method, "total ms sorted", *(round(1000*r.times["total"], 3) for r in samples))
        print("  median ms", " ".join(f"{k}={1000*v:.3f}" for k,v in result.times.items()))
        print("  counts", " ".join(f"{k}={v}" for k,v in result.counts.items()))
        print(f"  audit ms={seconds*1000:.3f} total+audit ms={(seconds+result.times['total'])*1000:.3f}")
        print("  max |F-p| |dx| |dy| |dL| |dV| |dv1| |dv2| |dv3|", *(f"{e:.4g}" for e in errors))
        if result.rejected:
            raw, nbad = audit(result.rejected)
            print("  rejected z", *(float(pt.z) for pt in result.rejected))
            print(f"  before fallback: failed among rejected={nbad}/{len(result.rejected)}",
                  "max abs errors", *(f"{e:.4g}" for e in raw))
        print(f"  fallback={result.counts['fallback']} failed={failures}/{len(zs)} ({failures/len(zs):.2%})")


def sensitivity():
    """Vary the last and first safe query independently around the middle knot."""
    print("\nSensitivity vs direct angular solves, lambda=(0.5,1,1.5), z increasing")
    print("n stop restart M2(left) M2(right) rhs fallback max raw |dx,dy| |dv| |dL| |dV|")
    for n in ([2, 2, 2], [1, 2, 1]):
        for stop, restart in [(1e-2, 1e-2), (1e-4, 1e-2), (1e-6, 1e-2),
                              (1e-2, 1e-4), (1e-2, 1e-6)]:
            zs = [.75, 1-stop, 1., 1+restart, 1.25]
            run = trace(zs, [.5, 1., 1.5], n, guard=0)
            ref = trace(zs, [.5, 1., 1.5], n, method="direct")
            raw = {pt.z: pt for pt in run.points+run.rejected}
            errors = []
            for q in ref.points:
                pt = raw[q.z]
                errors.append([max(abs(pt.x-q.x), abs(pt.y-q.y)), max(abs(pt.v-q.v)),
                               abs(pt.loss-q.loss), abs(pt.worst-q.worst)])
            print(n, stop, restart, *(round(raw[z].state[-1], 7) for z in (zs[1], zs[3])),
                  run.counts["rhs"], run.counts["fallback"],
                  *(f"{e:.4g}" for e in np.max(errors, axis=0)))


if __name__ == "__main__":
    print(platform.platform(), platform.machine(), platform.python_version(),
          "numpy", np.__version__, "scipy", scipy.__version__)
    print("lambda", *LAM, "counts 2 2 2 p", P, "absolute F tolerance", TOL*P,
          "absolute x,y,L,V,vi tolerance", TOL)
    pilot()
    compare("pilot", PILOT)
    for size in (257, 1025):
        grid = np.unique(np.r_[np.geomspace(0.1, 2.4, size), 0.100001, 0.499999,
                               0.5, 0.500001, 2.399999])
        compare("ascending", grid)
        if size == 257:
            compare("descending", grid[::-1])
    compare("reverse stress", [2.3998, 1.2, .6, .5002, .49995, .3, .25, .15, .10005])
    sensitivity()
