"""Trace F(x,zx)=p on a monotone grid. See README.md for error and timing conventions."""
from collections import Counter
from contextlib import contextmanager
from dataclasses import dataclass, field
from itertools import groupby
from time import perf_counter

import numpy as np
from hgm.moment_system import derivative
from scipy.integrate import solve_ivp
from scipy.interpolate import BarycentricInterpolator

from .quadrature import Model, Ray, SharedRule


@dataclass
class Point:
    z: float
    x: float
    y: float
    f: float  # recomputed at the returned thresholds
    v: np.ndarray
    loss: float
    worst: float
    source: str
    reason: str = ""
    state: np.ndarray | None = None  # full reduced HGM state only on transported rays


@dataclass
class Run:
    points: list[Point] = field(default_factory=list)
    rejected: list[Point] = field(default_factory=list)
    times: Counter = field(default_factory=Counter)
    counts: Counter = field(default_factory=Counter)

    @contextmanager
    def phase(self, name):
        start = perf_counter()
        try:
            yield
        finally:
            self.times[name] += perf_counter()-start


def _direct(model, z, run, source, reason="", shared=None):
    with run.phase(source):
        ray = shared.ray(z) if shared else Ray(model, z)
        if source == "warm" and run.points:
            x = ray.warm_root(run.points[-1])
        else:
            x = ray.root()
        f, v, h = ray.evaluate(x)
        run.counts["cdf"] += ray.calls
        run.counts["roots"] += int(ray.calls > 1)
        run.counts[source] += 1
        if not (np.isfinite([x, z*x, f, h, *v]).all() and h > 0 and
                abs(f-model.p) <= 1e-10*model.p and np.all((v > 0) & (v <= 1+1e-10))):
            raise ArithmeticError(f"Direct evaluation unresolved at z={z}")
        return Point(z, x, z*x, f, v, (model.n*model.lam)@v, max(v), source, reason)


def _transport(model, zs, run):
    """One open sector. The first requested safe ray is the seed in either direction."""
    sector = np.searchsorted(model.lam, zs[0])
    left, right = model.lam[sector-1:sector+1]
    phase = "restart" if run.counts["seeds"] else "init"
    with run.phase(phase):
        run.counts["seeds"] += 1
        ray = Ray(model, zs[0])
        x0 = ray.root()
        u0 = ray.initial(x0)
        run.counts["cdf"] += ray.calls
        run.counts["roots"] += 1
        if not np.isfinite(u0).all() or abs(u0[0]-model.p) > 1e-10*model.p:
            raise ArithmeticError("Bad initial state")

    def rhs(z, w):
        run.counts["rhs"] += 1
        x = w[0]
        if not (x > 0 and left < (x*z)/x < right and np.isfinite(w).all()):
            raise ArithmeticError("Invalid intermediate state or sector")
        a, b = map(np.asarray, derivative(x, z*x, w[1:], model.lam, model.n))
        h = a[0]+z*b[0]
        if not (h > 0 and np.isfinite(h)):
            raise ArithmeticError("Nonpositive or invalid radial slope")
        return (x/h)*np.r_[-b[0], a[0]*b-b[0]*a]

    with run.phase("ode"):
        start = np.r_[x0, u0]
        if len(zs) == 1:
            rhs(zs[0], start)
            values = start[None, :]
        else:
            sol = solve_ivp(rhs, (zs[0], zs[-1]), start, t_eval=zs, method="DOP853",
                            rtol=1e-11, atol=1e-13)
            if not sol.success:
                raise ArithmeticError(sol.message)
            values = sol.y.T
        k = model.k
        u = values[:, 1:]
        v = 1-2*(u[:, 1:k+1]+model.lam*u[:, k+1:2*k+1])/(model.n*u[:, :1])
        return list(zip(values[:, 0], v, u, strict=True))


def _interpolate(model, zs, run, degree):
    # Chebyshev-Lobatto nodes on log(z), independently for each sector.
    with run.phase("interpolate"):
        j = np.searchsorted(model.lam, zs[0])
        a, b = np.log(model.lam[j-1:j+1])
        t = np.cos(np.arange(degree+1)*np.pi/degree)
        nodes = np.exp(a+(t+1)*(b-a)/2)
        nodes[[0, -1]] = model.lam[[j, j-1]]
        weights = (-1.)**np.arange(degree+1)
        weights[[0, -1]] /= 2
    samples = [_direct(model, z, run, "nodes") for z in nodes]
    with run.phase("interpolate"):
        data = np.array([[p.x, *p.v] for p in samples])
        poly = BarycentricInterpolator(t, data, wi=weights)
        values = poly(2*(np.log(zs)-a)/(b-a)-1)
        return [(row[0], row[1:], None) for row in values]


def _check(model, z, candidate, method, run, tol):
    x, v, u = candidate
    if (not np.isfinite([x, *v]).all() or x <= 0 or np.any(v <= 0)
            or (u is not None and not np.isfinite(u).all())):
        return None
    ray = Ray(model, z)
    f, actual, h = ray.evaluate(x)
    run.counts["cdf"] += ray.calls
    loss = (model.n*model.lam)@v
    point = Point(z, x, z*x, f, v, loss, max(v), method, state=u)
    # The residual divided by H estimates the x error, not a guaranteed bound.
    if not (h > 0 and abs(f-model.p) <= tol*model.p
            and abs(f-model.p) <= tol*h*min(1., 1./z)
            and np.max(abs(v-actual)) <= tol
            and abs(loss-(model.n*model.lam)@actual) <= tol):
        run.rejected.append(point)
        return None
    return point


def trace(zs, lam=(0.1, 0.5, 2.4), counts=(2, 2, 2), p=0.01, *,
          method="hgm", tol=1e-8, degree=24, guard=1e-4):
    """Return a Run in input order. Strictly increasing and decreasing grids are supported."""
    start = perf_counter()
    run = Run()
    with run.phase("setup"):
        model = Model(lam, counts, p)
        grid = np.asarray(zs, float)
        if (grid.ndim != 1 or not grid.size or not np.isfinite(grid).all()
                or np.any(grid <= 0) or not (np.all(np.diff(grid) > 0)
                                             or np.all(np.diff(grid) < 0))):
            raise ValueError("Expected a strictly monotone positive finite grid")
        if (method not in ("hgm", "direct", "warm", "reuse", "interpolate") or not 0 < tol < 1
                or not isinstance(degree, int) or degree < 2 or not 0 <= guard < 0.5):
            raise ValueError("Invalid method, tolerance or interpolation degree")

    if method == "reuse":
        with run.phase("shared_rule"):
            shared = SharedRule(model)

    def region(z):
        if z <= model.lam[0] or z >= model.lam[-1]:
            return "single"
        j = np.searchsorted(model.lam, z)
        a, b = model.lam[j-1:j+1]
        if min(z-a, b-z) <= max(guard*(b-a), 1e-8*b):
            return "guard"
        return j if method in ("hgm", "interpolate") else method

    for key, group in groupby(grid, region):
        block = np.array(list(group))
        if key == "reuse":
            for z in block:
                try:
                    pt = _direct(model, z, run, key, shared=shared)
                except (ArithmeticError, ValueError, RuntimeError) as exc:
                    pt = _direct(model, z, run, "fallback", str(exc))
                run.points.append(pt)
            continue
        if isinstance(key, str):
            run.points.extend(_direct(model, z, run, key) for z in block)
            continue
        try:
            with np.errstate(divide="raise", invalid="raise", over="raise"):
                candidates = (_transport(model, block, run) if method == "hgm"
                              else _interpolate(model, block, run, degree))
        except (ArithmeticError, ValueError, RuntimeError) as exc:
            run.points.extend(_direct(model, z, run, "fallback", str(exc)) for z in block)
            continue
        for z, candidate in zip(block, candidates, strict=True):
            with run.phase("check"):
                run.counts["checks"] += 1
                point = _check(model, z, candidate, method, run, tol)
            if point is None:
                point = _direct(model, z, run, "fallback", "residual or moment check")
            run.points.append(point)
    run.times["total"] = perf_counter()-start
    return run
