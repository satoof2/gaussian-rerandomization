"""Numerical leftmost feasible ray on F=p."""
from dataclasses import dataclass, field
from numbers import Integral

import numpy as np
from scipy.special import gammainc

from experiments.transport.contour import Point, trace
from experiments.transport.quadrature import Model, Ray


@dataclass(frozen=True)
class Interval:
    left: float
    right: float
    state: str
    lower: float | None = None  # bounds on V, before numerical guard
    upper: float | None = None


@dataclass
class Result:
    status: str = "unresolved"
    method: str = "endpoints"
    reason: str = ""
    point: Point | None = None  # best directly evaluated feasible candidate
    z_interval: tuple[float, float] | None = None
    loss_interval: tuple[float, float] | None = None
    intervals: list[Interval] = field(default_factory=list)
    points: list[Point] = field(default_factory=list)
    splits: int = 0
    cdf_calls: int = 0
    moment_calls: int = 0

    @property
    def pending(self):
        return [i for i in self.intervals if i.state in ("width", "budget", "roundoff", "error")]

    @property
    def candidate_feasible(self):
        return self.point is not None

    @property
    def optimality(self):
        if self.status == "infeasible":
            return "inapplicable"
        return "unresolved" if self.status == "unresolved" else "numerical"


class _Search:
    def __init__(self, model, tau, z_tol, max_splits):
        self.model = model
        self.tau = tau
        self.z_tol = z_tol
        self.max_splits = max_splits
        self.result = Result()

    def at(self, z):
        m, out = self.model, self.result
        run = trace([z], m.lam, m.n, m.p, method="direct")
        point = run.points[0]
        if z == m.lam[-1]:
            # Use the specified p for exact float equality at the cap.
            point.worst = gammainc(m.shape+1, m.q/2)/m.p
            point.v.fill(point.worst)
            point.loss = (m.n @ m.lam)*point.worst
        if not np.isfinite(point.loss):
            raise ArithmeticError("nonfinite loss")
        out.points.append(point)
        out.cdf_calls += run.counts["cdf"]
        if point.worst <= self.tau and (out.point is None or z < out.point.z):
            out.point = point
        return point

    def bound(self, x, y):
        """G1(x,y)/(n1*p). The off-contour rectangle has probability different from p."""
        m = self.model
        self.result.moment_calls += 1
        ray = Ray(m, y/x)
        value = (2*m.shape/(m.n[0]*m.p)) * (gammainc(m.shape+1, x*ray.scale) @ ray.weights[:, 0])
        if not np.isfinite(value) or value < 0:
            raise ArithmeticError("invalid rectangle moment")
        return value

    def finish(self, status, reason, left=None):
        out = self.result
        out.status, out.reason = status, reason
        if out.point is not None:
            left = left or out.point
            out.z_interval = (left.z, out.point.z)
            out.loss_interval = (left.loss, out.point.loss)
        return out

    def stop(self, left, right):
        if right.z-left.z <= self.z_tol:
            return "width"
        if self.result.splits >= self.max_splits:
            return "budget"
        mid = left.z + (right.z-left.z)/2
        if not left.z < mid < right.z:
            return "roundoff"
        return None

    def bisect(self, left, right):
        out = self.result
        out.method = "bisection"
        while True:
            reason = self.stop(left, right)
            if reason:
                status = "joint" if reason == "width" else "unresolved"
                state = "bracket" if status == "joint" else reason
                out.intervals.append(Interval(left.z, right.z, state, right.worst, left.worst))
                return self.finish(status, reason, left)
            out.splits += 1
            mid = self.at(left.z + (right.z-left.z)/2)
            if mid.worst <= self.tau:
                right = mid
            else:
                left = mid

    def subdivide(self, knots):
        out = self.result
        stack = list(zip(knots, knots[1:]))[::-1]
        first_pending = None
        while stack:
            left, right = stack.pop()
            # Evaluate all original sectors. Descendants to the right of a
            # candidate can be discarded by strict increase of L alone.
            if left.z >= out.point.z and left.z not in self.model.lam:
                out.intervals.append(Interval(left.z, right.z, "later"))
                continue
            low = self.bound(right.x, left.y)
            high = self.bound(left.x, right.y)
            # Heuristic margin, not an interval arithmetic error bound.
            guard = 1e-12
            if low > min(left.worst, right.worst)+guard or high < max(left.worst, right.worst)-guard:
                raise ArithmeticError("rectangle inconsistent with endpoints")
            if low > self.tau+guard:
                state = "excluded"
            elif high <= self.tau-guard:
                state = "feasible"
            elif left.z >= out.point.z:
                state = "later"
            else:
                state = self.stop(left, right)
                if state is None:
                    out.splits += 1
                    mid = self.at(left.z + (right.z-left.z)/2)
                    stack.extend([(mid, right), (left, mid)])
                    continue
                first_pending = first_pending or left
            out.intervals.append(Interval(left.z, right.z, state, low, high))

        if first_pending is not None:
            reasons = sorted({i.state for i in out.pending})
            return self.finish("unresolved", "+".join(reasons), first_pending)
        return self.finish("joint", "left side excluded")

    def run(self):
        m = self.model
        ball = self.at(m.lam[-1])
        if self.tau == ball.worst:
            return self.finish("isotropic" if m.k == 1 else "X", "ball minimum")
        if abs(self.tau-ball.worst) < 1e-12:
            self.result.intervals.append(Interval(m.lam[0], m.lam[-1], "roundoff"))
            left = self.at(m.lam[0]) if m.k > 1 and self.tau > ball.worst else ball
            return self.finish("unresolved", "near ball minimum", left)
        if self.tau < ball.worst:
            return self.finish("infeasible", "below ball minimum")
        if m.k == 1:
            return self.finish("isotropic", "single ray")
        euclidean = self.at(m.lam[0])
        if euclidean.worst <= self.tau:
            return self.finish("Y", "left endpoint feasible")
        if m.k == 2 or m.uniform:
            return self.bisect(euclidean, ball)
        self.result.method = "rectangles"
        knots = [euclidean, *(self.at(z) for z in m.lam[1:-1]), ball]
        return self.subdivide(knots)


def solve(lam, counts, p, tau, *, z_tol=1e-11, max_splits=128):
    """Use an absolute z tolerance and a global budget of midpoint evaluations."""
    if (not np.isfinite(tau) or not np.isfinite(z_tol) or z_tol <= 0
            or not isinstance(max_splits, Integral) or max_splits < 0):
        raise ValueError("Expected finite tau, positive z_tol and nonnegative integer max_splits")
    m = Model(lam, counts, p)
    search = _Search(m, tau, z_tol, max_splits)
    try:
        return search.run()
    except (ArithmeticError, RuntimeError, ValueError) as exc:
        # A failed evaluation cannot exclude even a single unsampled contact.
        out = search.result
        end = out.point.z if out.point is not None else m.lam[-1]
        out.intervals = [Interval(m.lam[0], end, "error")]
        out.reason = str(exc)
        return out
