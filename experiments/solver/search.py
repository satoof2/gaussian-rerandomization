"""Spectrum (0.1, 0.5, 2.4), three blocks of size two."""
from dataclasses import dataclass

import numpy as np
from scipy.optimize import brentq

from experiments.transport.contour import Point, trace


@dataclass
class Result:
    status: str
    point: Point | None = None
    reason: str = ""


def solve(p, tau, *, maxiter=100):
    """Numerical estimates only. The reference certificate is separate."""
    if not 0 < p < 1 or not np.isfinite(tau):
        raise ValueError("Expected 0 < p < 1 and finite tau")

    def at(z):
        return trace([z], p=p, method="direct").points[0]

    try:
        ball = at(2.4)
        if tau == ball.worst:
            return Result("X", ball)
        if abs(tau-ball.worst) < 1e-12:
            return Result("unresolved", reason="near X endpoint")
        if tau < ball.worst:
            return Result("infeasible")
        euclidean = at(0.1)
        if tau >= euclidean.worst:
            return Result("Y", euclidean)
        z = brentq(lambda t: at(t).worst-tau, 0.1, 2.4,
                   xtol=1e-14, maxiter=maxiter)
        point = at(z)
        if abs(point.worst-tau) > 1e-11:
            return Result("unresolved", reason="large cap residual")
        return Result("joint", point)
    except (ArithmeticError, RuntimeError, ValueError) as exc:
        return Result("unresolved", reason=str(exc))
