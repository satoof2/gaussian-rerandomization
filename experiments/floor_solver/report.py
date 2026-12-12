"""Emit one JSON record per numerical calibration."""
import json

from .solve import solve


def cases():
    base = [.1, .5, 2.4], [2, 2, 2]
    tol = 1e-12
    ref = solve(*base, .01, .18, tol)
    yield "base", ref
    yield "other_p", solve(*base, .02, .18, tol)
    yield "ball", solve(*base, .01, ref["m_p"], tol)
    yield "euclidean_edge", solve(*base, .01, ref["v_E"], tol)
    yield "inactive", solve(*base, .01, .5, tol)
    yield "infeasible", solve(*base, .01, .1, tol)
    yield "isotropic", solve([2], [1], .05, .2, tol)
    yield "near", solve([1, 1 + 1e-10, 3], [1, 2, 1], .05, .14, tol)
    yield "budget", solve(*base, .01, .18, tol, max_iter=1)


if __name__ == "__main__":
    for name, row in cases():
        print(json.dumps(dict(name=name, **row), allow_nan=False))
