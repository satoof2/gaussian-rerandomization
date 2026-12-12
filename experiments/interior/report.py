"""Emit paired floor and interior results, including unsuccessful trials."""
import json

from .solve import interior


def cases():
    base = [.1, .5, 2.4], [2]*3
    first = interior(*base, .01, .18)
    yield "base", first
    yield "other_p", interior(*base, .02, .18)
    yield "near", interior([1, 1.0000000001, 3], [1, 2, 1], .05, .14)
    yield "ball", interior(*base, .01, first["boundary"]["m_p"])
    yield "inactive", interior(*base, .01, .5)
    yield "infeasible", interior(*base, .01, .1)
    yield "solver_budget", interior(*base, .01, .18, max_iter=1)
    yield "retry_budget", interior(*base, .01, .18, attempts=1)
    yield "loss_budget", interior(*base, .01, .18, max_loss=1e-10, attempts=6)


if __name__ == "__main__":
    for name, result in cases():
        print(json.dumps(dict(name=name, **result), allow_nan=False))
