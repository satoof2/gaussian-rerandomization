"""Reproduce the numerical joint comparisons from the project root."""
from collections import Counter

from experiments.solver.certificate import certify
from .search import solve


def vector(values):
    return "[" + ", ".join(f"{x:.16g}" for x in values) + "]"


def main():
    lam = (.1, .5, 2.4)
    cases = [
        ("reference", lam, (2, 2, 2), .18, 1e-11, 128),
        ("two", (.1, 2.4), (2, 4), .18, 1e-11, 128),
        ("singular", lam, (1, 2, 1), .07, 1e-5, 128),
        ("close", (1., 1.+1e-10, 2.), (1, 2, 1), .054, 1e-4, 64),
        ("budget", lam, (1, 2, 1), .07, 1e-5, 0),
        ("infeasible", lam, (1, 2, 1), .04, 1e-5, 128),
    ]
    for name, weights, counts, tau, tol, budget in cases:
        if name != "reference":
            print()
        out = solve(weights, counts, .01, tau, z_tol=tol, max_splits=budget)
        print(f"{name}  lam={weights} n={counts} p=0.01 tau={tau} z_tol={tol} max_splits={budget}")
        print(f"  {out.method} status={out.status} stop={out.reason} "
              f"candidate_feasible={out.candidate_feasible} optimality={out.optimality}")
        print(f"  points={len(out.points)} cdf={out.cdf_calls} rectangle_moments={out.moment_calls} "
              f"splits={out.splits} intervals={dict(Counter(i.state for i in out.intervals))}")
        pt = out.point
        if pt:
            print(f"  z={pt.z:.16g} x={pt.x:.16g} y={pt.y:.16g} F={pt.f:.16g} F-p={pt.f-.01:.3g}")
            print(f"  v={vector(pt.v)} L={pt.loss:.16g} V={pt.worst:.16g} V-tau={pt.worst-tau:.3g}")
        if out.z_interval:
            print(f"  numerical z*={vector(out.z_interval)} L*={vector(out.loss_interval)}")
        for i in out.pending:
            bounds = vector([i.lower, i.upper]) if i.lower is not None else "unknown"
            print(f"  pending {i.state} z={vector([i.left, i.right])} V={bounds}")
        if name == "reference":
            _, _, lo, hi = certify()
            print(f"  certified joint loss bounds (rounded)={vector([float(lo), float(hi)])} "
                  f"candidate inside={lo < pt.loss < hi}")


if __name__ == "__main__":
    main()
