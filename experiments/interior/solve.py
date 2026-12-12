"""Move a pending floor boundary towards the ball under explicit budgets."""
from math import fsum, isfinite, nextafter
from time import perf_counter

from experiments.floor_solver.solve import quantile, solve
from .check import compare, enclose, outward, rational


def interior(lam, counts, p, tau, *, margin=1e-8, max_loss=1e-7, attempts=24,
             tol=1e-12, max_iter=100, max_terms=8192):
    if not (isfinite(margin) and margin > 0 and isfinite(max_loss) and max_loss >= 0
            and type(attempts) is int and attempts >= 0):
        raise ValueError("positive margin and nonnegative loss and retry budgets required")
    base = solve(lam, counts, p, tau, tol, max_iter=max_iter, max_terms=max_terms)
    start = perf_counter()
    trials = []
    result = dict(boundary=base, margin=margin, max_loss=max_loss, attempts=attempts,
                  trials=trials)

    def finish(status, reason):
        return dict(result, status=status, reason=reason, extra_s=perf_counter()-start)

    if base["case"] != "interior":
        status = "inactive" if base["status"] == "feasible" else base["status"]
        return finish(status, base["reason"])
    if not attempts:
        return finish("pending", "retry budget exhausted")

    lam, counts = base["lam"], base["counts"]
    exact = counts == [2, 2, 2]
    lo, ball = base["c"], max(lam)
    hi = None
    step = lo * margin
    try:
        if exact:
            bounds = result["boundary_bounds"] = enclose(base, base)
            lower = rational(bounds["B"][0])
        elif len(set(base["weights"])) == 2:
            result["boundary_check"] = compare(base, base)
        else:
            return finish("pending", "no independent check for these weights")

        for _ in range(attempts):
            if hi is None:
                c = min(ball, max(nextafter(lo, ball), base["c"] + step))
                step *= 2
            else:
                c = lo + (hi-lo)/2
            if c <= lo or c == hi:
                return finish("pending", "floor resolution exhausted")
            weights = [max(c, x) for x in lam]
            row = quantile(weights, counts, p, tol, max_terms=max_terms)
            loss = fsum(n*x*r for n, x, r in zip(counts, lam, row["v"]))
            if not isfinite(loss):
                raise ArithmeticError("nonfinite loss")
            row.update(c=c, weights=weights, L=loss, V=max(row["v"]),
                       V_minus_tau=max(row["v"])-tau, F_minus_p=row["F"]-p,
                       delta_L=loss-base["L"])
            trials.append(row)

            if exact:
                bounds = row["bounds"] = enclose(base, row)
                gap = rational(bounds["L"][1]) - lower
                row["gap_upper"] = outward(gap, True)
                enough = rational(bounds["V"][1]) + rational(margin) <= rational(tau)
                affordable = gap <= rational(max_loss)
                if enough and gap < 0:
                    raise ArithmeticError("inconsistent dual bound")
                if enough and affordable:
                    return finish("certified", "exact quantile meets both budgets")
            else:
                if len(set(weights)) != 2:
                    return finish("pending", "angular check needs two weights")
                check = row["check"] = compare(base, row)
                ref = check["reference"]
                prev = result["boundary_check"]
                guard = 10*tol
                for test in (prev, check):
                    if any(max(test[k].values()) > guard for k in ("solver_diff", "order_diff")):
                        return finish("pending", "angular disagreement")
                delta = row["angular_delta_L"] = ref["L"] - prev["reference"]["L"]
                enough = max(row["V"], ref["V"]) + guard <= tau - margin
                affordable = max(abs(row["delta_L"]), abs(delta)) + guard <= max_loss
                if enough and affordable:
                    return finish("numerical", "angular agreement and numerical slack")

            if not enough:
                if c == ball:
                    return finish("pending", "margin unavailable at ball")
                lo = c
            else:
                hi = c
        return finish("pending", "retry budget exhausted before both budgets met")
    except (ArithmeticError, RuntimeError, ValueError) as exc:
        return finish("failed", str(exc))
