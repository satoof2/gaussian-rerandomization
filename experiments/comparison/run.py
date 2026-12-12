"""Fixed benchmark calibration and equivalence control."""
import csv
import json
from decimal import Decimal as D, getcontext
from pathlib import Path
from statistics import median
from time import perf_counter

from experiments.floor_solver.solve import quantile, solve
from experiments.interior.solve import interior
from experiments.joint_solver.search import solve as joint
from experiments.transport.contour import trace

ROOT = Path(__file__).parent
LAM, N, P, TAU = (.1, .5, 2.4), (2, 2, 2), .01, .18
GRID = [i/64 for i in range(65)]
TOL = 1e-12


def save(name, rows):
    with (ROOT/name).open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(dict.fromkeys(k for r in rows for k in r)),
                                lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def weights(name, u, lam):
    if name == "ridge":
        return [x/(u*x + 1-u) for x in lam]
    if name == "sum":
        return [x*(1-u)+u for x in lam]
    if name == "floor":
        return [max(x, u) for x in lam]
    raise ValueError(name)


def row(name, u, f, v, lam=LAM, counts=N, **extra):
    loss = sum(n*x*y for n, x, y in zip(counts, lam, v, strict=True))
    d = max(v)-TAU
    status = ("precision" if abs(f-P) > TOL else "pending" if abs(d) <= TOL
              else "violates" if d > 0 else "feasible")
    return dict(method=name, parameter=u, F=f, F_minus_p=f-P,
                **{f"v{i+1}": x for i, x in enumerate(v)}, V=max(v),
                V_minus_tau=d, L=loss, status=status, **extra)


def ell(name, u, lam=LAM, counts=N):
    w = weights(name, u, lam)
    q = quantile(w, counts, P, TOL)
    return row(name, u, q["F"], q["v"], lam, counts, t=q["t"],
               normalized_t=q["t"]/w[-1], normalized_w=[x/w[-1] for x in w])


def tune(name, lam=LAM, counts=N):
    def at(u):
        return ell(name, u, lam, counts)
    grid = [at(u) for u in GRID]
    def safe(r):
        return r["status"] == "feasible" and r["V_minus_tau"] <= -1e-9
    candidates = list(filter(safe, grid))
    for a, b in zip(grid, grid[1:]):
        if safe(a) == safe(b):
            continue
        for _ in range(32):
            m = at((a["parameter"]+b["parameter"])/2)
            if safe(m):
                candidates.append(m)
            if safe(m) == safe(a):
                a = m
            else:
                b = m
    if not candidates:
        raise ArithmeticError("no grid candidate with slack")
    return min(candidates, key=lambda r: r["L"])


def control():
    a, h = lam = (.1, 2.4)
    counts = (2, 2)
    root = solve(lam, counts, P, TAU, TOL)
    rows = []
    for c in [a, .5, 1., h, root["c"]]:
        for name, u in [("floor", c),
                        ("ridge", (c-a)/(c-a+a*(h-c))),
                        ("sum", h*(c-a)/(h-c+h*(c-a)))]:
            r = ell(name, u, lam, counts)
            if name == "floor":
                ref = r
            delta = {k: abs(r[k]-ref[k]) for k in ("normalized_t","F","v1","v2","V","L")}
            delta["weights"] = max(abs(x-y) for x,y in zip(r["normalized_w"], ref["normalized_w"]))
            if max(delta.values()) > 2e-11:
                raise ArithmeticError((c, name, delta))
            rows.append(dict(c=c, **r, **{"diff_"+k:v for k,v in delta.items()}))
    return rows


def point(pt):
    return row("joint", pt.z, pt.f, pt.v, x=pt.x, y=pt.y)


def curves():
    rows = []
    for u in GRID:
        z = LAM[0]*(1-u)+LAM[-1]*u
        for name in ("ridge", "sum", "floor"):
            rows.append(ell(name, z if name == "floor" else u))
        rows.append(point(trace([z], LAM, N, P, method="direct").points[0]))
    return rows


def endpoint(u):
    r = ell("sum", u)
    r["method"] = "Mahalanobis" if u else "Euclidean"
    return r


def two():
    result = joint(LAM, N, P, TAU, z_tol=1e-13, max_splits=128)
    if result.status != "joint":
        raise ArithmeticError(result.reason)
    return point(result.point)


def floor():
    r = solve(LAM, N, P, TAU, TOL)
    if r["status"] != "pending":
        raise ArithmeticError(r["reason"])
    return row("floor", r["c"], r["F"], r["v"], t=r["t"], B_approx=r["B"])


def measure(name, fn):
    times, errors, rows = [], [], []
    for i in range(6):
        start = perf_counter()
        try:
            r = fn()
            if r["status"] in ("precision", "failed"):
                raise ArithmeticError(r["status"])
        except (ArithmeticError, ValueError, RuntimeError) as exc:
            if i:
                errors.append(str(exc))
            continue
        if i:
            times.append(perf_counter()-start)
            rows.append(r)
    if not rows:
        raise ArithmeticError((name, errors))
    return rows[-1], dict(method=name, median_s=median(times), failures=len(errors),
                          failure_rate=len(errors)/5, errors=errors, seconds=times)

def certify(r):
    from fractions import Fraction as Q
    from experiments.proof_audit.check import BASE, P as p, TAU as cap, moments, section
    if r["method"] == "joint":
        z = Q(".57705602123")
        lo, hi = Q("1.187624239041"), Q("1.187624239042")
        if not (section(z, lo, 24)[0] < p < section(z, hi, 25)[0]
                and section(z, hi, 24)[1] < 2*p*cap):
            raise ArithmeticError("joint bracket")
        loss = [section(z, lo, 25)[2]/p, section(z, hi, 24)[2]/p]
    else:
        u = Q(str(r["parameter"]))
        name = r["method"] if r["method"] in ("ridge", "floor") else "sum"
        w = weights(name, u, BASE)
        t = Q(str(r["t"]))
        ends = [moments(w, t+sign*Q("1e-12")) for sign in (-1, 1)]
        if not ends[0][0][1] < p < ends[1][0][0]:
            raise ArithmeticError("quantile bracket")
        v = [[m[i]/p for m in end[1:]] for i, end in enumerate(ends)]
        if r["status"] == "violates":
            if max(v[0]) <= cap:
                raise ArithmeticError("violation")
        elif max(v[1]) > cap:
            raise ArithmeticError("feasibility")
        loss = [sum(2*x*y for x,y in zip(BASE, vs)) for vs in v]
    scale = 10**18
    r.update(L_lo=D(loss[0]*scale//1)/scale, L_hi=D(-(-loss[1]*scale//1))/scale)
    if not r["L_lo"] <= D(str(r["L"])) <= r["L_hi"]:
        raise ArithmeticError("loss discrepancy")


def main():
    getcontext().prec = 64
    save("control.csv", control())
    curve = curves()
    save("curves.csv", curve)
    methods = {"Mahalanobis": lambda: endpoint(1), "Euclidean": lambda: endpoint(0),
               "ridge": lambda: tune("ridge"), "sum": lambda: tune("sum"),
               "joint": two, "floor": floor, "interior": lambda: interior(LAM, N, P, TAU)}
    sampled, timing = {}, []
    for name, fn in methods.items():
        sampled[name], times = measure(name, fn)
        timing.append(times)
    save("timing.csv", timing)
    extra = sampled.pop("interior")
    if extra["status"] != "certified":
        raise ArithmeticError(extra["reason"])
    (ROOT/"interior.json").write_text(json.dumps(extra, indent=2)+"\n")
    (ROOT/"boundary.json").write_text(json.dumps(extra["boundary"], indent=2)+"\n")
    boundary = [sampled.pop(k) for k in ("joint","floor")]
    if not (.42399037622625 < boundary[0]["L"] < .42399037623246):
        raise ArithmeticError("certified joint")
    with (ROOT.parent/"floor_check/results.csv").open() as f:
        ref = next(r for r in csv.DictReader(f) if
                   (r["case"],r["digits"],r["kind"]) == ("base","50","interior"))
    err = 100*D(ref["tol"])
    lower, upper = D(ref["B"])-err, D(ref["L"])+err
    if abs(D(str(boundary[1]["L"]))-upper) > D("1e-12"):
        raise ArithmeticError("floor certificate")
    opt = dict(method="floor", parameter=ref["c"], t=ref["t"],
               **{k:ref[k] for k in ("F","F_minus_p","v1","v2","v3","V","V_minus_tau","L")},
               status="feasible", L_lo=D(ref["L"])-err, L_hi=upper)
    z = .57705602123
    right = point(trace([z], LAM, N, P, method="direct").points[0])
    feasible, violations = [opt], []
    for r in [*sampled.values(), right]:
        certify(r)
        if r["status"] == "feasible":
            feasible.append(r)
        elif r["status"] == "violates":
            violations.append(r)
        else:
            raise ArithmeticError(r)
    for r in feasible + violations + boundary:
        r["delta_vs_inner"] = D(str(r["L"]))-D(ref["L"])
        r["relative_vs_inner"] = r["delta_vs_inner"]/D(ref["L"])
    for r in feasible:
        r["gap_lo"] = max(D(0), r["L_lo"]-upper)
        r["gap_hi"] = r["L_hi"]-lower
        if r["gap_hi"] < 0 or (r is not opt and r["gap_lo"] <= 0):
            raise ArithmeticError("unexpected loss sign")
        scale = 10**16
        r["relative_gap_lo"] = (r["gap_lo"]*scale // upper)/scale
        r["relative_gap_hi"] = (r["gap_hi"]*scale // lower + 1)/scale
    save("feasible.csv", feasible)
    save("violations.csv", violations)
    save("pending.csv", boundary)
    save("counts.csv", [dict(method=name, **{k:sum(r["method"] == name and r["status"] == k
        for r in curve) for k in ("feasible","violates","pending","precision")})
        for name in ("ridge","sum","joint","floor")])


if __name__ == "__main__":
    main()
