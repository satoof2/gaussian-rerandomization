"""Exact bisection certificates for two and three exponential blocks."""
import csv
import json
from fractions import Fraction as Q
from math import ceil, floor
from pathlib import Path

from experiments.proof_audit.check import BASE, P, TAU, moments, simplex, require

ROOT = Path(__file__).parent
CONTROL = BASE[::2]
TARGET = Q("1e-10")


def weights(method, u, lam):
    if method == "ridge":
        return tuple(x/(u*x+1-u) for x in lam)
    if method == "sum":
        return tuple((1-u)*x+u for x in lam)
    raise ValueError(method)


def point(method, u, lam):
    w = weights(method, u, lam)
    lo, hi = Q(0), Q(4)

    def mass(t):
        return simplex(tuple(t/(2*x) for x in w))

    require(mass(hi)[0] > P, (method, u, "threshold"))
    reason = ""
    for _ in range(56):
        mid = (lo+hi)/2
        a, b = mass(mid)
        if b < P:
            lo = mid
        elif a > P:
            hi = mid
        else:
            reason = "CDF interval contains p"
            break
    sides = []
    for i, t in enumerate((lo, hi)):
        v = [m[i]/P for m in moments(w, t)[1:]]
        sides.append((max(v), 2*sum(x*y for x, y in zip(lam, v, strict=True))))
    V, L = zip(*sides)
    return dict(u=u, t=(lo, hi), V=V, L=L, reason=reason)


def bracket(method, lam, steps=40):
    left, right = (point(method, Q(i), lam) for i in range(2))
    require(left["V"][0] > TAU > right["V"][1], (method, lam))
    reason = "iteration budget"
    for _ in range(steps):
        mid = point(method, (left["u"]+right["u"])/2, lam)
        if mid["reason"]:
            reason = mid["reason"]
            break
        if mid["V"][0] > TAU:
            left = mid
        elif mid["V"][1] <= TAU:
            right = mid
        else:
            reason = "V interval contains cap"
            break
    return left, right, reason


def data(path):
    with (ROOT.parent/path).open() as f:
        return list(csv.DictReader(f))


def reference():
    row = next(r for r in data("floor_check/results.csv") if
               (r["case"], r["digits"], r["kind"]) == ("base", "50", "interior"))
    err = 100*Q(row["tol"])
    return Q(row["B"])-err, Q(row["L"])+err


def outward(bounds):
    scale = 10**18
    def decimal(n):
        return f"{'-' if n < 0 else ''}{abs(n)//scale}.{abs(n)%scale:018d}"
    return [decimal(f(x*scale)) for f, x in zip((floor, ceil), bounds, strict=True)]


def record(pt):
    return dict(u=str(pt["u"]), **{k: outward(pt[k]) for k in ("t", "V", "L")})


def certify(method, lam, steps=40):
    left, right, reason = bracket(method, lam, steps)
    low, high = left["L"][0], right["L"][1]
    bounds = dict(u=(left["u"], right["u"]), L=(low, high))
    result = dict(violating=record(left), feasible=record(right))
    if lam == BASE:
        a, b = reference()
        bounds["relative"] = (low/b-1, high/a-1)
        row = next(r for r in data("comparison/feasible.csv") if r["method"] == method)
        fixed = point(method, Q(row["parameter"]), lam)
        require(fixed["V"][1] <= TAU and not fixed["reason"], method)
        result["fixed"] = record(fixed)
        result["improvement"] = outward((fixed["L"][0]-high, fixed["L"][1]-low))
        result["fixed_relative"] = outward((fixed["L"][0]/b-1, fixed["L"][1]/a-1))
    else:
        require(lam == CONTROL, lam)
        bounds["relative"] = (Q(0), Q(0))  # exact equivalence, equivalence
    result.update({k: outward(v) for k, v in bounds.items()})
    result["status"] = ("certified" if all(0 <= b-a <= TARGET for a, b in bounds.values())
                        else "pending: "+reason)
    return result


if __name__ == "__main__":
    results = {case: {m: certify(m, lam) for m in ("sum", "ridge")}
               for case, lam in (("base", BASE), ("control", CONTROL))}
    (ROOT/"bounds.json").write_text(json.dumps(results, indent=2)+"\n")
