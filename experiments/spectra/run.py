"""Run fixed spectrum design. Keep the complete floor attempts and joint pending intervals."""
from dataclasses import asdict
import json
from pathlib import Path
from time import perf_counter

from experiments.comparison.run import GRID, weights
from experiments.floor_solver.solve import quantile
from experiments.interior.solve import interior
from experiments.joint_solver.search import solve

ROOT = Path(__file__).parent
SHAPES = {
    "two": ((1,9), (3,3)), "mild": ((1,2,3), (2,2,2)),
    "spread": ((1,4,16), (2,2,2)), "upper": ((1,13,16), (2,2,2)),
    "skew": ((1,4,16), (1,2,3)), "large": ((1,4,16), (4,4,4)),
    "near": ((1,1.0000000001,3), (1,2,1)), "four": ((1,2,4,16), (1,2,2,1)),
}
METHODS = ("floor","Mahalanobis","ridge","sum","joint","Euclidean")
TOL = 1e-12


def design():
    for name, (raw, n) in SHAPES.items():
        d = sum(n)
        scale = d/sum(x*y for x,y in zip(raw,n))
        lam = [x*scale for x in raw]
        for p in (.01,.05):
            m, e = [max(quantile(w,n,p,TOL)["v"]) for w in ([1]*len(n),lam)]
            caps = dict(infeasible=.9*m, ball=m, low=m+.25*(e-m),
                        high=m+.75*(e-m), inactive=e+.1*(1-e))
            for layer, tau in caps.items():
                yield dict(id=f"{name}-{p}-{layer}", name=name, layer=layer,
                           d=d,k=len(n),condition=raw[-1]/raw[0],lam=lam,n=n,p=p,tau=tau,m=m,e=e)


def evaluate(case, method, u):
    lam = case["lam"]
    w = weights(method,u,lam)
    q = quantile(w,case["n"],case["p"],TOL)
    return dict(q, u=u, weights=w, V=max(q["v"]),
                L=sum(x*y*z for x,y,z in zip(lam,case["n"],q["v"],strict=True)))


def tuned(case, method):
    grid = [evaluate(case,method,u) for u in GRID]
    target = case["tau"] - (1e-9 if case["layer"] in ("low","high") else 0)
    def safe(r):
        return r["V"] <= target
    pool = list(filter(safe,grid))
    for left,right in zip(grid,grid[1:]):
        if safe(left) == safe(right):
            continue
        for _ in range(32):
            mid = evaluate(case,method,(left["u"]+right["u"])/2)
            if safe(mid):
                pool.append(mid)
            if safe(mid) == safe(left):
                left = mid
            else:
                right = mid
    return min(pool,key=lambda r:r["L"]) if pool else min(grid,key=lambda r:r["V"])


def control(case, c):
    a,h = case["lam"]
    ref = evaluate(case,"floor",c)
    def values(r):
        scale = r["weights"][-1]
        return [*(x/scale for x in r["weights"]),r["t"]/scale,r["F"],*r["v"],r["V"],r["L"]]
    return {method:max(abs(x-y) for x,y in zip(values(ref),values(evaluate(case,method,u))))
            for method,u in [("ridge",(c-a)/(c-a+a*(h-c))),("sum",h*(c-a)/(h-c+h*(c-a)))]}


def floor_candidate(result):
    if result["status"] in ("certified","numerical"):
        return result["trials"][-1]
    return result["boundary"]


def run_one(case, method):
    lam,n,p,tau = (case[k] for k in ("lam","n","p","tau"))
    info = {}
    override = None
    if method == "floor":
        result = interior(lam,n,p,tau)
        info["interior"] = result
        r = floor_candidate(result)
        if result["status"] in ("pending","failed","infeasible"):
            override = result["status"]
        elif result["status"] == "certified":
            override = "certified"
    elif method == "joint":
        cap = tau-1e-9 if case["layer"] in ("low","high") else tau
        budget = 128 if len(n)==2 or list(n)==[2,2,2] else 12
        j = solve(lam,n,p,cap,max_splits=budget)
        info.update(reason=j.reason, pending=[asdict(i) for i in j.pending],splits=j.splits,
                    search_status=j.status, search_tau=cap)
        if j.status == "unresolved":
            override = "failed" if any(i.state=="error" for i in j.pending) else "unresolved"
        if j.point is None:
            return dict(info,status=override or j.status)
        pt = j.point
        r = dict(x=pt.x,y=pt.y,z=pt.z,F=pt.f,v=list(pt.v),V=pt.worst,L=pt.loss)
    elif method in ("ridge","sum"):
        r = tuned(case,method)
    else:
        r = evaluate(case,"sum",int(method=="Mahalanobis"))
    if "L" not in r:
        return dict(info,status="failed")
    df,dv = r["F"]-p,r["V"]-tau
    status = "numerical" if dv < -TOL else "violates" if dv > TOL else "pending"
    if case["layer"]=="infeasible":
        status = "infeasible"
    if abs(df) > TOL:
        override = "precision"
    return dict(info,point=r,F_minus_p=df,V_minus_tau=dv,status=override or status)


def run(case):
    results = {}
    for method in METHODS:
        start = perf_counter()
        try:
            r = run_one(case,method)
        except (ArithmeticError,ValueError,RuntimeError) as exc:
            r = dict(status="failed",reason=str(exc))
        r["seconds"] = perf_counter()-start
        results[method] = r
    if case["k"]==2 and case["layer"]!="infeasible":
        results["floor"]["control"] = control(case,results["floor"]["interior"]["boundary"]["c"])
    return dict(case=case,results=results)


if __name__ == "__main__":
    cases = list(design())
    (ROOT/"inputs.json").write_text(json.dumps(cases,indent=2)+"\n")
    with (ROOT/"raw.jsonl").open("w") as out:
        for case in cases:
            print(json.dumps(run(case),allow_nan=False),file=out,flush=True)
