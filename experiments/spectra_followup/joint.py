"""Repeat the original rectangle search without assuming monotonicity of V."""
import json
from concurrent.futures import ProcessPoolExecutor
from dataclasses import asdict
from pathlib import Path
from time import perf_counter

from experiments.joint_solver.search import solve
from experiments.spectra.report import OK, METHODS

ROOT = Path(__file__).parent
SOURCE = ROOT.parent/"spectra"
BUDGETS = (48, 160, 512)


def records():
    data = list(map(json.loads, (SOURCE/"raw.jsonl").read_text().splitlines()))
    if [r["case"] for r in data] != json.loads((SOURCE/"inputs.json").read_text()):
        raise ValueError("input mismatch")
    return {r["case"]["id"]: r for r in data if r["case"]["layer"] in ("low", "high")}


def original(rec):
    return all(rec["results"][m]["status"] in OK for m in METHODS[:5])


def search(case):
    stages = []
    for budget in BUDGETS:
        start = perf_counter()
        j = solve(case["lam"], case["n"], case["p"], case["tau"]-1e-9,
                  z_tol=1e-11, max_splits=budget)
        elapsed = perf_counter()-start
        pt = j.point
        point = None if pt is None else dict(x=pt.x, y=pt.y, z=pt.z, F=pt.f,
                                             v=list(pt.v), V=pt.worst, L=pt.loss)
        feasible = bool(pt and abs(pt.f-case["p"]) <= 1e-12 and pt.worst-case["tau"] < -1e-12)
        stages.append(dict(budget=budget, seconds=elapsed, splits=j.splits, reason=j.reason,
                           optimality=j.optimality, feasible=feasible, point=point,
                           pending=[asdict(i) for i in j.pending], z=j.z_interval,
                           loss=j.loss_interval))
        if not any(i.state == "budget" for i in j.pending):
            break
    return case["id"], stages


if __name__ == "__main__":
    cases = [r["case"] for r in records().values() if not original(r)]
    with ProcessPoolExecutor(max_workers=6) as pool:
        with (ROOT/"joint.jsonl").open("w") as out:
            for key, stages in pool.map(search, cases):
                print(key, stages[-1]["splits"], stages[-1]["reason"], flush=True)
                print(json.dumps([key, stages], allow_nan=False), file=out, flush=True)
