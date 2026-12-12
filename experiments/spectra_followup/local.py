"""Supplement to the frozen rectangle comparison. Do not change its candidates."""
import json
from time import perf_counter

from experiments.transport.contour import trace
from .joint import ROOT, records
from .sign import ORDERS, check


def assess(case, last):
    start = perf_counter()
    left, right = last["z"]
    pending = last["pending"]
    out = dict(id=case["id"], interval=[left, right], status="unresolved")

    def finish(reason):
        return dict(out, reason=reason, seconds=perf_counter()-start)

    if (not pending or last["reason"] != "width" or not last["feasible"]
            or left != min(i["left"] for i in pending) or right != last["point"]["z"]
            or any(i["state"] != "width" or not left <= i["left"] < i["right"] <= right
                   for i in pending)):
        return finish("not a width stop with a feasible candidate")
    final = max(pending, key=lambda i: i["right"])
    if final["right"] != right or right-final["left"] > 1e-11:
        return finish("missing final bracket")
    for n in ORDERS:
        sign = check(case["lam"], case["n"], left, right, n)
        if sign:
            break
    if not sign:
        return finish("sign inconclusive")
    out["sign"] = sign
    cap = case["tau"] - 1e-9
    out.update(bracket=[final["left"], right], cap=cap)
    a, b = trace(out["bracket"], case["lam"], case["n"], case["p"], method="direct").points
    out.update(V_minus_cap=[pt.worst-cap for pt in (a, b)],
               F_minus_p=[pt.f-case["p"] for pt in (a, b)], loss=[a.loss, b.loss])
    saved = last["point"]
    if (max(map(abs, out["F_minus_p"])) > 1e-12 or not a.worst > cap >= b.worst
            or saved["V"] > cap or abs(saved["F"]-case["p"]) > 1e-12
            or abs(saved["L"]-b.loss) > 1e-12 or abs(saved["V"]-b.worst) > 1e-12):
        return finish("endpoint check inconclusive")
    out["status"] = "numerical"
    return finish("strict decrease and numerical bracket")


def run():
    data = records()
    stages = dict(map(json.loads, (ROOT/"joint.jsonl").read_text().splitlines()))
    expected = {k for k, r in data.items() if r["results"]["joint"]["status"] == "unresolved"}
    if set(stages) != expected:
        raise ValueError("incomplete joint measurements")
    return [assess(data[k]["case"], steps[-1]) for k, steps in stages.items()]


if __name__ == "__main__":
    (ROOT/"local.json").write_text(json.dumps(run(), indent=2, allow_nan=False)+"\n")
