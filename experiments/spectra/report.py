"""Reaggregate saved measurements without rerunning the solvers."""
import csv
import json
from statistics import median
from .run import ROOT, METHODS

OK = {"numerical","certified"}
STATES = ("numerical","certified","violates","pending","unresolved","infeasible","failed","precision")


def save(name, rows):
    with (ROOT/name).open("w",newline="") as f:
        writer = csv.DictWriter(f,fieldnames=list(dict.fromkeys(k for r in rows for k in r)),
                                lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def flatten(record):
    case, results = record["case"],record["results"]
    base = results["floor"]
    check = base.get("interior",{})
    boundary = check.get("boundary",{})
    active = case["layer"] in ("low","high")
    groups = {"all6":METHODS, "active5":METHODS[:5], "active4":METHODS[:4]}
    paired = {g: (active or g=="all6") and all(results[m]["status"] in OK for m in methods)
              for g,methods in groups.items()}
    for method,r in results.items():
        pt = r.get("point",{})
        row = dict(id=case["id"],name=case["name"],layer=case["layer"],d=case["d"],k=case["k"],
                   p=case["p"],tau=case["tau"],method=method,status=r["status"],
                   seconds=r["seconds"],F_minus_p=r.get("F_minus_p"),V_minus_tau=r.get("V_minus_tau"),
                   L=pt.get("L"),ref_status=base["status"],**paired)
        if method == "floor":
            row.update(extra_s=check.get("extra_s"),boundary_status=boundary.get("status"),
                       increase=pt.get("delta_L"),gap_upper=pt.get("gap_upper"))
        if r["status"] in OK and base["status"] in OK:
            ref = boundary["L"]
            if base["status"] == "certified":
                lo = float(check["boundary_bounds"]["B"][0])
                hi = float(base["point"]["bounds"]["L"][1])
            else:
                lo,hi = sorted((ref,base["point"]["L"]))
            gap = pt["L"]-ref
            guard = 1e-9*max(1,pt["L"])
            row.update(reference=ref,ref_low=lo,ref_high=hi,gap=gap,relative=gap/ref,
                       gap_low=pt["L"]-hi-guard,gap_high=pt["L"]-lo+guard)
            if row["gap_high"] < 0:
                raise ArithmeticError((case["id"],method,"negative gap"))
            row["resolved_positive"] = row["gap_low"] > 0
        yield row


def summarize(rows):
    for layer in ("all","infeasible","ball","low","high","inactive"):
        for m in METHODS:
            sel = [r for r in rows if r["method"]==m and layer in ("all",r["layer"])]
            counts = {s:sum(r["status"]==s for r in sel) for s in STATES}
            successes = sum(counts[s] for s in OK)
            yield dict(layer=layer,method=m,n=len(sel),achieved=successes,rate=successes/len(sel),
                       failure_rate=(counts["failed"]+counts["precision"])/len(sel),
                       median_ms=1000*median(r["seconds"] for r in sel),**counts)


def pairs(rows):
    for g,n in [("all6",6),("active5",5),("active4",4)]:
        for method in METHODS[:n]:
            subset = [r for r in rows if r[g] and r["method"]==method]
            gaps = [r["relative"] for r in subset]
            yield dict(group=g,method=method,n=len(subset),positive=sum(r["resolved_positive"] for r in subset),
                       min_relative=min(gaps,default=None),median_relative=median(gaps) if gaps else None,
                       max_relative=max(gaps,default=None),
                       median_ms=1000*median(r["seconds"] for r in subset) if subset else None)


def main():
    with (ROOT/"raw.jsonl").open() as f:
        data = list(map(json.loads,f))
    if [r["case"] for r in data] != json.loads((ROOT/"inputs.json").read_text()):
        raise ValueError("measurement and design differ")
    rows = [row for rec in data for row in flatten(rec)]
    save("rows.csv",rows)
    save("summary.csv",list(summarize(rows)))
    save("paired.csv",list(pairs(rows)))
    save("control.csv",[dict(id=r["case"]["id"],**r["results"]["floor"]["control"])
                        for r in data if "control" in r["results"]["floor"]])


if __name__ == "__main__":
    main()
