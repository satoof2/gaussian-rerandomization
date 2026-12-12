"""Separate original inclusion criteria from a candidate-only sensitivity analysis."""
import csv
import json
from statistics import median

from experiments.spectra.report import flatten, OK, METHODS
from .joint import ROOT, original, records


def save(name, rows):
    with (ROOT/name).open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=list(dict.fromkeys(k for r in rows for k in r)),
                                lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def stages(key, old, baseline, added):
    first = dict(old, **baseline, budget=12, optimality="unresolved", feasible=(
        abs(old["F_minus_p"]) <= 1e-12 and old["V_minus_tau"] < -1e-12))
    for s in [first, *added]:
        left, right = s["loss"]
        yield dict(id=key, budget=s["budget"], splits=s["splits"], reason=s["reason"],
                   pending=len(s["pending"]), z_left=s["z"][0], z_candidate=s["z"][1],
                   loss_left=left, loss_candidate=right, width=right-left,
                   feasible=s["feasible"], optimality=s["optimality"], extra_s=s["seconds"])


def recheck(rec, floors, joints, baseline):
    key = rec["case"]["id"]
    f, j = (rec["results"][k] for k in ("floor", "joint"))
    audit = dict(id=key, original=original(rec), floor_before=f["status"], joint_before=j["status"],
                 floor_s=0., joint_s=0., baseline_s=0., floor_reason="unchanged", joint_reason="unchanged")
    if key in floors:
        result = floors[key]
        audit.update(floor_s=result["seconds"], floor_reason=result["reason"])
        if result["status"] in OK:
            f.update(status=result["status"], point=result["trials"][-1])
    if key in joints:
        last = joints[key][-1]
        audit.update(joint_s=sum(s["seconds"] for s in joints[key]),
                     baseline_s=baseline[key]["seconds"], joint_reason=last["reason"])
        j["point"] = last["point"]
        if last["optimality"] == "numerical" and last["feasible"]:
            j["status"] = "numerical"
    for entry in (f, j):
        pt = entry["point"]
        entry.update(F_minus_p=pt["F"]-rec["case"]["p"], V_minus_tau=pt["V"]-rec["case"]["tau"])
    audit.update(floor_after=f["status"], joint_after=j["status"], active5=original(rec),
                 candidate=abs(j["F_minus_p"]) <= 1e-12 and j["V_minus_tau"] < -1e-12,
                 extra_s=audit["floor_s"]+audit["joint_s"]+audit["baseline_s"])
    return audit


def summarize(rows):
    for analysis in ("primary", "candidate"):
        subset = [r for r in rows if r["analysis"] == analysis]
        for m in METHODS:
            pool = [r for r in subset if r["method"] == m]
            yield dict(analysis=analysis, group="individual", method=m, total=len(pool),
                       n=sum(r["status"] in OK for r in pool))
        yield from paired(subset, analysis, "active5", METHODS[:5])


def paired(rows, analysis, flag, methods):
    for group in ("original", "new", "combined"):
        for m in methods:
            pool = [r for r in rows if r["method"] == m and r[flag]
                    and group in (r["group"], "combined")]
            values = [r["relative"] for r in pool]
            yield dict(analysis=analysis, group=group, method=m, total=32, n=len(pool),
                       positive=sum(r["resolved_positive"] for r in pool),
                       minimum=min(values, default=None), maximum=max(values, default=None),
                       median=median(values) if values else None,
                       extra_s=sum(r["extra_s"] for r in pool))


def generate():
    floors = json.loads((ROOT/"floor.json").read_text())
    joints = dict(map(json.loads, (ROOT/"joint.jsonl").read_text().splitlines()))
    baseline = json.loads((ROOT/"baseline.json").read_text())
    data = records()
    if (set(joints) != set(baseline) or set(joints) != {k for k,r in data.items() if not original(r)}
            or set(floors) != {k for k,r in data.items() if r["results"]["floor"]["status"] == "pending"}):
        raise ValueError("incomplete follow-up")
    original4 = {k for k, rec in data.items()
                 if all(rec["results"][m]["status"] in OK for m in METHODS[:4])}
    audit, history, rows = [], [], []
    for k, rec in data.items():
        j = rec["results"]["joint"]
        if k in joints:
            history.extend(stages(k, j, baseline[k], joints[k]))
        a = recheck(rec, floors, joints, baseline)
        audit.append(a)
        for analysis in ("primary", "candidate"):
            if analysis == "candidate" and a["candidate"]:
                j["status"] = "numerical"
            for r in flatten(rec):
                extra = {"floor": a["floor_s"], "joint": a["joint_s"]+a["baseline_s"]}
                r.update(analysis=analysis, group="original" if a["original"] else "new",
                         extra_s=extra.get(r["method"], 0.))
                r["original_s"] = r.pop("seconds")
                rows.append(r)
    four = [dict(r, group="original" if r["id"] in original4 else "new")
            for r in rows if r["analysis"] == "primary"]
    return {"active4.csv": list(paired(four, "primary", "active4", METHODS[:4])),
            "audit.csv": audit, "stages.csv": history, "rows.csv": rows,
            "summary.csv": list(summarize(rows))}


if __name__ == "__main__":
    for name, rows in generate().items():
        save(name, rows)
