"""variance check paired pass counts and conservative simultaneous intervals."""
import csv
import hashlib
import json
from functools import lru_cache
from statistics import mean

from scipy.stats import binom, binomtest

from experiments.calibration_sensitivity.run import ROOT, SEEDS as OLD
from .run import FAMILIES, HERE, MARGINS, SEEDS, TAU

METRICS = ("V_point", "V_upper", "F_point", "F_interval", "joint", "joint95")


def read(folder, seeds):
    data = list(map(json.loads, (folder / "results.jsonl").read_text().splitlines()))
    digest = hashlib.sha256((folder / "plan.md").read_bytes()).hexdigest()
    if [r["seed"] for r in data] != list(seeds) or any(r["plan_sha256"] != digest for r in data):
        raise ValueError("Unexpected seeds or plan")
    return data


def flags(x):
    ok = x["status"] == "ok"
    if not ok and x["status"] not in ("no_eligible_candidate", "insufficient"):
        raise ValueError(x["status"])
    lo, hi = x.get("F_interval", (0, 1))
    f = .009 <= x.get("F", 0) <= .011
    fi = .009 <= lo and hi <= .011
    v = ok and x["V"] <= TAU
    u = ok and x["V_upper"] <= TAU
    if ok and (x["joint"], x["joint95"]) != (f and v, fi and u):
        raise ValueError("Saved joint flag mismatch")
    return dict(V_point=v, V_upper=u, F_point=f, F_interval=fi,
                joint=f and v, joint95=fi and u)


@lru_cache(None)
def bounds(k, n, comparisons):
    return binomtest(k, n).proportion_ci(1 - .05/(2*comparisons))


def difference(left, right, n, comparisons=1):
    a, b = bounds(left, n, comparisons), bounds(right, n, comparisons)
    return (left-right)/n, a.low-b.high, a.high-b.low


def decision(lo, hi):
    if lo > .10:
        return "floor"
    if hi < -.10:
        return "control"
    if lo >= -.10 and hi <= .10:
        return "equivalent"
    return "pending"


def sensitivity():
    n = len(SEEDS)
    k = next(i for i in range(n+1) if difference(i, 0, n, 2)[1] > .10)
    return k, binom.sf(k-1, n, .40)


def average(rows, key):
    values = [x[key] for x in rows if key in x]
    return mean(values) if values else None


def totals(group, data, margin, family):
    stream = group.split("_")[1]
    rows = [r["rules"][f"{family}_{margin}"][stream] for r in data]
    checks = list(map(flags, rows))
    counts = {k: sum(c[k] for c in checks) for k in METRICS}
    ok = sum(x["status"] == "ok" for x in rows)
    info = dict(group=group, margin=margin, family=family, n=len(rows),
                no_candidate=sum(x["status"] == "no_eligible_candidate" for x in rows),
                insufficient=sum(x["status"] == "insufficient" for x in rows),
                F=average(rows, "F"), L=average(rows, "L"), V=average(rows, "V"),
                **counts, V_excess=ok-counts["V_point"], upper_excess=ok-counts["V_upper"],
                lost_F_interval=counts["V_upper"]-counts["joint95"])
    return info, rows, checks


def paired(group, margin, control, metric, a, b):
    _, x, fx = a
    _, y, fy = b
    cells = [(i[metric], j[metric]) for i, j in zip(fx, fy, strict=True)]
    both = cells.count((True, True))
    left = cells.count((True, False))
    right = cells.count((False, True))
    neither = cells.count((False, False))
    adjusted = group != "old_A" and margin == 5 and metric == "V_upper"
    delta, lo, hi = difference(left, right, len(cells), 2 if adjusted else 1)
    missing = sum(i["status"] != "ok" or j["status"] != "ok" for i, j in zip(x, y))
    row = dict(group=group, margin=margin, control=control, metric=metric, n=len(cells),
               both=both, floor_only=left, control_only=right, neither=neither,
               missing=missing, delta_pp=100*delta, lo_pp=100*lo, hi_pp=100*hi,
               sign="floor" if lo > 0 else "control" if hi < 0 else "unclear",
               decision="pending" if missing else decision(lo, hi))
    for key, cell in (("floor", (True, False)), ("control", (False, True))):
        winners = [(i, j) if key == "floor" else (j, i)
                   for i, j, c in zip(x, y, cells) if c == cell and "F" in i and "F" in j]
        row[key+"_lower_F"] = sum(i["F"] < j["F"] for i, j in winners)
        row[key+"_below_band"] = sum(i["F"] < .009 for i, j in winners)
    return row


def boundary(margin, family, a, c):
    rows = [(x, y) for x, y in zip(a[1], c[1]) if x["status"] == y["status"] == "ok"]
    near = [(x, y) for x, y in rows if min(abs(x[k]-TAU) for k in ("V", "V_upper")) <= .005]
    result = dict(margin=margin, family=family, valid=len(rows), near=len(near))
    for name, subset in (("all", rows), ("near", near)):
        for k in ("V", "V_upper"):
            result[f"{name}_{k}_flips"] = sum((x[k] <= TAU) != (y[k] <= TAU) for x, y in subset)
            result[f"{name}_{k}_mae"] = mean(abs(x[k]-y[k]) for x, y in subset) if subset else None
    return result


def tables(old, new):
    summary, pairs, checks = [], [], []
    for margin in MARGINS:
        cache = {}
        for group, data in (("old_A", old), ("new_A", new), ("new_C", new)):
            cells = {f: totals(group, data, margin, f) for f in FAMILIES}
            cache[group] = cells
            summary.extend(c[0] for c in cells.values())
            for control in FAMILIES[1:]:
                for metric in METRICS:
                    pairs.append(paired(group, margin, control, metric, cells["floor"], cells[control]))
        for f in FAMILIES:
            checks.append(boundary(margin, f, cache["new_A"][f], cache["new_C"][f]))
    for p in pairs:
        p["final"] = None
        if p["group"] == "new_A" and p["metric"] == "V_upper" and p["margin"] == 5:
            c = next(q for q in pairs if q["group"] == "new_C" and
                     all(p[k] == q[k] for k in ("metric", "margin", "control")))
            p["final"] = p["decision"] if p["decision"] == c["decision"] else "pending"
    return summary, pairs, checks


if __name__ == "__main__":
    output = tables(read(ROOT, OLD), read(HERE, SEEDS))
    for name, rows in zip(("summary", "paired", "boundary"), output):
        with (HERE / (name+".csv")).open("w", newline="") as out:
            writer = csv.DictWriter(out, fieldnames=rows[0], lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)
    print("One-sided discordance count required and power at 40%", sensitivity())
