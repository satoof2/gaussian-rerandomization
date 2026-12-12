"""Independent reductions from fixed per-replication data. No experiment imports."""
import csv
import hashlib
import json
from pathlib import Path

import numpy as np
from scipy.stats import beta, t

root = Path("experiments")
vp = root / "variance_pass"
mr = root / "matched_risk"
cal = root / "calibration_sensitivity"


def table(folder, name):
    with (folder / (name + ".csv")).open() as f:
        return list(csv.DictReader(f))


def check(row, **fields):
    for k, v in fields.items():
        if isinstance(v, str):
            assert row[k] == v, (row, k, v)
        else:
            assert abs(float(row[k]) - v) < 1e-11, (row, k, v)


def records(folder, start, n):
    rows = list(map(json.loads, (folder / "results.jsonl").read_text().splitlines()))
    assert [r["seed"] for r in rows] == list(range(start, start+n))
    digest = hashlib.sha256((folder / "plan.md").read_bytes()).hexdigest()
    assert all(r["plan_sha256"] == digest for r in rows)
    return rows


if not __debug__:
    raise RuntimeError("Run without -O")
manifest = Path(__file__).with_name("SHA256SUMS")
assert hashlib.sha256(manifest.read_bytes()).hexdigest() == (
    "ec3b6471bb764129584be5706cbffd2336a9a72b026d7aa87c02278a7c457368")
for line in manifest.read_text().splitlines():
    sha, name = line.split("  ")
    assert hashlib.sha256(Path(name).read_bytes()).hexdigest() == sha, name

old = records(cal, 903001, 30)
new = records(vp, 904001, 64)
for r in new:
    assert r["streams"] == {k: [r["seed"], i] for i, k in
                            enumerate(("cal", "A", "C", "bootA", "bootC"), 1)}


def data(group, m, family):
    rows = old if group == "old_A" else new
    items = [r["rules"][family+"_"+m][group[-1]] for r in rows]
    assert all(x["status"] == "ok" and x["n"] == 200000 for x in items)
    d = {k: np.array([x[k] for x in items]) for k in ("F", "L", "V", "V_upper")}
    k = np.array([x["count"] for x in items])
    assert np.array_equal(d["F"], k/200000)
    lo = beta.ppf(.0125, k, 200001-k)
    hi = beta.ppf(.9875, k+1, 200000-k)
    np.testing.assert_allclose(np.c_[lo, hi], [x["F_interval"] for x in items], atol=1e-12, rtol=0)
    flags = dict(V_point=d["V"] <= .18, V_upper=d["V_upper"] <= .18,
                 F_point=(d["F"] >= .009) & (d["F"] <= .011), F_interval=(lo >= .009) & (hi <= .011))
    flags["joint"] = flags["V_point"] & flags["F_point"]
    flags["joint95"] = flags["V_upper"] & flags["F_interval"]
    for key in ("joint", "joint95"):
        assert np.array_equal(flags[key], [x[key] for x in items])
    return d, flags


def cp(k, n, tail):
    return (beta.ppf(tail, k, n-k+1) if k else 0,
            beta.ppf(1-tail, k+1, n-k) if k < n else 1)


def variance():
    for name, count in (("summary", 27), ("paired", 108), ("boundary", 9)):
        assert len(table(vp, name)) == count
    for r in table(vp, "summary"):
        d, f = data(r["group"], r["margin"], r["family"])
        n = len(d["F"])
        check(r, n=n, no_candidate=0, insufficient=0,
              **{k: d[k].mean() for k in ("F", "L", "V")},
              **{k: v.sum() for k, v in f.items()},
              V_excess=n-f["V_point"].sum(), upper_excess=n-f["V_upper"].sum(),
              lost_F_interval=(f["V_upper"] & ~f["F_interval"]).sum())
    main = []
    for r in table(vp, "paired"):
        g, m, c, metric = (r[k] for k in ("group", "margin", "control", "metric"))
        a, fa = data(g, m, "floor")
        b, fb = data(g, m, c)
        x, y = fa[metric], fb[metric]
        n = len(x)
        u, v = (x & ~y).sum(), (~x & y).sum()
        primary = g.startswith("new") and m == "5" and metric == "V_upper"
        tail = .00625 if primary else .0125
        l1, h1 = cp(u, n, tail)
        l2, h2 = cp(v, n, tail)
        lo, hi = 100*(l1-h2), 100*(h1-l2)
        assert lo <= 0 <= hi
        result = "equivalent" if max(-lo, hi) <= 10 else "pending"
        check(r, n=n, both=(x & y).sum(), neither=(~x & ~y).sum(), missing=0,
              floor_only=u, control_only=v, delta_pp=100*(u-v)/n, lo_pp=lo, hi_pp=hi,
              floor_lower_F=(x & ~y & (a["F"] < b["F"])).sum(),
              control_lower_F=(y & ~x & (b["F"] < a["F"])).sum(),
              floor_below_band=(x & ~y & (a["F"] < .009)).sum(),
              control_below_band=(y & ~x & (b["F"] < .009)).sum(),
              sign="unclear", decision=result, final="pending" if primary and g=="new_A" else "")
        if primary:
            assert result == "pending"
            main.append((g,c))
            print(g, c, (x & y).sum(), u, v, (~x & ~y).sum(),
                  "%.5f [%.5f, %.5f]" % (100*(u-v)/n, lo, hi), result)
    assert len(set(main)) == 4
    for r in table(vp, "boundary"):
        a, b = [data(g, r["margin"], r["family"])[0] for g in ("new_A", "new_C")]
        near = np.minimum(abs(a["V"]-.18), abs(a["V_upper"]-.18)) <= .005
        check(r, valid=64, near=near.sum())
        for label, mask in (("near", near), ("all", np.ones(64, bool))):
            for k in ("V", "V_upper"):
                x, y = a[k][mask], b[k][mask]
                prefix = label+"_"+k
                check(r, **{prefix+"_mae": abs(x-y).mean(),
                            prefix+"_flips": ((x <= .18) != (y <= .18)).sum()})
    print("variance check summary, paired, boundary OK")


def risk():
    from collections import defaultdict
    h2 = 1/185 + 1/260
    groups = defaultdict(dict)
    errors = []
    for r in table(mr, "results"):
        seed, f, m = int(r["seed"]), r["family"], r["margin"]
        rec = old[seed-903001]
        assert rec["streams"]["A"] == [seed, 2]
        item = rec["rules"][f+"_"+m]
        a = item["A"]
        check(r, count=a["count"], F=a["F"], L=a["L"], V=a["V"],
              point=int(a["joint"]), interval=int(a["joint95"]))
        lam = np.array(rec["gaussian"]["lam"])
        grids = dict(floor=[*np.linspace(min(lam), max(lam), 41), rec["gaussian"]["c"]],
                     joint=np.linspace(min(lam), max(lam), 42), sum=np.linspace(0, 1, 42))
        assert item["calibration"]["coefficient"] in grids[f]
        model, est = r["model"], r["estimator"]
        g = groups[m, model, est, f]
        assert seed not in g
        g[seed] = r
        if est == "diff" and (model.startswith("pc") or model == "sphere"):
            second = np.array(a["K"]) + np.outer(a["mu"], a["mu"])
            if model == "sphere":
                expected = h2 * np.trace(second)/6
                assert abs(expected - h2*a["L"]/6) < 1e-14
            else:
                b = np.array(rec["transform"])[:, int(model[-1])-1]
                expected = h2 * (b @ second @ b) / (b @ b)
            errors.append(abs(expected-float(r["mse"])))
    assert len(groups) == 324 and len(errors) == 1890 and max(errors) < 1e-12
    print("matched risk PC/sphere max absolute error", max(errors))
    assert len(table(mr, "means")) == 324
    for r in table(mr, "means"):
        rows = groups[r["margin"], r["model"], r["estimator"], r["family"]].values()
        assert len(rows) == 30
        check(r, n=30, **{k: sum(int(x[k]) for x in rows) for k in ("point", "interval")})
        for k in ("mse", "bias", "bias2", "variance", "cross"):
            vals = [float(x[k]) for x in rows if x[k]]
            check(r, **{k: np.mean(vals) if vals else ""})
    pairs = table(mr, "paired")
    assert len(pairs) == 4482
    for r in pairs:
        m, model, est, left, right, sub, k = [r[key] for key in
            ("margin", "model", "estimator", "left", "right", "subset", "metric")]
        x, y = [groups[m, model, est, f] for f in (left, right)]
        dif = [float(x[s][k])-float(y[s][k]) for s in x
               if sub == "all" or x[s][sub] == y[s][sub] == "1"]
        n = len(dif)
        avg = np.mean(dif) if n else ""
        check(r, n=n, delta=avg)
        if n < 2:
            check(r, lo="", hi="", includes_zero="", small="")
            continue
        lo, hi = t.interval(.95, n-1, loc=avg, scale=np.std(dif, ddof=1)/np.sqrt(n)) if np.ptp(dif) else (avg, avg)
        check(r, lo=lo, hi=hi, includes_zero=str(lo <= 0 <= hi),
              small=str(max(-lo, hi) <= .01*h2) if k == "mse" else "")
        if est == "diff" and sub == "all" and right == "floor" and k == "mse":
            if model == "sphere" or (left == "sum" and model in ("pc3", "pc6")):
                print(m, left, model, "%.3f [%.3f, %.3f]" % (avg*1e6, lo*1e6, hi*1e6))
    print("matched risk means", len(groups), "paired", len(pairs), "OK")


if __name__ == "__main__":
    variance()
    risk()
