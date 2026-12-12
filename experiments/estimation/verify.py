"""Fast audit of the saved estimation tables, without drawing new allocations."""
import csv
import json

import numpy as np

from .run import HERE, saved


def read(name):
    with (HERE / name).open() as src:
        return list(csv.DictReader(src))


def check():
    rows = read("results.csv")
    settings = json.loads((HERE / "settings.json").read_text())
    assert len(settings) == 10
    assert len(rows) == 10*7*12*3
    assert len({(r["treated"], r["seed"], r["rule"], r["model"], r["estimator"])
                for r in rows}) == len(rows)
    ref = {str(r["evaluation_seed"]): r for r in saved()}
    directions = {str(r["treated"]): set() for r in settings}
    for item in settings:
        assert item["calibration_seed"] != item["evaluation_seed"]
        directions[str(item["treated"])].add(item["seed"])
        assert len(item["rules"]) == 7
    assert all(len(s) == 5 for s in directions.values())
    errors = []
    passed = {}
    for r in rows:
        f, v, loss, raw, mu2, bias2, var, mse = (
            float(r[k]) for k in ("F", "V", "L", "R", "mu2", "bias2", "variance", "mse"))
        assert abs(f - int(r["accepted"])/200000) < 1e-14
        assert v <= raw + 1e-12 and mu2 <= loss + 1e-12
        assert abs(mse - bias2 - var) < 1e-12
        assert abs(float(r["truth"]) - 1) < 1e-12
        if r["model"] != "sphere":
            assert abs(float(r["bias"])**2 - bias2) < 1e-12
        if r["identity_error"]:
            errors.append(float(r["identity_error"]))
        if r["rule"] == "random":
            assert r["joint"] == "" and f == 1
        else:
            assert (r["joint"] == "True") == (.009 <= f <= .011 and v <= .18)
        if r["treated"] == "185" and r["rule"] in ref[r["seed"]]["rules"]:
            item = ref[r["seed"]]["rules"][r["rule"]]["evaluation"]
            assert int(r["accepted"]) == item["count"]
            assert r["joint"] == str(item["joint"])
        if r["model"] == "sphere" and r["estimator"] == "diff":
            h2 = 1/int(r["treated"]) + 1/int(r["control"])
            assert abs(mse - h2*loss/6) < 1e-12
            assert abs(bias2 - h2*mu2/6) < 1e-12
            key = r["treated"], r["rule"]
            passed[key] = passed.get(key, 0) + int(r["joint"] != "False")
    assert len(errors) == 10*7*11*2 and max(errors) < 1e-11
    means = read("means.csv")
    assert len(means) == 2*7*12*3*2
    lookup = {}
    for r in means:
        n = 5 if r["subset"] == "all" else passed[r["treated"], r["rule"]]
        assert int(r["repetitions"]) == n and bool(r["mse"]) == bool(n)
        if r["subset"] == "all":
            lookup[r["treated"], r["model"], r["estimator"], r["rule"]] = float(r["mse"])
    paired = read("paired.csv")
    assert len(paired) == 2*10*3*2*16
    for r in paired:
        n = int(r["repetitions"])
        assert bool(r["lower"]) == bool(r["upper"]) == (n >= 2)
        if r["subset"] == "all":
            key = r["treated"], r["model"], r["estimator"]
            difference = lookup[key+(r["rule"],)] - lookup[key+(r["reference"],)]
            assert abs(difference-float(r["mse_difference"])) < 1e-12
    print(len(rows), "rows verified; maximum risk identity error", max(errors))


if __name__ == "__main__":
    check()
