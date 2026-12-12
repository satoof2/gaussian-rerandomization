"""Recalibrate rules independently to check the variance cap. Run from the repository root."""
import hashlib
import json
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path

import numpy as np

from experiments.calibration_sensitivity.run import (
    MARGINS, P, TAU, Sample, calibrate, evaluate, population, simulate, solve, whitening,
)

HERE = Path(__file__).parent
SEEDS = range(904001, 904065)
FAMILIES = ("floor", "joint", "sum")


def experiment(seed):
    w = population()
    lam, tr = whitening(w)
    sol = solve(lam, [1]*len(lam), P, TAU)
    if sol["status"] not in ("pending", "feasible"):
        raise ArithmeticError(sol["reason"])
    streams = {k: [seed, i] for i, k in enumerate(("cal", "A", "C", "bootA", "bootC"), 1)}

    def sample(key):
        d = simulate(w, np.random.default_rng(streams[key]))
        if len(d) != 200000:
            raise ValueError("Expected 200000 assignments")
        return Sample(d, tr)

    choices, _ = calibrate(sample("cal"), sol)
    rules = {key: choices[key] for m in MARGINS for f in FAMILIES for key in [f"{f}_{m}"]}
    for key in ("A", "C"):
        data = sample(key)
        for item in rules.values():
            item[key] = evaluate(data, item["calibration"], lam, streams["boot"+key])
    return dict(seed=seed, streams=streams, rules=rules,
                plan_sha256=hashlib.sha256((HERE / "plan.md").read_bytes()).hexdigest())


if __name__ == "__main__":
    tmp = HERE / "results.jsonl.tmp"
    with ProcessPoolExecutor(max_workers=4) as pool, tmp.open("w") as out:
        for record in pool.map(experiment, SEEDS):
            print(json.dumps(record, allow_nan=False, separators=(",", ":")), file=out, flush=True)
            print(record["seed"], flush=True)
    tmp.replace(HERE / "results.jsonl")
