"""Freeze all placebo rules from control-group covariates before reading outcomes."""
from concurrent.futures import ProcessPoolExecutor
from hashlib import sha256
import json
from pathlib import Path

import numpy as np

from experiments.calibration_sensitivity.run import Sample, calibrate, P, TAU, MARGINS
from experiments.finite.check import SHA, COLUMNS, N
from experiments.finite_floor.run import whitening
from experiments.floor_solver.solve import solve

HERE = Path(__file__).parent
SOURCE = Path("data/raw/jtrain2.csv")
PLAN = HERE / "plan.md"
RULES = HERE / "rules.json"
SEEDS = range(104001, 104031)
FAMILIES = ("floor", "joint", "sum")
METHODS = tuple(f"{f}_{m}" for m in MARGINS for f in FAMILIES)


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def controls(path, columns):
    data = np.genfromtxt(path, delimiter=",", names=True, usecols=("train", *columns))
    if len(data) != 445 or not np.isin(data["train"], [0, 1]).all():
        raise ValueError("invalid original assignments")
    rows = data[data["train"] == 0]
    a = np.column_stack([rows[c] for c in columns])
    if len(a) != 260 or not np.isfinite(a).all():
        raise ValueError("invalid control population or missing data")
    return a


def covariates(path):
    a = controls(path, COLUMNS)
    if not np.isin(a[:, 2:4], [0, 1]).all() or np.any(a.std(0) == 0):
        raise ValueError("invalid covariates")
    return (a - a.mean(0)) / a.std(0, ddof=1)


def draw(w, seed, size=N, outcomes=None):
    """Signed contrasts keep the two arms symmetric, including on score ties."""
    n, d = w.shape
    if n % 2:
        raise ValueError("need equal group sizes")
    m = n // 2
    rng = np.random.default_rng(seed)
    diffs = np.empty((size, d))
    raw = None if outcomes is None else np.empty((size, outcomes.shape[1]))
    for start in range(0, size, 1000):
        k = min(1000, size-start)
        indices = np.argpartition(rng.random((k, n)), m-1, axis=1)[:, :m]
        signs = np.full((k, n), -1.)
        signs[np.arange(k)[:, None], indices] = 1.
        diffs[start:start+k] = (signs @ w) / np.sqrt(n)
        if raw is not None:
            raw[start:start+k] = (signs @ outcomes) / m
    return diffs, raw


def fit(w, transform, solution, seed, size=N):
    d, _ = draw(w, [seed, 1], size)
    fits, _ = calibrate(Sample(d, transform), solution)
    selected = {}
    for method in METHODS:
        entry = fits[method]
        rule = entry["calibration"]
        if rule is not None:
            rule = {key: rule[key] for key in ("family", "coefficient", "t", "count", "V", "L")}
        selected[method] = dict(eligible=entry["eligible"], rule=rule)
    return dict(seed=seed, calibration_seed=[seed, 1], evaluation_seed=[seed, 2],
                selected=selected)


def model(w):
    lam, transform = whitening(w)
    if len(lam) != w.shape[1]:
        raise ValueError("rank-deficient population")
    solution = solve(lam, [1]*len(lam), P, TAU)
    if solution["status"] not in ("pending", "feasible") or "c" not in solution:
        raise ArithmeticError(solution["reason"])
    solution.pop("elapsed_s")
    return transform, solution


def freeze():
    if digest(SOURCE) != SHA:
        raise ValueError("unexpected input hash")
    w = covariates(SOURCE)
    transform, solution = model(w)
    record = dict(input_sha256=SHA, plan_sha256=digest(PLAN), columns=COLUMNS,
                  size=len(w), treated=len(w)//2, draws=N, p=P, tau=TAU, margins=MARGINS,
                  transform=transform.tolist(), gaussian=solution)
    with ProcessPoolExecutor(max_workers=3) as pool:
        jobs = [pool.submit(fit, w, transform, solution, s) for s in SEEDS]
        record["repetitions"] = [job.result() for job in jobs]
    tmp = RULES.with_suffix(".tmp")
    tmp.write_text(json.dumps(record, indent=2, allow_nan=False)+"\n")
    tmp.replace(RULES)
    print("Frozen", len(SEEDS), "repetitions", digest(RULES))


if __name__ == "__main__":
    freeze()
