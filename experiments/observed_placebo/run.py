"""Evaluate frozen equal-arm rules on independent assignments shared across methods."""
from concurrent.futures import ProcessPoolExecutor
import csv
import json

import numpy as np

from experiments.calibration_sensitivity.run import Sample, achieved
from experiments.finite.check import SHA, N, COLUMNS, moments
from .design import (HERE, SOURCE, PLAN, RULES, SEEDS, METHODS, P, TAU, MARGINS,
                     controls, covariates, digest, draw)

OUTCOMES = ("re78", "unem78")
ESTIMATORS = ("diff", "ols")
METRICS = ("bias", "variance", "mse", "rmse")


def load_design():
    record = json.loads(RULES.read_text())
    if (record["input_sha256"] != SHA or digest(SOURCE) != SHA
            or record["plan_sha256"] != digest(PLAN)
            or tuple(record["columns"]) != COLUMNS or record["draws"] != N
            or (record["size"], record["treated"]) != (260, 130)
            or (record["p"], record["tau"], tuple(record["margins"])) != (P, TAU, MARGINS)):
        raise ValueError("unexpected design or input")
    reps = record["repetitions"]
    if [r["seed"] for r in reps] != list(SEEDS):
        raise ValueError("incomplete calibration")
    for r in reps:
        s = r["seed"]
        if (r["calibration_seed"] != [s, 1] or r["evaluation_seed"] != [s, 2]
                or set(r["selected"]) != set(METHODS)):
            raise ValueError("unexpected streams or methods")
    w = covariates(SOURCE)
    tr = np.asarray(record["transform"])
    lam = np.asarray(record["gaussian"]["lam"])
    np.testing.assert_allclose(tr.T @ np.cov(w.T) @ tr, np.eye(len(lam)), atol=1e-12)
    np.testing.assert_allclose(np.linalg.eigvalsh(np.cov(w.T)), lam, atol=1e-12)
    return reps, w, tr, lam


def adjusted(w, outcomes, d, raw):
    """Partial out intercept and covariates from the balanced treatment indicator."""
    x = w - w.mean(0)
    y = outcomes - outcomes.mean(0)
    inv = np.linalg.inv(x.T @ x)
    fraction = 1 - np.sum((d @ inv)*d, axis=1)
    if np.any(fraction < 1e-12):
        raise ArithmeticError("rank-deficient OLS treatment contrast")
    return (raw - (2/np.sqrt(len(w))) * d @ (inv @ x.T @ y)) / fraction[:, None]


def acceptance(sample, lam, rule):
    score = sample.score(rule["family"], rule["coefficient"], lam)
    return score <= rule["t"]


def risk(errors):
    mse = np.mean(errors**2)
    return dict(bias=errors.mean(), variance=errors.var(), mse=mse, rmse=np.sqrt(mse))


def evaluate(rep, w, transform, lam, outcomes, size=N):
    d, raw = draw(w, rep["evaluation_seed"], size, outcomes)
    sample = Sample(d, transform)
    errors = (raw, adjusted(w, outcomes, d, raw))
    rows = []
    for method in ("random", *METHODS):
        mask = None
        if method == "random":
            mask = np.ones(len(d), bool)
        else:
            rule = rep["selected"][method]["rule"]
            if rule is not None:
                mask = acceptance(sample, lam, rule)
        info = dict(seed=rep["seed"], method=method, status="no_candidate",
                    count=None, F=None, V=None, L=None, passed=None)
        if mask is not None:
            count = int(mask.sum())
            info.update(status="insufficient", count=count, F=count/size)
            if count > d.shape[1]:
                _, _, (loss, v, *_) = moments(d[mask], transform)
                passed = None if method == "random" else achieved(count/size, count/size, v)
                info.update(status="ok", L=loss, V=v, passed=passed)
        for j, outcome in enumerate(OUTCOMES):
            for est, error in zip(ESTIMATORS, errors):
                values = risk(error[mask, j]) if info["status"] == "ok" else dict.fromkeys(METRICS)
                rows.append(dict(info, outcome=outcome, estimator=est, **values))
    return rows


def write(name, rows):
    with (HERE / name).open("w", newline="") as f:
        writer = csv.DictWriter(f, fieldnames=rows[0], lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def main():
    reps, w, tr, lam = load_design()
    y = controls(SOURCE, OUTCOMES)
    if not np.isin(y[:, 1], [0, 1]).all():
        raise ValueError("invalid unemployment indicator")
    with ProcessPoolExecutor(max_workers=3) as pool:
        jobs = [pool.submit(evaluate, rep, w, tr, lam, y) for rep in reps]
        rows = [r for job in jobs for r in job.result()]
    write("results.csv", rows)
    meta = dict(rules_sha256=digest(RULES), results_sha256=digest(HERE / "results.csv"),
                controls=len(y), zero_income=int((y[:, 0] == 0).sum()),
                unemployed=int(y[:, 1].sum()), missing=0,
                random_exact_mse=dict(zip(OUTCOMES, (4/len(y))*y.var(0, ddof=1))))
    (HERE / "evaluation.json").write_text(json.dumps(meta, indent=2, allow_nan=False)+"\n")
    print("Evaluated", len(rows), "aggregate rows")


if __name__ == "__main__":
    main()
