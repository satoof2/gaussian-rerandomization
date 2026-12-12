"""Run from the repository root."""
import json
from pathlib import Path

import numpy as np
from scipy.stats import binomtest

from experiments.finite.check import (SEEDS, SHA, COLUMNS, cutoff, enumerate_all,
                                      moments, population, simulate)
from experiments.floor_solver.solve import solve


def whitening(w):
    lam, q = np.linalg.eigh(np.atleast_2d(np.cov(w.T)))
    keep = lam > max(w.shape) * np.finfo(float).eps * lam[-1]
    if not keep.any():
        raise ValueError("zero covariance rank")
    return lam[keep], q[:, keep] / np.sqrt(lam[keep])


def scores(d, transform, weights):
    return np.sum((d @ transform)**2 * weights, axis=1)


def calibrate(d, transform, solution):
    lam = np.array(solution["lam"])
    rank = int(np.ceil(solution["p"] * len(d)))
    squared = (d @ transform)**2

    def fit(c, threshold=None):
        weights = np.maximum(lam, c)
        s = np.sum(squared * weights, axis=1)
        if threshold is None:
            threshold = cutoff(s, rank)[0]
        accepted = d[s <= threshold]
        rule = dict(c=c, weights=weights.tolist(), t=threshold,
                    below=int((s < threshold).sum()), ties=int((s == threshold).sum()),
                    count=len(accepted), L=None, V=None)
        if len(accepted) > len(lam):
            _, _, (rule["L"], rule["V"], *_) = moments(accepted, transform)
        return rule

    fixed = fit(solution["c"], solution["t"])
    adjusted = fit(solution["c"])
    grid = np.unique(np.r_[np.linspace(lam.min(), lam.max(), 41), solution["c"]])
    candidates = [fit(c) for c in grid]
    eligible = [r for r in candidates if r["V"] is not None
                and r["V"] <= .95 * solution["tau"]]
    best = min(eligible, key=lambda r: r["L"], default=None)
    return dict(gaussian=fixed, threshold=adjusted, refit=best)


def evaluate(d, transform, rule, p, tau, rng=None):
    s = scores(d, transform, rule["weights"])
    a = d[s <= rule["t"]]
    n, k = len(d), len(a)
    f = k / n
    row = dict(n=n, count=k, ties=int((s == rule["t"]).sum()), F=f,
               joint=None, joint95=None)
    if rng is None:
        lo = hi = f
    else:
        lo, hi = binomtest(k, n).proportion_ci(.975)
    row["F_interval"] = [lo, hi]
    if not k or (rng is not None and k <= transform.shape[1]):
        return dict(row, status="insufficient")
    mu, cov, (loss, v, *_) = moments(a, transform)
    upper = v
    if rng is not None:
        z = a @ transform
        boot = []
        for _ in range(1000):
            sample = z[rng.integers(k, size=k)]
            sample -= sample.mean(axis=0)
            boot.append(np.linalg.eigvalsh(sample.T @ sample / k)[-1])
        upper = np.quantile(boot, .975)
    # Operational equivalence band, including its endpoints.
    def joint(left, right, bound):
        return bool(left >= .9*p - 1e-15 and right <= 1.1*p + 1e-15 and bound <= tau)

    return dict(row, status="exact" if rng is None else "simulated",
                mu=mu.tolist(), K=cov.tolist(), L=loss, V=v, V_upper=upper,
                joint=joint(f, f, v), joint95=joint(lo, hi, upper))


def experiment(name, w, m, p, tau, seed):
    lam, transform = whitening(w)
    solution = solve(lam, [1]*len(lam), p, tau)
    solution.pop("elapsed_s")
    exact = name != "jtrain2"
    record = dict(name=name, treated=m, size=len(w), gaussian=solution,
                  transform=transform.tolist(), calibration_seed=[seed, 1],
                  evaluation_seed=None if exact else seed, rules={})
    if solution["status"] not in ("pending", "feasible"):
        return record
    rng = np.random.default_rng([seed, 1])
    if exact:
        record["w"] = w.tolist()
        d = enumerate_all(w, m)
        cal = d[rng.integers(len(d), size=20000)]
    else:
        record.update(sha256=SHA, columns=COLUMNS)
        cal = simulate(w, rng)
    record.update(calibration_n=len(cal), rank=int(np.ceil(p*len(cal))))
    rules = calibrate(cal, transform, solution)
    if not exact:
        d = simulate(w, np.random.default_rng(seed))
    for method, rule in rules.items():
        if rule is None:
            result = dict(status="no_eligible_candidate")
        else:
            bootstrap = None if exact else np.random.default_rng([seed, 3])
            result = evaluate(d, transform, rule, p, tau, bootstrap)
        record["rules"][method] = dict(calibration=rule, evaluation=result)
    return record


def records():
    for values, m in [([-4, -1, 5], 1), ([-3, -1, 1, 3], 2)]:
        w = np.array(values)[:, None] / np.std(values, ddof=1)
        yield experiment("small", w, m, .5, .5, SEEDS[0])
    w = population()
    for seed in SEEDS:
        yield experiment("jtrain2", w, 185, .01, .18, seed)


if __name__ == "__main__":
    with Path(__file__).with_name("results.jsonl").open("w") as output:
        for record in records():
            print(json.dumps(record, allow_nan=False), file=output, flush=True)
