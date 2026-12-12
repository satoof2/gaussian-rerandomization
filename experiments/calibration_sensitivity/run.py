"""Fit once per seed, then measure the frozen rules on two fresh streams."""
from concurrent.futures import ProcessPoolExecutor
import hashlib
import json
from pathlib import Path
from time import perf_counter

import numpy as np
from scipy.stats import binomtest

from experiments.finite.check import COLUMNS, N, SHA, cutoff, moments, population, simulate
from experiments.finite_floor.run import whitening
from experiments.floor_solver.solve import solve

ROOT = Path(__file__).parent
SEEDS = range(903001, 903031)
MARGINS = (0, 5, 10)
P, TAU = .01, .18


class Sample:
    def __init__(self, d, transform):
        self.d = d
        self.transform = transform
        self.squared = (d @ transform)**2
        self.x = self.squared.sum(axis=1)
        self.y = (d**2).sum(axis=1)

    def score(self, family, coefficient, lam):
        if family == "floor":
            return np.sum(self.squared * np.maximum(lam, coefficient), axis=1)
        if family == "joint":
            return np.maximum(self.x, self.y / coefficient)
        if family == "sum":
            return (1 - coefficient) * self.y + coefficient * self.x
        raise ValueError(family)

    def measure(self, score, threshold, bootstrap_seed=None):
        accepted = self.d[score <= threshold]
        n, k = len(score), len(accepted)
        ties = int(np.count_nonzero(score == threshold))
        row = dict(n=n, count=k, below=k-ties, ties=ties, F=k/n)
        if bootstrap_seed is not None:
            lo, hi = binomtest(k, n).proportion_ci(.975)
            row.update(F_interval=[lo, hi], joint=None, joint95=None)
        if k <= self.transform.shape[1]:
            return dict(row, status="insufficient")
        mu, cov, (loss, v, bias, *_) = moments(accepted, self.transform)
        row.update(status="ok", mu=mu.tolist(), K=cov.tolist(), L=loss, V=v, mu2=bias)
        if bootstrap_seed is not None:
            rng = np.random.default_rng(bootstrap_seed)
            z = accepted @ self.transform
            boot = np.empty(1000)
            for i in range(len(boot)):
                a = z[rng.integers(k, size=k)]
                a -= a.mean(axis=0)
                boot[i] = np.linalg.eigvalsh(a.T @ a / k)[-1]
            upper = np.quantile(boot, .975)
            row.update(V_upper=upper, joint=achieved(k/n, k/n, v),
                       joint95=achieved(lo, hi, upper))
        return row


def achieved(left, right, bound):
    return bool(left >= .009 and right <= .011 and bound <= TAU)


def select(candidates, margin):
    eligible = [r for r in candidates if r["status"] == "ok"
                and r["V"] <= (1 - margin / 100) * TAU]
    best = min(eligible, key=lambda r: (r["L"], r["coefficient"]), default=None)
    return dict(eligible=len(eligible), calibration=best)


def calibrate(sample, solution):
    lam = np.array(solution["lam"])
    rank = int(np.ceil(P * len(sample.d)))

    def fit(family, coefficient, threshold=None):
        score = sample.score(family, coefficient, lam)
        if threshold is None:
            threshold = cutoff(score, rank)[0]
        return dict(sample.measure(score, threshold), family=family,
                    coefficient=coefficient, t=threshold)

    rules, seconds = {}, {}
    for name, t in [("gaussian", solution["t"]), ("threshold", None)]:
        start = perf_counter()
        rules[name] = dict(calibration=fit("floor", solution["c"], t))
        seconds[name] = perf_counter() - start

    grids = dict(floor=np.r_[np.linspace(lam.min(), lam.max(), 41), solution["c"]],
                 joint=np.linspace(lam.min(), lam.max(), 42),
                 sum=np.linspace(0, 1, 42))
    for family, grid in grids.items():
        start = perf_counter()
        candidates = [fit(family, value) for value in grid]
        for margin in MARGINS:
            rules[f"{family}_{margin}"] = select(candidates, margin)
        seconds[family] = perf_counter() - start
    return rules, seconds


def evaluate(sample, rule, lam, bootstrap_seed=None):
    if rule is None:
        return dict(status="no_eligible_candidate")
    score = sample.score(rule["family"], rule["coefficient"], lam)
    return sample.measure(score, rule["t"], bootstrap_seed)


def experiment(seed):
    seeds = {key: [seed, i] for i, key in enumerate(("cal", "A", "B", "boot"), 1)}
    w = population()
    lam, transform = whitening(w)
    solution = solve(lam, [1]*len(lam), P, TAU)
    if solution["status"] not in ("pending", "feasible"):
        raise ArithmeticError(solution["reason"])
    seconds = dict(solve=solution.pop("elapsed_s"))

    def draw(key):
        start = perf_counter()
        d = simulate(w, np.random.default_rng(seeds[key]))
        if len(d) != 200_000:
            raise ValueError("calibration requires 200,000 assignments per stream")
        seconds[f"draw_{key}"] = perf_counter() - start
        start = perf_counter()
        sample = Sample(d, transform)
        seconds[f"prepare_{key}"] = perf_counter() - start
        return sample

    rules, cost = calibrate(draw("cal"), solution)
    seconds.update(cost)
    for key in ("A", "B"):
        sample = draw(key)
        for item in rules.values():
            item[key] = evaluate(sample, item["calibration"], lam,
                                 seeds["boot"] if key == "A" else None)
    return dict(seed=seed, streams=seeds, sha256=SHA, columns=COLUMNS, n=N,
                plan_sha256=hashlib.sha256((ROOT / "plan.md").read_bytes()).hexdigest(),
                transform=transform.tolist(), gaussian=solution, seconds=seconds, rules=rules)


def main():
    tmp = ROOT / "results.jsonl.tmp"
    with ProcessPoolExecutor(max_workers=3) as pool, tmp.open("w") as out:
        for record in pool.map(experiment, SEEDS):
            print(json.dumps(record, allow_nan=False, separators=(",", ":")), file=out, flush=True)
            print(record["seed"], flush=True)
    tmp.replace(ROOT / "results.jsonl")


if __name__ == "__main__":
    main()
