"""Check randomization in a fixed finite population. Run from the repository root."""
import hashlib
from itertools import combinations
from pathlib import Path

import numpy as np
from scipy.stats import t

from experiments.pilot.pilot import X, calibrate

SHA = "4e5416394a1ee08939ab9001dbc563c05fa0956757acf2976c857991fb845631"
COLUMNS = ("age", "educ", "married", "nodegree", "re74", "re75")
N = 200_000
TARGET = N // 100
SEEDS = range(20261212, 20261217)


def population():
    path = Path("data/raw/jtrain2.csv")
    if hashlib.sha256(path.read_bytes()).hexdigest() != SHA:
        raise ValueError("Unexpected jtrain2 CSV version")
    data = np.genfromtxt(path, names=True, delimiter=",", usecols=COLUMNS)
    w = np.column_stack([data[c] for c in COLUMNS])
    return (w - w.mean(axis=0)) / w.std(axis=0, ddof=1)


def differences(w, ix):
    # w is centered; each row of ix is a treated subset.
    n, m = len(w), ix.shape[1]
    return w[ix].sum(axis=1) * np.sqrt(n / (m * (n - m)))


def enumerate_all(w, m):
    return differences(w, np.array(list(combinations(range(len(w)), m))))


def simulate(w, rng):
    batches = []
    for _ in range(N // 1000):
        keys = rng.random((1000, len(w)))
        ix = np.argpartition(keys, 184, axis=1)[:, :185]
        batches.append(differences(w, ix))
    return np.vstack(batches)


def scores(d, transform, x, y):
    return np.maximum(np.sum((d @ transform)**2, axis=1) / x,
                      np.sum(d**2, axis=1) / y)


def cutoff(values, rank):
    scale = np.partition(values, rank - 1)[rank - 1]
    return scale, np.sum(values < scale), np.sum(values == scale)


def moments(d, transform):
    mu = d.mean(axis=0)
    centered = d - mu
    k = centered.T @ centered / len(d)
    loss = np.sum(d**2, axis=1).mean()
    bias = mu @ mu
    np.testing.assert_allclose(loss, np.trace(k) + bias, atol=1e-14, rtol=1e-12)
    v = np.linalg.eigvalsh(transform.T @ k @ transform)[-1]
    raw = np.linalg.eigvalsh(transform.T @ (k + np.outer(mu, mu)) @ transform)[-1]
    return mu, k, np.array([loss, v, bias, raw, raw - v])


def small():
    for values, m in [([-4, -1, 5], 1), ([-3, -1, 1, 3], 2)]:
        w = np.array(values)[:, None] / np.std(values, ddof=1)
        d = enumerate_all(w, m)
        a = d[scores(d, np.eye(1), 1.25, 1.25) <= 1]
        print("exact", values, m, len(a), "/", len(d), "mu,K,[L V mu2 raw gap]",
              *moments(a, np.eye(1)))


def evaluate(d, transform, rng):
    count = len(d)
    p = count / N
    print("accepted", count, "F", p, "SE(F)", np.sqrt(p * (1-p) / N))
    if count <= d.shape[1]:
        raise RuntimeError("Too few acceptances for full-rank covariance")
    mu, k, stats = moments(d, transform)
    print("mu", mu, "trace(K)", np.trace(k))
    print("L V mu2 raw gap", stats)
    boot = [moments(d[rng.integers(count, size=count)], transform)[2][:2]
            for _ in range(500)]
    print("bootstrap SE(L,V)", np.std(boot, axis=0, ddof=1))
    return np.r_[p, stats[:2]]


def main():
    small()
    w = population()
    lam, q = np.linalg.eigh(np.cov(w.T))
    y, state = calibrate(lam, np.ones(6))
    transform = q / np.sqrt(lam)
    rows = []
    for seed in SEEDS:
        print("seed", seed)
        cal = simulate(w, np.random.default_rng([seed, 1]))
        scale, below, ties = cutoff(scores(cal, transform, X, y), TARGET)
        print("scale x y below ties", scale, X*scale, y*scale, below, ties)
        d = simulate(w, np.random.default_rng(seed))
        score = scores(d, transform, X, y)
        pair = []
        for i, factor in enumerate([1., scale]):
            print("adjusted" if i else "fixed", "evaluation ties", np.sum(score == factor))
            pair.append(evaluate(d[score <= factor], transform,
                                 np.random.default_rng([seed, 2, i])))
        rows.append(pair)
    fixed, adjusted = np.array(rows).transpose(1, 0, 2)
    v = 1 - 2*(state[1:7] + lam*state[7:13])/state[0]
    gaussian = np.array([state[0], lam @ v, max(v)])
    for label, samples in [("fixed", fixed), ("adjusted", adjusted),
                           ("fixed - Gaussian", fixed - gaussian),
                           ("adjusted - fixed", adjusted - fixed)]:
        avg = samples.mean(axis=0)
        se = samples.std(axis=0, ddof=1) / np.sqrt(len(samples))
        radius = t.ppf(.975, len(samples)-1) * se
        print(label, "F L V mean", avg, "SE", se, "95% lo", avg-radius, "hi", avg+radius)


if __name__ == "__main__":
    np.set_printoptions(precision=11, linewidth=140)
    main()
