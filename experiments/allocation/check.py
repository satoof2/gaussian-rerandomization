"""Exhaustive allocation checks and generation costs. Run as a module."""
from collections import Counter
import gc
from itertools import combinations
import platform
from random import Random
from statistics import median
from time import perf_counter
import tracemalloc

import numpy as np

from .sampler import Design, completions

ROWS = ((0, 0), (0, 0), (1, 2), (1, 1), (2, 0),
        (2, 3), (3, 2), (4, 5), (4, 3), (5, 4))
X, Y = "0.6", "0.45"
DRAWS, REPEATS, SEED = 10_000, 5, 20261212


def reference(rows, m, x, y):
    """Compute D from both group means, independently of the integer test."""
    n = len(rows)
    w = np.asarray(rows, dtype=float)
    w = (w - w.mean(axis=0)) / w.std(axis=0, ddof=1)
    labels = list(combinations(range(n), m))
    mask = np.zeros((len(labels), n), dtype=bool)
    mask[np.arange(len(labels))[:, None], labels] = True
    d = np.sqrt(m * (n-m) / n) * (mask @ w / m - (~mask) @ w / (n-m))
    sigma = w.T @ w / (n-1)
    xx = (d * np.linalg.solve(sigma, d.T).T).sum(axis=1)
    yy = (d*d).sum(axis=1)
    # The numerical reference is used only on instances clear of ties.
    gap = min(np.min(abs(xx - float(x))), np.min(abs(yy - float(y))))
    if gap < 1e-10:
        raise ValueError("use a rational oracle for boundary cases")
    return dict(zip(labels, d)), xx <= float(x), yy <= float(y), gap


def moments(points):
    d = np.asarray(points)
    mu = d.mean(axis=0)
    return mu, (d - mu).T @ (d - mu) / len(d)


def verify(m):
    design = Design(ROWS, m, X, Y)
    all_d, px, py, gap = reference(ROWS, m, X, Y)
    target = {a: d for (a, d), ok in zip(all_d.items(), px & py) if ok}
    if {a for a in all_d if design.accepts(a)} != target.keys():
        raise AssertionError("integer and direct acceptance tests disagree")
    root = completions(design)
    ranked = [root.unrank(i) for i in range(root.count)]
    if Counter(ranked) != Counter(target.keys()):
        raise AssertionError("accepted subsets and ranks are not in bijection")
    mu, k = moments(list(target.values()))
    rank_mu, rank_k = moments([all_d[a] for a in ranked])
    np.testing.assert_allclose(rank_mu, mu, atol=1e-14, rtol=0)
    np.testing.assert_allclose(rank_k, k, atol=1e-14, rtol=0)
    print(f"\n{m}+{design.n-m}  accepted={root.count}/{len(all_d)}  mass=1/{root.count}"
          f"  X-only={sum(px & ~py)}  Y-only={sum(~px & py)}  min_gap={gap:.6g}")
    print("all ranks matched once, max abs errors (mu,K)",
          float(max(abs(rank_mu-mu))), float(abs(rank_k-k).max()))
    print("mu", mu)
    print("K", k)
    for method in ("count", "reject"):
        rng = Random(SEED)
        draw = root.draw if method == "count" else lambda r: design.reject(r)[0]
        samples = [draw(rng) for _ in range(DRAWS)]
        freq = Counter(samples)
        if not freq.keys() <= target.keys():
            raise AssertionError("invalid generated allocation")
        tv = sum(abs(freq[a]/DRAWS - 1/root.count) for a in target) / 2
        est_mu, est_k = moments([target[a] for a in samples])
        print(f"{method} observed={len(freq)} empirical_TV={tv:.6g}"
              f" max_abs_mu={abs(est_mu-mu).max():.6g} max_abs_K={abs(est_k-k).max():.6g}")
    return design, root


def stream(design, root, rng, size):
    if root is None:
        return sum(design.reject(rng)[1] for _ in range(size))
    for _ in range(size):
        root.draw(rng)
    return size


def measure(func, *args):
    gc.collect()
    tracemalloc.start()
    try:
        result = func(*args)  # Keep the returned graph alive during measurement.
        _, peak = tracemalloc.get_traced_memory()
        gc.collect()
        live, _ = tracemalloc.get_traced_memory()
        return live, peak
    finally:
        tracemalloc.stop()


def benchmark(design, root):
    live, peak = measure(completions, design)
    builds, draws, rejects, trials = [], [], [], []
    for i in range(REPEATS):
        rng = Random(SEED + i)
        start = perf_counter()
        tree = completions(design)
        built = perf_counter()
        stream(design, tree, rng, DRAWS)
        finish = perf_counter()
        builds.append(built - start)
        draws.append(finish - built)
        del tree

        rng = Random(SEED + i)
        start = perf_counter()
        trials.append(stream(design, None, rng, DRAWS))
        rejects.append(perf_counter() - start)
    print(f"count build_ms={1000*median(builds):.3f} live_B={live} peak_B={peak}")
    for name, node, times in (("count", root, draws), ("reject", None, rejects)):
        _, peak = measure(stream, design, node, Random(SEED), DRAWS)
        total = [a+b for a, b in zip(builds, times)] if node else times
        print(f"{name} stream_ms={1000*median(times):.3f} peak_extra_B={peak}"
              f" total_ms={1000*median(total):.3f}")
    print("reject trials", trials)


if __name__ == "__main__":
    print(platform.python_version(), platform.system(), platform.machine(), "numpy", np.__version__)
    print(f"rows={ROWS}\nx={X} y={Y} draws={DRAWS} repeats={REPEATS} seed={SEED}")
    np.set_printoptions(precision=10, suppress=True)
    for m in (5, 3):
        benchmark(*verify(m))
