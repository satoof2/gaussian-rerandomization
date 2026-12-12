import csv
from itertools import combinations
import json
import unittest

import numpy as np

from experiments.observed_placebo.design import whitening, SEEDS
from experiments.risk_decomposition import run


class RiskDecomposition(unittest.TestCase):
    def test_exact_random_and_conditional_cross(self):
        w = np.array([[1, 2], [3, 0], [4, 7], [5, 5], [6, 1], [9, 3.]])
        y = np.array([0, 1, 2, 0, 8, 15.])
        lam, tr = whitening(w)
        b, residual, exact = run.project(w, tr, y)
        signs = -np.ones((20, 6))
        for row, group in zip(signs, combinations(range(6), 3)):
            row[list(group)] = 1
        d = signs @ w / np.sqrt(6)
        parts = (d @ tr)*b*2/np.sqrt(6)
        u = signs @ residual / 3
        raw = signs @ y / 3
        for a in (parts, u, raw):
            np.testing.assert_allclose(a, -a[::-1], atol=1e-14)
        np.testing.assert_allclose(parts.sum(1)+u, raw, atol=1e-14)
        random = run.terms(parts, u, raw)
        for k in run.TERMS:
            self.assertAlmostEqual(random[k], exact[k])
        self.assertAlmostEqual(random["cross"], 0)
        sample = run.Sample(d, tr)
        rule = dict(family="floor", coefficient=lam.mean(), t=np.median(
            sample.score("floor", lam.mean(), lam)))
        keep = run.acceptance(sample, lam, rule)
        np.testing.assert_array_equal(keep, keep[::-1])
        selected = run.terms(parts[keep], u[keep], raw[keep])
        self.assertGreater(abs(selected["cross"]), 1e-6)
        self.assertLess(selected["error"], 1e-12)

    def test_replay_and_paired_intervals(self):
        with (run.HERE / "results.csv").open() as f:
            rows = [dict(r, **{k: float(v) for k, v in r.items()
                              if k not in ("method", "stream")}) for r in csv.DictReader(f)]
        self.assertEqual(len(rows), 240)
        self.assertEqual({(r["stream"], r["seed"], r["method"]) for r in rows},
                         {(a, s, m) for a in ("original", "independent")
                          for s in SEEDS for m in run.METHODS})
        meta = json.loads((run.HERE / "population.json").read_text())
        self.assertEqual(run.check(rows, run.read()), meta["replay_max_error"])
        self.assertAlmostEqual(meta["r2"], 0.0156256, places=7)
        for r in rows:
            self.assertAlmostEqual(r["p2"]+r["u2"]+r["cross"], r["mse"])
            self.assertAlmostEqual(sum(r[f"pc{i}"] for i in range(1, 7))
                                   + r["pc_offdiag"], r["p2"])
        with (run.HERE / "summary.csv").open() as f:
            for a, b in zip(run.aggregate(rows[::-1]), csv.DictReader(f), strict=True):
                for k in ("stream", "method", "term"):
                    self.assertEqual(a[k], b[k])
                for k in ("n", "mean", "diff", "lo", "hi"):
                    self.assertAlmostEqual(a[k], float(b[k]))
