"""Reproduce the saved candidates and check single ellipsoids by scale derivatives."""
import csv
import unittest
from pathlib import Path

from mpmath import mp

from experiments.benchmark.candidates import WEIGHTS, exponential_cdf, rows


class CandidateTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.actual = list(rows())

    def test_recorded_values(self):
        path = Path(__file__).resolve().parents[1] / "experiments/benchmark/candidates.csv"
        with path.open(newline="") as f:
            recorded = list(csv.DictReader(f))
        self.assertEqual(len(self.actual), 6)
        for a, b in zip(self.actual, recorded, strict=True):
            for key, value in a.items():
                if isinstance(value, str) or value is None:
                    self.assertEqual(value or "", b[key])
                else:
                    self.assertAlmostEqual(value, float(b[key]), delta=1e-10)

    def test_single_ellipsoids(self):
        with mp.workdps(50):
            lam = list(map(mp.mpf, WEIGHTS))
            for a in self.actual:
                if a["rule"] not in ("floor", "sum", "Euclidean"):
                    continue
                c = mp.mpf(str(a["c"] or 0))
                w = [max(x, c) if a["rule"] == "floor" else x+c for x in lam]
                self.assertEqual(len(set(w)), 3)
                t = mp.mpf(str(a["threshold"]))
                f = exponential_cdf(t, w)
                self.assertAlmostEqual(float(f), .01, delta=1e-13)
                v = []
                for i in range(3):
                    df = mp.diff(lambda x: exponential_cdf(t, w[:i]+[x]+w[i+1:]), w[i])
                    v.append(1 + w[i]*df/f)
                    self.assertAlmostEqual(float(v[i]), a[f"v{i+1}"], delta=1e-12)
                self.assertAlmostEqual(float(2*mp.fdot(lam, v)), a["L"], delta=1e-12)
