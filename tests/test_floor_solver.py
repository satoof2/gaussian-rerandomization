import csv
import json
import unittest
from math import pi, sin
from pathlib import Path

from scipy.integrate import quad
from scipy.special import gammainc

from experiments.floor_solver.report import cases
from experiments.floor_solver.solve import quantile, solve

ROOT = Path(__file__).resolve().parents[1] / "experiments"
BASE = [.1, .5, 2.4], [2, 2, 2]


class FloorSolverTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = dict(cases())

    def test_independent_reference(self):
        with (ROOT / "floor_check/results.csv").open() as src:
            refs = {r["case"]: r for r in csv.DictReader(src)
                    if r["kind"] == "boundary" and r["digits"] == "50"}
        for name in ("base", "other_p"):
            row, ref = self.rows[name], refs[name]
            self.assertEqual((row["case"], row["status"]), ("interior", "pending"))
            for key in ("c", "t", "L", "B", "V"):
                self.assertAlmostEqual(row[key], float(ref[key]), delta=2e-12)
            for i, v in enumerate(row["v"], 1):
                self.assertAlmostEqual(v, float(ref[f"v{i}"]), delta=2e-12)
            lo, hi = row["bracket"]
            self.assertLessEqual(lo, float(ref["c"]))
            self.assertLessEqual(float(ref["c"]), hi)
            self.assertLessEqual(hi - lo, hi * row["tol"])
            self.assertLessEqual(abs(row["V_minus_tau"]), row["tol"])
            self.assertLessEqual(abs(row["F_minus_p"]), row["p"] * row["tol"])
            self.assertAlmostEqual(row["gap"], 0, delta=2e-12)
        self.assertEqual(*self.rows["other_p"]["v"][:2])

    def test_odd_degrees_by_angular_integration(self):
        # In two dimensions the direction is uniform and the radius squared is chi2.
        row = quantile([.3, 2.1], [1, 1], .17)
        def integrate(f):
            return 2 / pi * quad(lambda u: f(sin(u)**2), 0, pi / 2)[0]
        def z(s):
            return row["t"] / (2 * (.3 * (1 - s) + 2.1 * s))
        self.assertAlmostEqual(integrate(lambda s: gammainc(1, z(s))), .17, places=12)
        for v, share in zip(row["v"], (lambda s: 1-s, lambda s: s)):
            val = integrate(lambda s: 2 * share(s) * gammainc(2, z(s))) / .17
            self.assertAlmostEqual(v, val, places=12)

    def test_endpoints(self):
        for name, case, status in [
            ("infeasible", "infeasible", "infeasible"), ("isotropic", "isotropic", "feasible"),
            ("ball", "ball", "pending"), ("euclidean_edge", "euclidean", "pending"),
            ("inactive", "euclidean", "feasible"), ("near", "interior", "pending"),
        ]:
            row = self.rows[name]
            self.assertEqual((row["case"], row["status"]), (case, status))
            self.assertFalse(row["certified"])
        mp = self.rows["base"]["m_p"]
        self.assertEqual(solve(*BASE, .01, mp - 1e-12)["status"], "pending")
        self.assertEqual(solve([1], [3], .2, 0)["status"], "infeasible")
        self.assertEqual(self.rows["inactive"]["gap"], 0)

    def test_merge_and_scale(self):
        a = solve([2.4, .1, .5, .1], [2, 1, 2, 1], .01, .18)
        b = solve([1, 5, 24], [2]*3, .01, .18)
        for i, j in enumerate([2, 0, 1, 0]):
            self.assertAlmostEqual(a["v"][i], b["v"][j], places=10)
        for key in ("t", "c", "L", "B"):
            self.assertAlmostEqual(10*a[key], b[key], places=9)

    def test_failures(self):
        self.assertEqual(self.rows["budget"]["status"], "failed")
        self.assertEqual(solve(*BASE, .01, .18, max_terms=1)["status"], "failed")
        for w, n in [([], []), ([1], [0]), ([1], [1.5]), ([0], [1]), ([1, 2], [1])]:
            with self.assertRaises(ValueError):
                solve(w, n, .1, .3)
        with self.assertRaises(ValueError):
            solve(*BASE, 1, .3)

    def test_report(self):
        with (ROOT / "floor_solver/results.jsonl").open() as src:
            saved = [json.loads(line) for line in src]
        self.assertEqual([r["name"] for r in saved], list(self.rows))
        for r in saved:
            row = self.rows[r["name"]]
            self.assertEqual(row["status"], r["status"])
            self.assertGreaterEqual(r["elapsed_s"], 0)
            for k in ("L", "B", "F", "V", "c", "t"):
                if k in row:
                    self.assertAlmostEqual(row[k], r[k], delta=2e-12)
