import json
import unittest
from fractions import Fraction
from pathlib import Path
from unittest.mock import patch

from experiments.floor_check.check import cdf_bounds
from experiments.interior.report import cases
from experiments.interior.solve import interior

BASE = [.1, .5, 2.4], [2]*3, .01, .18
NEAR = [1, 1.0000000001, 3], [1, 2, 1], .05, .14
RESULTS = Path(__file__).resolve().parents[1] / "experiments/interior/results.jsonl"


class InteriorTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.rows = dict(cases())
        cls.saved = {r["name"]: r for r in map(json.loads, RESULTS.read_text().splitlines())}

    def test_report(self):
        self.assertEqual(self.rows.keys(), self.saved.keys())
        for name, row in self.rows.items():
            saved = self.saved[name]
            self.assertEqual(row["status"], saved["status"])
            self.assertGreaterEqual(saved["extra_s"], 0)
            self.assertTrue(saved["reason"])
            self.assertEqual(len(row["trials"]), len(saved["trials"]))
            for trial, stored in zip(row["trials"], saved["trials"]):
                for k in ("c", "t", "V_minus_tau", "F_minus_p", "L", "delta_L"):
                    self.assertAlmostEqual(trial[k], stored[k], delta=2e-12)

    def test_saved_certificates(self):
        for name in ("base", "other_p"):
            r = self.saved[name]
            self.assertEqual(r["status"], "certified")
            base, last = r["boundary"], r["trials"][-1]
            self.assertEqual(base["status"], "pending")
            self.assertFalse(base["certified"])
            self.assertGreater(last["c"], base["c"])
            self.assertGreater(last["t"], base["t"])
            self.assertEqual(last["weights"][0] == last["weights"][1], name == "other_p")
            p, tau = Fraction(str(base["p"])), Fraction("0.18")
            lam = list(map(Fraction, ("0.1", "0.5", "2.4")))
            for row, bounds in ((base, r["boundary_bounds"]), (last, last["bounds"])):
                w = [max(x, Fraction(str(row["c"]))) for x in lam]
                left, right = map(Fraction, bounds["t"])
                self.assertLess(cdf_bounds(left, w, 60)[1], p)
                self.assertGreater(cdf_bounds(right, w, 60)[0], p)
                # Check moment bounds at the original endpoints before display rounding.
                t = Fraction(str(row["t"]))
                low = [cdf_bounds(t-t/10**13, w+[x], 60)[0]/p for x in w]
                high = [cdf_bounds(t+t/10**13, w+[x], 60)[1]/p for x in w]
                dual = 2*sum(x*v-tau*(x-b) for x, b, v in zip(w, lam, low))
                self.assertLessEqual(Fraction(bounds["B"][0]), dual)
                self.assertGreaterEqual(Fraction(bounds["V"][1]), max(high))
                self.assertGreaterEqual(Fraction(bounds["L"][1]), 2*sum(
                    x*v for x, v in zip(lam, high)))
            self.assertLessEqual(Fraction(last["bounds"]["V"][1]), tau-Fraction("1e-8"))
            gap = Fraction(last["bounds"]["L"][1])-Fraction(r["boundary_bounds"]["B"][0])
            self.assertEqual(gap, Fraction(last["gap_upper"]))
            self.assertTrue(0 < gap <= Fraction("1e-7"))

    def test_numerical_only(self):
        r = self.rows["near"]
        self.assertEqual(r["status"], "numerical")
        last = r["trials"][-1]
        self.assertLess(last["V_minus_tau"], -r["margin"])
        self.assertNotIn("gap_upper", last)
        for check in (r["boundary_check"], last["check"]):
            for k in ("solver_diff", "order_diff"):
                self.assertLess(max(check[k].values()), 1e-11)
        with patch("experiments.interior.solve.compare", return_value=dict(
                reference={}, solver_diff={"v": 1e-4}, order_diff={"v": 0})):
            self.assertEqual(interior(*NEAR)["status"], "pending")

    def test_stops(self):
        for name, status in (("ball", "pending"), ("inactive", "inactive"),
                             ("infeasible", "infeasible"), ("solver_budget", "failed")):
            self.assertEqual(self.rows[name]["status"], status)
            self.assertFalse(self.rows[name]["trials"])
        for name in ("retry_budget", "loss_budget"):
            r = self.rows[name]
            self.assertEqual(r["status"], "pending")
            self.assertEqual(len(r["trials"]), r["attempts"])
        self.assertEqual(interior(*BASE, attempts=0)["status"], "pending")
        self.assertEqual(interior(*BASE, margin=.1)["status"], "pending")
        with patch("experiments.interior.solve.enclose", side_effect=ArithmeticError("bracket")):
            self.assertEqual(interior(*BASE)["status"], "failed")

    def test_refine(self):
        r = interior(*BASE, max_loss=1e-8)
        self.assertEqual(r["status"], "certified")
        self.assertLess(r["trials"][-1]["c"], r["trials"][-2]["c"])
        for bad in (dict(attempts=-1), dict(margin=0), dict(max_loss=float("nan"))):
            with self.assertRaises(ValueError):
                interior(*BASE, **bad)
