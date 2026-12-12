import csv
from fractions import Fraction
import json
import unittest

from experiments.spectra_followup.joint import ROOT, records
from experiments.spectra_followup.local import assess
from experiments.spectra_followup.sign import SCALE, cdf_bounds, check


class LocalDecreaseTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = records()
        cls.stages = dict(map(json.loads, (ROOT/"joint.jsonl").read_text().splitlines()))
        cls.results = json.loads((ROOT/"local.json").read_text())

    def test_direction_cdf(self):
        # Rational values for all four laws, including both sides of the knot.
        q = Fraction
        for shape, r, value in [
            ((2, 1), q(3, 4), q(1, 2)),
            ((2, 3), q(3, 4), q(7, 8)),
            ((4, 4), q(1, 4), q(5, 32)),
            ((2, 2, 1), q(1, 16), q(1, 16)),
            ((2, 2, 1), q(1, 4), q(1, 2)),
            # sqrt(r) = 7/13, sqrt((r-1/4)/(3/4)) = 3/13
            ((2, 2, 1), q(49, 169), 4*(q(7, 13)**3-q(3, 4)*q(3, 13)**3)),
        ]:
            lo, hi = cdf_bounds(shape, r, q(1, 4))
            self.assertLessEqual(lo, value*SCALE)
            self.assertGreaterEqual(hi, value*SCALE)
            self.assertLessEqual(hi-lo, 8)

    def test_sign_and_brackets(self):
        self.assertEqual(len(self.results), 16)
        self.assertEqual({r["id"] for r in self.results}, set(self.stages))
        for row in self.results:
            key = row["id"]
            case, last = self.data[key]["case"], self.stages[key][-1]
            self.assertEqual(row["status"], "numerical")
            self.assertEqual(row["interval"], last["z"])
            self.assertTrue(all(last["z"][0] <= i["left"] < i["right"] <= last["z"][1]
                                for i in last["pending"]))
            sign = row["sign"]
            self.assertEqual(check(case["lam"], case["n"], *row["interval"], sign["n"]), sign)
            self.assertGreater(sign["H_scaled"], 0)
            self.assertLess(sign["tail_upper"], 0)
            self.assertLessEqual(sign["max_tail_upper"], 0)
            left, right = row["bracket"]
            self.assertEqual(left, last["pending"][-1]["left"])
            self.assertEqual(right, last["point"]["z"])
            self.assertLessEqual(right-left, 1e-11)
            self.assertEqual(row["cap"], case["tau"]-1e-9)
            self.assertGreater(row["V_minus_cap"][0], 0)
            self.assertLessEqual(row["V_minus_cap"][1], 0)
            self.assertLessEqual(max(map(abs, row["F_minus_p"])), 1e-12)
            self.assertAlmostEqual(row["loss"][1], last["point"]["L"], places=12)

    def test_same_candidates(self):
        with (ROOT/"rows.csv").open() as f:
            rows = [r for r in csv.DictReader(f) if r["method"] == "joint" and r["group"] == "new"]
        for row in rows:
            last = self.stages[row["id"]][-1]
            self.assertEqual(float(row["L"]), last["point"]["L"])
            self.assertEqual(bool(row["relative"]), row["analysis"] == "candidate")
        self.assertEqual(len(rows), 32)

    def test_fail_closed(self):
        key = "large-0.01-high"
        case, last = self.data[key]["case"], self.stages[key][-1]
        self.assertIsNone(check(case["lam"], case["n"], *last["z"], 1))
        with self.assertRaises(ValueError):
            check(case["lam"], [2, 2, 2], *last["z"], 64)
        self.assertEqual(assess(case, dict(last, reason="budget"))["status"], "unresolved")
        self.assertEqual(assess(case, dict(last, feasible=False))["status"], "unresolved")
        self.assertEqual(assess(dict(case, tau=case["tau"]+1e-5), last)["status"], "unresolved")
