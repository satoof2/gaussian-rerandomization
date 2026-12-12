import csv
import hashlib
import json
import unittest

import numpy as np

from experiments.calibration_sensitivity import run, summarize
from experiments.finite_floor import run as pilot


class CalibrationTest(unittest.TestCase):
    def test_pilot_and_equal_budgets(self):
        lam = np.array([.5, 1.5])
        transform = np.diag(lam**-.5)
        d = np.random.default_rng(88).normal(size=(5000, 2)) * np.sqrt(lam)
        sample = run.Sample(d, transform)
        solution = dict(lam=lam, c=.77, t=.02, p=.01, tau=.18)
        rules, _ = run.calibrate(sample, solution)
        old = pilot.calibrate(d, transform, solution)
        for family in ("joint", "sum", "floor"):
            for margin in run.MARGINS:
                self.assertEqual(rules[f"{family}_{margin}"]["eligible"], 42)
        for before, after in (("gaussian", "gaussian"), ("threshold", "threshold"),
                              ("refit", "floor_5")):
            r = rules[after]["calibration"]
            self.assertEqual(r["coefficient"], old[before]["c"])
            for key in ("t", "below", "ties", "L", "V"):
                self.assertEqual(r[key], old[before][key])
            result = run.evaluate(sample, r, lam, [88, 4])
            reference = pilot.evaluate(d, transform, old[before], .01, .18,
                                       np.random.default_rng([88, 4]))
            for key in ("V_upper", "F_interval", "joint", "joint95"):
                self.assertEqual(result[key], reference[key])

    def test_scores_and_ties(self):
        d = np.array([[1., 0.], [-1., 0.], [0., 1.], [0., -1.], [2., 2.]])
        sample = run.Sample(d, np.diag([2., .5]))
        lam = np.array([.25, 4.])
        x, y = 4*d[:, 0]**2 + .25*d[:, 1]**2, np.sum(d*d, axis=1)
        joint = sample.score("joint", .5, lam)
        np.testing.assert_array_equal(joint <= 3, (x <= 3) & (y <= 1.5))
        np.testing.assert_allclose(sample.score("sum", .25, lam), .75*y + .25*x)
        rules, _ = run.calibrate(sample, dict(lam=lam, c=.25, t=1.))
        cal = rules["threshold"]["calibration"]
        self.assertEqual((cal["below"], cal["ties"], cal["count"]), (0, 4, 4))
        self.assertEqual(sample.measure(joint, 3)["status"], "insufficient")
        self.assertTrue(run.achieved(.009, .011, .18))
        self.assertFalse(run.achieved(.00899, .011, .18))

    def test_selection_and_missing(self):
        a = dict(status="ok", L=.3, V=.17, coefficient=.5)
        b = dict(a, coefficient=.4)
        c = dict(a, V=.18, L=.2)
        candidates = [a, b, c, dict(status="insufficient")]
        self.assertEqual(run.select(candidates, 0)["calibration"], c)
        self.assertEqual(run.select(candidates, 5)["calibration"], b)
        self.assertIsNone(run.select(candidates, 10)["calibration"])
        missing = run.evaluate(None, None, None)
        stats = summarize.summarize([dict(A=missing, B=missing)])
        self.assertEqual((stats["total"], stats["no_candidate"], stats["joint"]), (1, 1, 0))
        self.assertIsNone(stats["V_mean"])

    def test_intersection_and_noise(self):
        def item(value, point, interval):
            return dict(A=dict.fromkeys(summarize.METRICS, value)
                        | dict(status="ok", joint=point, joint95=interval))

        rows = [dict(rules=dict(a=item(3, True, True), b=item(1, True, False))),
                dict(rules=dict(a=item(4, False, False), b=item(4, True, True))),
                dict(rules=dict(a=item(8, True, True), b=dict(A=run.evaluate(None, None, None))))]
        all_rows, point, interval = [summarize.paired(rows, "a", "b", label)
                                     for label in ("all", "joint", "joint95")]
        self.assertEqual((all_rows["n"], point["n"], interval["n"]), (2, 1, 0))
        self.assertEqual(all_rows["lower_V_higher_L"], 0)
        self.assertEqual((all_rows["V_mean"], point["V_mean"]), (1, 2))
        self.assertIsNone(point["L_lo"])
        self.assertIsNone(interval["L_mean"])
        self.assertEqual(summarize.components([1, 3], [3, 1]),
                         dict(evaluation_var=2, calibration_var=-2))


class SavedExperimentTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with (run.ROOT / "results.jsonl").open() as source:
            cls.records = list(map(json.loads, source))

    def test_plan_and_moments(self):
        digest = hashlib.sha256((run.ROOT / "plan.md").read_bytes()).hexdigest()
        self.assertEqual([r["seed"] for r in self.records], list(range(903001, 903031)))
        for r in self.records:
            self.assertEqual(r["plan_sha256"], digest)
            self.assertEqual(r["sha256"], run.SHA)
            self.assertEqual(r["streams"], {k: [r["seed"], i] for i, k in
                                           enumerate(("cal", "A", "B", "boot"), 1)})
            self.assertEqual(len(r["rules"]), 11)
            transform = np.array(r["transform"])
            for name, item in r["rules"].items():
                cal = item["calibration"]
                if cal is None:
                    self.assertEqual(item["eligible"], 0)
                    self.assertEqual(item["A"]["status"], "no_eligible_candidate")
                    continue
                if name != "gaussian":
                    self.assertLess(cal["below"], 2000)
                    self.assertGreaterEqual(cal["count"], 2000)
                if "eligible" in item:
                    margin = int(name.split("_")[1])
                    self.assertLessEqual(cal["V"], .18 * (1-margin/100))
                for row in (cal, item["A"], item["B"]):
                    self.assertEqual(row["F"], row["count"]/200000)
                    self.assertEqual(row["count"], row["below"] + row["ties"])
                    k = np.array(row["K"])
                    self.assertAlmostEqual(row["mu2"], np.dot(row["mu"], row["mu"]))
                    self.assertAlmostEqual(row["L"], np.trace(k) + row["mu2"])
                    self.assertAlmostEqual(row["V"], np.linalg.eigvalsh(transform.T @ k @ transform)[-1])
                a = item["A"]
                lo, hi = a["F_interval"]
                self.assertEqual(a["joint"], .009 <= a["F"] <= .011 and a["V"] <= .18)
                self.assertEqual(a["joint95"], .009 <= lo <= hi <= .011 and a["V_upper"] <= .18)

    def test_saved_tables(self):
        for name, expected in summarize.tables(self.records):
            with (run.ROOT / f"{name}.csv").open() as source:
                rows = list(csv.DictReader(source))
            self.assertEqual(len(rows), len(expected))
            for actual, entry in zip(rows, expected):
                for key, value in entry.items():
                    if isinstance(value, str) or value is None:
                        self.assertEqual(actual[key], value or "")
                    else:
                        self.assertAlmostEqual(float(actual[key]), value, places=12)
