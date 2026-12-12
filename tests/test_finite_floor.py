import json
from pathlib import Path
import unittest
from unittest.mock import patch

import numpy as np

from experiments.finite.check import SEEDS, enumerate_all, population
from experiments.finite_floor import run


class FiniteFloorTest(unittest.TestCase):
    def test_support(self):
        w = np.array([[-1., -1.], [0., 0.], [1., 1.]])
        lam, transform = run.whitening(w)
        np.testing.assert_allclose(lam, [2])
        np.testing.assert_allclose(transform.T @ np.cov(w.T) @ transform, [[1]])
        with self.assertRaises(ValueError):
            run.whitening(w * 0)

    def test_exact(self):
        records = run.records()
        unequal, equal = next(records), next(records)
        for record in (unequal, equal):
            d = enumerate_all(np.array(record["w"]), record["treated"])
            rules = record["rules"]
            self.assertAlmostEqual(rules["gaussian"]["evaluation"]["F"], 1/3)
            self.assertEqual(rules["threshold"], rules["refit"])
            rule = rules["threshold"]["calibration"]
            result = run.evaluate(d, np.array(record["transform"]), rule, .5, .5)
            self.assertEqual(result, rules["threshold"]["evaluation"])
            self.assertAlmostEqual(result["F"], 2/3)
            self.assertFalse(result["joint"])
        a = unequal["rules"]["threshold"]["evaluation"]
        self.assertAlmostEqual(a["L"], 17/28)
        self.assertAlmostEqual(a["V"], 9/56)
        b = equal["rules"]["threshold"]["evaluation"]
        self.assertEqual(b["ties"], 2)
        self.assertAlmostEqual(b["mu"][0], 0)

    def test_insufficient_and_no_refit(self):
        d = np.array([[0.], [1.], [2.]])
        rules = run.calibrate(d, np.eye(1), dict(lam=[1], p=.3, c=1, t=.1, tau=.2))
        self.assertIsNone(rules["refit"])
        row = run.evaluate(d, np.eye(1), rules["threshold"], .3, .2,
                           np.random.default_rng(42))
        self.assertEqual(row["status"], "insufficient")
        self.assertIsNone(row["joint95"])

    def test_failed_has_no_rules(self):
        with patch.object(run, "solve", return_value=dict(status="failed", reason="test", elapsed_s=0)):
            self.assertEqual(next(run.records())["rules"], {})

    def test_handoff(self):
        lines = Path(run.__file__).with_name("results.jsonl").read_text().splitlines()
        rows = [json.loads(line) for line in lines][2:]
        self.assertEqual([r["evaluation_seed"] for r in rows], list(SEEDS))
        cov = np.cov(population().T)
        for r in rows:
            g = r["gaussian"]
            self.assertEqual(g["status"], "pending")
            self.assertFalse(g["certified"])
            t = np.array(r["transform"])
            np.testing.assert_allclose(t.T @ cov @ t, np.eye(6), atol=1e-12)
            for name, item in r["rules"].items():
                a, b = item["calibration"], item["evaluation"]
                np.testing.assert_allclose(a["weights"], np.maximum(g["lam"], a["c"]))
                if name != "gaussian":
                    self.assertLess(a["below"], r["rank"])
                    self.assertGreaterEqual(a["count"], r["rank"])
                if name == "refit":
                    self.assertLessEqual(a["V"], .95 * g["tau"])
                self.assertAlmostEqual(b["L"], np.trace(b["K"]) + np.dot(b["mu"], b["mu"]))
                self.assertAlmostEqual(b["V"], np.linalg.eigvalsh(t.T @ b["K"] @ t)[-1])
                lo, hi = b["F_interval"]
                self.assertEqual(b["joint95"], lo >= .009 and hi <= .011
                                 and b["V_upper"] <= .18)
