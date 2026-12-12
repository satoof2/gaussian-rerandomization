import csv
from io import StringIO
from itertools import combinations
import json
import unittest

import numpy as np
from scipy.stats import t

from experiments.calibration_sensitivity.run import Sample
from experiments.estimation.run import draw as draw_indicators
from experiments.observed_placebo import design, run, summary


class ObservedPlacebo(unittest.TestCase):
    def test_all_complements_and_ols(self):
        # All 70 allocations, using the same acceptance code as the main experiment.
        w = np.array([[-2, 0], [0, -3], [1, 1], [4, 3], [2, -2], [-1, 4], [-3, 2], [3, -1.]])
        w -= w.mean(0)
        y = np.array([[0, 1], [1, 0], [4, 0], [7, 0], [0, 1], [0, 1], [30, 0], [3., 0]])
        z = np.zeros((70, 8))
        for row, ix in zip(z, combinations(range(8), 4)):
            row[list(ix)] = 1
        np.testing.assert_array_equal(z[::-1], 1-z)
        d = (2*z-1) @ w / np.sqrt(8)
        raw = (z @ y - (1-z) @ y) / 4
        ols = run.adjusted(w, y, d, raw)
        direct = [np.linalg.lstsq(np.column_stack([np.ones(8), r, w]), y, rcond=None)[0][1]
                  for r in z]
        np.testing.assert_allclose(ols, direct, atol=1e-12)
        np.testing.assert_allclose(raw.var(0), .5*y.var(0, ddof=1))
        lam, tr = design.whitening(w)
        sample = Sample(d, tr)
        for family, coef in zip(design.FAMILIES, [lam.mean(), lam.mean(), .5]):
            score = sample.score(family, coef, lam)
            rule = dict(family=family, coefficient=coef, t=np.sort(score)[18])
            mask = run.acceptance(sample, lam, rule)
            self.assertTrue(0 < mask.sum() < len(mask))
            self.assertGreaterEqual(mask.sum(), 20)  # tied complement included
            np.testing.assert_array_equal(mask, mask[::-1])
            for e in (raw, ols):
                np.testing.assert_allclose(e[mask], -e[mask][::-1], atol=1e-12)
                np.testing.assert_allclose(e[mask].mean(0), 0, atol=1e-12)

    def test_permuting_outcomes_preserves_calibration(self):
        # Keep the permuted CSV entirely in memory, never bypass production file hashes.
        with design.SOURCE.open() as f:
            reader = csv.DictReader(f)
            rows = list(reader)
        controls = [r for r in rows if r["train"] == "0"]
        self.assertEqual(len(controls), 260)
        for k in run.OUTCOMES:
            vals = [r[k] for r in controls]
            self.assertNotEqual(vals, vals[::-1])
            for r, x in zip(controls, reversed(vals)):
                r[k] = x
        buf = StringIO()
        writer = csv.DictWriter(buf, fieldnames=reader.fieldnames)
        writer.writeheader()
        writer.writerows(rows)
        buf.seek(0)
        w = design.covariates(buf)
        np.testing.assert_array_equal(w, design.covariates(design.SOURCE))
        tr, model = design.model(w)
        actual = design.fit(w, tr, model, design.SEEDS[0])
        expected = json.loads(design.RULES.read_text())["repetitions"][0]
        for method in design.METHODS:
            a, b = (x["selected"][method] for x in (actual, expected))
            self.assertEqual(a["eligible"], b["eligible"])
            for k in ("coefficient", "t", "count", "L", "V"):
                self.assertAlmostEqual(a["rule"][k], b["rule"][k], delta=1e-11)

    def test_evaluation_replay(self):
        reps, w, tr, lam = run.load_design()
        y = design.controls(design.SOURCE, run.OUTCOMES)
        saved = summary.read()
        for row in run.evaluate(reps[0], w, tr, lam, y):
            key = tuple(row[k] for k in ("seed", "method", "outcome", "estimator"))
            for name in ("count", "F", "V", "L", *run.METRICS):
                self.assertAlmostEqual(row[name], float(saved[key][name]), delta=1e-12)
        # Independently draw a prefix by full sort and compute the two means directly.
        seed = reps[0]["evaluation_seed"]
        keys = np.random.default_rng(seed).random((20, 260))
        order = np.argsort(keys, axis=1)
        d, raw = design.draw(w, seed, 20, y)
        for matrix, output, scale in ((w, d, np.sqrt(130/2)), (y, raw, 1)):
            a = matrix[order[:, :130]].mean(1)
            b = matrix[order[:, 130:]].mean(1)
            np.testing.assert_allclose(output, scale*(a-b), atol=1e-13)

    def test_independent_first_evaluation(self):
        reps, w, tr, lam = run.load_design()
        rep = reps[0]
        y = design.controls(design.SOURCE, run.OUTCOMES)
        data = summary.read()
        d, z = draw_indicators(w, 130, rep["evaluation_seed"], keep=True)
        squares = (d @ tr)**2
        x, q = squares.sum(1), np.sum(d**2, axis=1)
        for method in design.METHODS:
            rule = rep["selected"][method]["rule"]
            u, t0 = rule["coefficient"], rule["t"]
            if method.startswith("floor"):
                mask = np.sum(squares*np.maximum(lam,u), axis=1) <= t0
            elif method.startswith("joint"):
                mask = (x <= t0) & (q <= t0*u)
            else:
                mask = q*(1-u) + x*u <= t0
            ids = z[mask]
            raw = ids @ y/130 - (~ids) @ y/130
            ols = np.array([np.linalg.lstsq(np.column_stack([np.ones(len(w)), r, w]),
                                            y, rcond=None)[0][1] for r in ids])
            for j, out in enumerate(run.OUTCOMES):
                for est, values in zip(run.ESTIMATORS, (raw, ols)):
                    row = data[rep["seed"], method, out, est]
                    self.assertEqual(len(ids), int(row["count"]))
                    e = values[:, j]
                    actual = e.mean(), e.var(), np.mean(e**2), np.sqrt(np.mean(e**2))
                    expected = [float(row[k]) for k in run.METRICS]
                    np.testing.assert_allclose(actual, expected, rtol=0, atol=1e-12)

    def test_missing_and_insufficient(self):
        reps, w, tr, lam = run.load_design()
        rep = reps[0]
        rep["selected"]["floor_5"]["rule"] = None
        rep["selected"]["sum_5"]["rule"]["t"] = -1
        rows = run.evaluate(rep, w, tr, lam, np.ones((260, 2)), size=100)
        for row in rows:
            if row["method"] in ("floor_5", "sum_5"):
                expected = "no_candidate" if row["method"] == "floor_5" else "insufficient"
                self.assertEqual(row["status"], expected)
                self.assertIsNone(row["mse"])
                self.assertFalse(summary.eligible(row, "all"))
        self.assertEqual(summary.describe([]), (None, None, None))
        self.assertEqual(summary.describe([1]), (1, None, None))

    def test_saved_tables_and_common_pass(self):
        data = summary.read()
        self.assertEqual(len(data), 1200)
        means, pairs = summary.aggregate(data)
        for name, rows in (("summary.csv", means), ("paired.csv", pairs)):
            with (design.HERE / name).open() as f:
                saved = list(csv.DictReader(f))
            self.assertEqual(len(saved), len(rows))
            for a,b in zip(saved, rows):
                for k, v in b.items():
                    if isinstance(v, (float, np.floating)):
                        self.assertAlmostEqual(float(a[k]), v, delta=1e-12)
                    else:
                        self.assertEqual(a[k], "" if v is None else str(v))
        for pair in pairs:
            diff = []
            for s in design.SEEDS:
                a,b = [data[s, pair[k], pair["outcome"], pair["estimator"]] for k in ("left","right")]
                if pair["subset"] == "pass" and "False" in (a["passed"], b["passed"]):
                    continue
                diff.append(float(a["rmse"])-float(b["rmse"]))
            self.assertEqual(len(diff), pair["n"])
            interval = t.interval(.95, len(diff)-1, loc=np.mean(diff),
                                  scale=np.std(diff, ddof=1)/np.sqrt(len(diff)))
            np.testing.assert_allclose(interval, [pair["rmse_lo"], pair["rmse_hi"]], atol=1e-13)
