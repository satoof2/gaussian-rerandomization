import csv
import unittest

import numpy as np
from scipy.stats import t

from experiments.estimation.run import draw, models
from experiments.finite.check import population
from experiments.matched_risk.run import HERE, H2, directions, records
from experiments.matched_risk.summary import interval, summarize


def table(name):
    with (HERE / name).open() as f:
        return list(csv.DictReader(f))


class MatchedRisk(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.data = records()
        cls.rows = table("results.csv")

    def test_replay_and_identities(self):
        saved = {(str(r["seed"]), key): item["A"] for r in self.data
                 for key, item in r["rules"].items()}
        self.assertEqual(len(self.rows), 30*9*36)
        cells = set()
        for x in self.rows:
            key = x["seed"], x["family"] + "_" + x["margin"]
            cells.add(key)
            a = saved[key]
            self.assertEqual(int(x["count"]), a["count"])
            for k in ("F", "L", "V"):
                self.assertAlmostEqual(float(x[k]), a[k], delta=1e-12)
            self.assertEqual(int(x["point"]), a["joint"])
            self.assertEqual(int(x["interval"]), a["joint95"])
            mse = float(x["mse"])
            self.assertAlmostEqual(mse, float(x["bias2"])+float(x["variance"]), delta=1e-12)
            if x["identity_error"]:
                self.assertLess(float(x["identity_error"]), 1e-11)
            if x["model"] == "sphere" and x["estimator"] == "diff":
                self.assertAlmostEqual(mse, H2*a["L"]/6, delta=1e-12)
        self.assertEqual(len(cells), 270)

    def test_observed_means(self):
        r = self.data[0]
        w, tr = population(), np.array(r["transform"])
        d, z = draw(w, 185, r["streams"]["A"], True)
        common = directions(tr, r["rules"]["floor_0"]["calibration"])
        rule = r["rules"]["sum_0"]["calibration"]
        u = rule["coefficient"]
        mask = (1-u)*(d*d).sum(1) + u*((d@tr)**2).sum(1) <= rule["t"]
        observed = z[mask]
        rows = {x["model"]: x for x in self.rows if x["seed"] == str(r["seed"])
                and x["margin"] == "0" and x["family"] == "sum" and x["estimator"] == "diff"}
        for name, b0, b1, noise in models(w, tr, common):
            y0, y1 = w@b0 + noise, 1 + w@b1 + noise
            e = observed@y1/185 - (~observed)@y0/260 - (y1-y0).mean()
            self.assertAlmostEqual(float(rows[name]["mse"]), np.mean(e**2), delta=1e-12)

    def test_pairs(self):
        self.assertEqual(interval([]), (None, None, None))
        self.assertEqual(interval([1]), (1, None, None))
        means, pairs = summarize(reversed(self.rows))
        self.assertEqual(len(means), 324)
        self.assertEqual(len(pairs), len(table("paired.csv")))
        index = {(x["seed"], x["family"]): x for x in self.rows
                 if x["margin"] == "0" and x["model"] == "weak" and x["estimator"] == "diff"}
        for p in table("paired.csv"):
            if (p["margin"], p["model"], p["estimator"], p["metric"]) != ("0","weak","diff","mse"):
                continue
            diffs = []
            for r in self.data:
                a, b = [index[str(r["seed"]), p[k]] for k in ("left", "right")]
                flag = p["subset"]
                if flag == "all" or a[flag] == b[flag] == "1":
                    diffs.append(float(a["mse"])-float(b["mse"]))
            n = len(diffs)
            self.assertEqual(int(p["n"]), n)
            if n > 1:
                ci = t.interval(.95, n-1, loc=np.mean(diffs), scale=np.std(diffs, ddof=1)/np.sqrt(n))
                np.testing.assert_allclose([float(p["lo"]), float(p["hi"])], ci, atol=1e-14)
