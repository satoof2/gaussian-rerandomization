import csv
import unittest

import numpy as np

from experiments.estimation.common import HERE, paired


def read(name):
    with (HERE / name).open() as source:
        return list(csv.DictReader(source))


class CommonDirectionTest(unittest.TestCase):
    def test_pair_selection(self):
        rows = []
        for rule, flags, values in [
                ("refit", [True, False, True], [1, 2, 3]),
                ("random", [None]*3, [3, 5, 7]),
                ("joint", [False, True, True], [3, 7, 8]),
                ("euclidean", [False]*3, [1, 2, 3])]:
            for seed, (flag, v) in enumerate(zip(flags, values)):
                rows.append(dict(treated=185, seed=seed, direction="worst_R",
                                 rule=rule, joint=flag, variance=v, mse=v))
        pairs = {x["rule"]: x for x in paired(rows[::-1])
                 if x["subset"] == "joint" and x["metric"] == "mse"}
        self.assertEqual(pairs["random"]["pairs"], 2)
        self.assertAlmostEqual(pairs["random"]["delta"], 3.)
        self.assertLess(pairs["random"]["lo"], 3.)
        self.assertEqual(pairs["joint"]["pairs"], 1)
        self.assertAlmostEqual(pairs["joint"]["delta"], 5.)
        self.assertIsNone(pairs["joint"]["hi"])
        self.assertIsNone(pairs["euclidean"]["delta"])

    def test_common_direction_reproduces_refit(self):
        rows = read("common.csv")
        main = {(r["treated"], r["seed"], r["model"], r["rule"]): r
                for r in read("results.csv")
                if r["estimator"] == "diff" and r["model"].startswith("worst_")}
        self.assertEqual(len(rows), 2*5*2*7)
        self.assertEqual(len(main), len(rows))
        for row in rows:
            expected = main[row["treated"], row["seed"], row["direction"], row["rule"]]
            self.assertEqual(row["accepted"], expected["accepted"])
            self.assertEqual(row["joint"], expected["joint"])
            cols = ["F", "L", "V", "R"]
            if row["rule"] == "refit":
                cols.extend(["bias", "variance", "mse"])
            np.testing.assert_allclose([float(row[k]) for k in cols],
                                       [float(expected[k]) for k in cols],
                                       atol=1e-12, rtol=0)
