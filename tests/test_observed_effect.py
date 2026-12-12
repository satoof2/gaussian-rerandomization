import unittest
from itertools import combinations

import numpy as np

from experiments.observed_effect.run import complete, errors, inputs, observed, scenarios


class ObservedEffect(unittest.TestCase):
    def test_observed(self):
        _, a, z = inputs()
        result = observed(a["re78"], z)
        self.assertAlmostEqual(result["diff"], 1.7943430731)
        self.assertAlmostEqual(result["se"], .6709967297)
        self.assertEqual((result["zero_t"], result["zero_c"]), (45, 92))
        models = dict(scenarios(a, z))
        self.assertEqual(len(models), 13)
        for name, (t, c) in models.items():
            np.testing.assert_array_equal(np.where(z, t, c), a["re78"])
            if name.endswith("_clip"):
                self.assertGreaterEqual(min(t.min(), c.min()), 0)

    def test_constant(self):
        y = np.array([0., 2., 4.])
        z = np.array([True, False, False])
        t, c = complete(y, z, 2, False)
        np.testing.assert_array_equal(t-c, [2]*3)
        self.assertEqual(c[0], -2)

    def test_enumeration(self):
        t = np.array([4., 1., 0., 7., 3., 8.])
        c = np.array([3., 2., 1., 0., 5., 4.])
        for m in (2, 3):
            z = np.array([np.isin(np.arange(6), ix) for ix in combinations(range(6), m)])
            direct = np.array([t[u].mean()-c[~u].mean() for u in z]) - (t-c).mean()
            np.testing.assert_allclose(errors(z, m, t, c), direct, atol=1e-14)
            self.assertAlmostEqual(direct.mean(), 0)
            keep = z[:, 0] == z[:, 1]
            gap = (direct[keep]**2).mean() - (direct**2).mean()
            b = t/m + c/(6-m)
            x = z.astype(float)-m/6
            q = x[keep].T @ x[keep]/keep.sum() - x.T @ x/len(z)
            self.assertAlmostEqual(b @ q @ b, gap)
            if m == 2:
                self.assertGreater(abs(q[0, 0]), .01)
                continue
            # Known complete randomization. Off-diagonal HT terms suffice.
            np.testing.assert_allclose(q.diagonal(), 0, atol=1e-14)
            estimates = []
            for u in z:
                y = np.where(u, t, c)
                same = u[:, None] == u[None, :]
                pair_prob = np.where(same, 3*2/30, 3*3/30)
                estimates.append(y @ (q/pair_prob) @ y / 9)
            self.assertAlmostEqual(np.mean(estimates), gap)

    def test_saved_results(self):
        import csv
        from experiments.observed_effect.run import HERE, records

        def read(name):
            with (HERE / name).open() as f:
                return list(csv.DictReader(f))

        checks = read("checks.csv")
        self.assertEqual(len(checks), 90)
        reference = {r["seed"]: r for r in records()}
        for row in checks:
            item = reference[int(row["seed"])]["rules"][row["family"]+"_5"]["A"]
            self.assertEqual(int(row["count"]), item["count"])
        rows = read("results.csv")
        self.assertEqual(len(rows), 1560)
        for row in rows:
            self.assertAlmostEqual(float(row["bias"])**2 + float(row["variance"]),
                                   float(row["mse"]))
        for row in read("means.csv"):
            group = [float(x["mse"]) for x in rows if x["model"] == row["model"]
                     and x["family"] == row["family"]]
            self.assertEqual(len(group), 30)
            self.assertAlmostEqual(np.mean(group), float(row["mse"]))
