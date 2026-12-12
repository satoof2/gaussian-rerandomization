"""Regression checks for the full-vector conditional Gaussian samplers."""
import unittest
from math import erf, exp, pi, sqrt

import numpy as np
from scipy.integrate import quad
from scipy.special import gammainc
from scipy.stats import ks_2samp, kstest

from experiments.reference.integral import WEIGHTS, X, Y, integrate
from experiments.sampling.sampler import sample


class SamplingTest(unittest.TestCase):
    def test_joint_reference_and_rejection(self):
        lam = np.repeat(np.array(WEIGHTS, float), 2)
        x, y = float(X), float(Y)
        p, *g, loss, _ = map(float, integrate(WEIGHTS, X, Y))
        ref = np.array(g) / (2 * p)
        rect = float(integrate(WEIGHTS, str(.8*x), str(.75*y))[0]) / p
        samples = []
        for seed, method in enumerate(("reject", "direction"), 41):
            n = 12_000
            result = sample(lam, x, y, n, np.random.default_rng(seed), method=method)
            d = result.vectors
            self.assertEqual(d.shape, (n, 6))
            xi = d / np.sqrt(lam)
            xx = (xi**2).sum(axis=1)
            yy = (d**2).sum(axis=1)
            self.assertTrue(np.all((xx <= x) & (yy <= y)))
            s = yy / xx
            mass = gammainc(3, np.minimum(x, y/s) / 2)
            self.assertLess(kstest(gammainc(3, xx/2) / mass, "uniform").statistic, .025)
            self.assertAlmostEqual(np.mean((xx <= .8*x) & (yy <= .75*y)), rect, delta=.025)
            self.assertAlmostEqual(yy.mean(), loss, delta=.01)
            np.testing.assert_allclose(xi.mean(axis=0), 0, atol=.02)
            np.testing.assert_allclose(np.cov(xi.T, ddof=0), np.diag(np.repeat(ref, 2)),
                                       atol=.012, rtol=0)
            rate = p if method == "reject" else p / gammainc(3, x/2)
            self.assertAlmostEqual(result.accepted / result.proposed, rate,
                                   delta=6*np.sqrt(rate*(1-rate)/result.proposed))
            samples.append((xx, yy, s, xi.sum(axis=1)))
        for left, right in zip(*samples, strict=True):
            self.assertLess(ks_2samp(left, right).statistic, .035)

    def test_isotropic_single_bound_and_signs(self):
        for d in (1, 3):
            for x, y in ((.75, np.inf), (np.inf, 1.5), (.75, 1.5)):
                with self.subTest(d=d, x=x, y=y):
                    result = sample([2]*d, x, y, 6000, np.random.default_rng(4),
                                    batch_size=127, max_proposals=6000)
                    self.assertEqual(result.accepted, 6000)
                    self.assertEqual(result.proposed, 6000)
                    xx = (result.vectors**2).sum(axis=1) / 2
                    pit = gammainc(d/2, xx/2) / gammainc(d/2, .75/2)
                    self.assertLess(kstest(pit, "uniform").statistic, .03)
                    self.assertAlmostEqual(np.mean(result.vectors[:, 0] < 0), .5, delta=.03)

    def test_rotated_unequal_blocks(self):
        lam = np.array([3., .25, .25])
        basis = np.array([[.6, -.8, 0], [.8, .6, 0], [0, 0, 1]])
        for method in ("direction", "reject"):
            def draw(o):
                return sample(lam, 2., 1., 300, np.random.default_rng(18), method=method,
                              basis=o, batch_size=37).vectors
            d = draw(basis)
            np.testing.assert_allclose(d, draw(None) @ basis.T, atol=1e-14)
            precision = (basis / lam) @ basis.T
            self.assertTrue(np.all(((d @ precision)*d).sum(axis=1) <= 2))
            self.assertTrue(np.all((d*d).sum(axis=1) <= 1))

    def test_rare_joint_direction_and_radius(self):
        # On S^2, signed latitude coordinate t and azimuth phi are independent
        # uniforms before selection. Test their joint law with the radius after it.
        x, y = 1e-4, 6e-5
        lam = np.array([.2, 1.4, 1.4])
        basis = np.array([[1, 2, 2], [2, 1, -2], [-2, 2, -1]]) / 3
        n = 65_536
        result = sample(lam, x, y, n, np.random.default_rng(1403), basis=basis)
        xi = (result.vectors @ basis) / np.sqrt(lam)
        xx = (xi**2).sum(axis=1)
        yy = (result.vectors**2).sum(axis=1)
        self.assertTrue(np.all((xx <= x) & (yy <= y)))
        t = xi[:, 0] / np.sqrt(xx)
        phi = np.arctan2(xi[:, 2], xi[:, 1])
        edges = np.linspace(-1, 1, 9)
        bins = (edges, np.linspace(-pi, pi, 9), [0, .4*x, x])
        observed = np.histogramdd((t, phi, xx), bins=bins)[0]
        self.assertEqual(observed.sum(), n)

        # Closed form for chi-square(3), independent of the sampler's gammainc.
        def c3(h):
            return erf(sqrt(h/2)) - sqrt(2*h/pi)*exp(-h/2)

        def weight(t):
            return c3(min(x, y/(1.4-1.2*t*t)))

        cut = sqrt(2/3)  # switch of the active constraint
        mass = np.array([quad(weight, a, b, points=[-cut, cut], epsabs=1e-17)[0]/2
                         for a, b in zip(edges[:-1], edges[1:], strict=True)])
        # The inner ball X <= .4*x satisfies both constraints in every direction.
        inner = np.diff(edges) * c3(.4*x)/2
        shells = np.stack((inner, mass-inner), axis=1)
        expected = n * shells[:, None, :] / (8*mass.sum())
        self.assertLess(np.max(np.abs(observed-expected)/np.sqrt(expected)), 6)

    def test_rare_event_and_limits(self):
        rng = np.random.default_rng(42)
        result = sample([1, 2], 1e-12, 1e-12, 32, rng, max_proposals=200)
        self.assertTrue(np.all((result.vectors**2).sum(axis=1) <= 1e-12))
        for method in ("direction", "reject"):
            with self.assertRaises(TimeoutError):
                sample([1], 1., 1., 4, rng, method=method, max_proposals=3)
            with self.assertRaises(TimeoutError):
                sample([1, 1000], 1., 1e-6, 3, np.random.default_rng(14),
                       method=method, max_proposals=3)
        with self.assertRaises(FloatingPointError):
            sample([1]*10, 1e-100, 1., 3, rng)
        empty = sample([1]*10, 1e-100, 1., 0, rng)
        self.assertEqual(empty.vectors.shape, (0, 10))
        self.assertEqual((empty.proposed, empty.accepted), (0, 0))

    def test_invalid_inputs(self):
        rng = np.random.default_rng(0)
        for lam in ([], [[1]], [0], [-1], [np.inf], [np.nan]):
            with self.assertRaises(ValueError):
                sample(lam, 1., 1., 1, rng)
        for x, y in ((0, 1), (1, -1), (np.nan, 1)):
            with self.assertRaises(ValueError):
                sample([1], x, y, 1, rng)
        for kw in (dict(basis=[[2]]), dict(basis=np.eye(2)), dict(batch_size=0),
                   dict(method="unknown"), dict(max_proposals=0)):
            with self.assertRaises(ValueError):
                sample([1], 1., 1., 1, rng, **kw)
