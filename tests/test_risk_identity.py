"""Compare direct outcome contrasts with finite-population design moments."""
from itertools import combinations
import unittest

import numpy as np
from scipy.linalg import eigh

from experiments.finite.check import enumerate_all, moments, scores


def population():
    w = np.array([[-3, -2], [-2, 1], [-1, -1], [0, 2], [2, -3], [4, 3]])
    return w / w.std(axis=0, ddof=1)


def errors(y0, y1, m):
    """Observed difference minus the population effect, in finite-population subset order."""
    effect = (y1 - y0).mean()
    out = []
    for treated in combinations(range(len(y0)), m):
        mask = np.zeros(len(y0), dtype=bool)
        mask[list(treated)] = True
        out.append(y1[mask].mean() - y0[~mask].mean() - effect)
    return np.array(out)


def design(w, m, x, y):
    sigma = w.T @ w / (len(w)-1)
    lam, q = np.linalg.eigh(sigma)
    transform = q / np.sqrt(lam)
    d = enumerate_all(w, m)
    keep = scores(d, transform, x, y) <= 1
    return sigma, d, keep, moments(d[keep], transform)


class RiskIdentityTest(unittest.TestCase):
    def test_finite_population_scalar(self):
        for values, m, count, bias, var, mse in [
            ([-3, -1, 1, 3], 2, 4, 0, .3, .3),
            ([-4, -1, 5], 1, 2, -5*np.sqrt(3/28)/2, 27/112, 51/56),
        ]:
            w = np.array(values)[:, None] / np.std(values, ddof=1)
            _, _, keep, (mu, k, stats) = design(w, m, 1.25, 1.25)
            self.assertEqual(keep.sum(), count)
            y0 = 2 + w[:, 0]
            err = errors(y0, y0+3, m)[keep]
            h = np.sqrt(1/m + 1/(len(w)-m))
            actual = [err.mean(), err.var(), np.mean(err**2)]
            np.testing.assert_allclose(actual, [bias, var, mse], atol=1e-14)
            np.testing.assert_allclose(actual, [h*mu[0], h*h*k[0, 0], h*h*stats[0]],
                                       atol=1e-14)

    def test_directional_risks(self):
        w = population()
        for m, count in [(3, 8), (2, 7)]:
            s, _, keep, (mu, k, stats) = design(w, m, 1.5, 10)
            self.assertEqual(keep.sum(), count)
            loss, v, mu2, raw, gap = stats
            self.assertEqual(bool(gap > 1e-4), m == 2)
            h = np.sqrt(1/m + 1/(len(w)-m))
            second = k + np.outer(mu, mu)

            def risk(beta):
                y0 = 4 + w @ beta
                e = errors(y0, y0+2, m)
                np.testing.assert_allclose(e.var(), h*h*(beta @ s @ beta))
                a = e[keep]
                actual = [a.mean(), a.var(), np.mean(a**2)]
                np.testing.assert_allclose(actual, [
                    h*(beta @ mu), h*h*(beta @ k @ beta), h*h*(beta @ second @ beta)
                ], atol=1e-14)
                return actual

            # Equally spaced angles integrate all quadratic forms exactly.
            angles = np.arange(8)*np.pi/4
            avg = np.mean([risk(np.array([np.cos(t), np.sin(t)])) for t in angles], axis=0)
            np.testing.assert_allclose(avg, [0, h*h*(loss-mu2)/2, h*h*loss/2], atol=1e-14)
            for matrix, worst, index in [(k, v, 1), (second, raw, 2)]:
                values, vectors = eigh(matrix, s)
                beta = vectors[:, -1]
                self.assertAlmostEqual(values[-1], worst)
                self.assertAlmostEqual(beta @ s @ beta, 1)
                self.assertAlmostEqual(risk(beta)[index], h*h*worst)
                self.assertAlmostEqual(risk(beta/h)[index], worst)

    def test_same_rate_direction_reversal(self):
        w = population()
        e = errors(w[:, 1], w[:, 1]+2, 2)
        losses, mses = [], []
        for x, y in [(2.6, 10), (10, 2.8)]:
            _, _, keep, (_, _, stats) = design(w, 2, x, y)
            self.assertEqual(keep.sum(), 10)
            losses.append(stats[0])
            mses.append(np.mean(e[keep]**2))
        self.assertGreater(*losses)
        self.assertLess(*mses)

    def test_residual_selection(self):
        w = population()
        z = np.eye(len(w))[:, 0]
        reg = np.column_stack((np.ones(len(w)), w))
        residual = z - reg @ np.linalg.lstsq(reg, z, rcond=None)[0]
        for m in (2, 3):
            _, d, keep, (mu, k, _) = design(w, m, 1.5, 10)
            h = np.sqrt(1/m + 1/(len(w)-m))
            r = errors(residual, residual, m)
            np.testing.assert_allclose(d.T @ r, 0, atol=1e-14)
            y0 = w[:, 1] + residual
            e = errors(y0, y0+2, m)[keep]
            cross = np.mean(d[keep, 1]*r[keep])
            self.assertGreater(abs(cross), .01)
            u = r[keep]
            bias = h*mu[1] + u.mean()
            var = h*h*k[1, 1] + u.var() + 2*h*(cross - mu[1]*u.mean())
            mse = h*h*(k[1, 1]+mu[1]**2) + np.mean(u*u) + 2*h*cross
            np.testing.assert_allclose([e.mean(), e.var(), np.mean(e*e)],
                                       [bias, var, mse], atol=1e-14)

    def test_heterogeneous_effect(self):
        w = population()
        b0, b1 = np.array([1., -2.]), np.array([3., 1.])
        for m in (2, 3):
            _, d, keep, _ = design(w, m, 1.5, 10)
            e = errors(1+w@b0, 3+w@b1, m)
            effective = ((len(w)-m)*b1 + m*b0)/len(w)
            h = np.sqrt(1/m + 1/(len(w)-m))
            np.testing.assert_allclose(e[keep], h*d[keep] @ effective, atol=1e-14)
