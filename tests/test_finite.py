"""Finite population regression checks, including the four-unit example."""
import unittest

import numpy as np

from experiments.finite.check import cutoff, enumerate_all, moments, population, scores


class FiniteTest(unittest.TestCase):
    def test_unequal(self):
        w = np.array([[-4], [-1], [5]]) / np.sqrt(21)
        d = enumerate_all(w, 1)
        np.testing.assert_allclose(d[:, 0], [-4, -1, 5] / np.sqrt(14))
        a = d[scores(d, np.eye(1), 1.25, 1.25) <= 1]
        self.assertEqual(len(a), 2)
        mu, k, stats = moments(a, np.eye(1))
        np.testing.assert_allclose(mu, [-5 / (2*np.sqrt(14))])
        np.testing.assert_allclose(k, [[9/56]])
        np.testing.assert_allclose(stats, [17/28, 9/56, 25/56, 17/28, 25/56])

    def test_equal(self):
        w = np.array([[-3], [-1], [1], [3]]) / np.sqrt(20/3)
        d = enumerate_all(w, 2)
        a = d[scores(d, np.eye(1), 1.25, 1.25) <= 1]
        self.assertEqual(len(a), 4)
        np.testing.assert_allclose(a, -a[::-1])
        mu, k, stats = moments(a, np.eye(1))
        np.testing.assert_allclose(mu, [0], atol=1e-15)
        np.testing.assert_allclose(k, [[.3]])
        np.testing.assert_allclose(stats, [.3, .3, 0, .3, 0], atol=1e-15)

    def test_joint_cutoff_includes_ties(self):
        d = np.array([[0., 0.], [1., 0.], [0., 2.], [2., 0.]])
        s = scores(d, np.diag([2., .5]), 4., 4.)
        np.testing.assert_allclose(s, [0, 1, 1, 4])
        self.assertEqual(cutoff(s, 2), (1., 1, 2))

    def test_full_covariance(self):
        d = np.array([[1., 1.], [-1., -1.]])
        _, _, stats = moments(d, np.diag([1., 2.]))
        np.testing.assert_allclose(stats, [2, 5, 0, 5, 0])

    def test_data(self):
        w = population()
        self.assertEqual(w.shape, (445, 6))
        np.testing.assert_allclose(w.mean(axis=0), 0, atol=1e-14)
        np.testing.assert_allclose(w.std(axis=0, ddof=1), 1)
