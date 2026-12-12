"""Uniformity checks over labelled allocations, including exact threshold ties."""
from collections import Counter
from fractions import Fraction
from math import comb
from random import Random
import unittest

import numpy as np

from experiments.allocation.check import ROWS, X, Y, moments, reference
from experiments.allocation.sampler import Design, completions


class AllocationTest(unittest.TestCase):
    def test_all_ranks_and_moments(self):
        for m, size, x_only, y_only in [(5, 46, 14, 14), (3, 18, 7, 12)]:
            with self.subTest(m=m):
                d, px, py, _ = reference(ROWS, m, X, Y)
                expected = [a for a, ok in zip(d, px & py) if ok]
                self.assertEqual((len(expected), sum(px & ~py), sum(~px & py)),
                                 (size, x_only, y_only))
                design = Design(ROWS, m, X, Y)
                self.assertEqual([a for a in d if design.accepts(a)], expected)
                tree = completions(design)
                ranked = [tree.unrank(i) for i in range(tree.count)]
                self.assertEqual(Counter(ranked), Counter(expected))
                mu, k = moments([d[a] for a in expected])
                actual_mu, actual_k = moments([d[a] for a in ranked])
                np.testing.assert_allclose(actual_mu, mu, atol=1e-14, rtol=0)
                np.testing.assert_allclose(actual_k, k, atol=1e-14, rtol=0)
                if m == 5:
                    np.testing.assert_allclose(mu, 0, atol=1e-14)
                else:
                    self.assertEqual((tree.skip.count, tree.take.count), (12, 6))
                    np.testing.assert_allclose(mu, [-.061297476, .0652050664], atol=1e-9)
                rng = Random(13)
                for _ in range(100):
                    self.assertIn(tree.draw(rng), expected)
                    self.assertIn(design.reject(rng)[0], expected)

    def test_two_labels_tied_on_both_bounds(self):
        # All three labels have X=Y=1/2, 1/2, 2 respectively.
        rows = [(0,), (0,), (1,)]
        for x, y, count in [('1/2', '1/2', 2), ('0.49999999999999999', '1/2', 0),
                            ('1/2', '0.49999999999999999', 0)]:
            tree = completions(Design(rows, 1, x, y))
            self.assertEqual(tree.count, count)
            if count:
                self.assertEqual({tree.unrank(0), tree.unrank(1)}, {(0,), (1,)})

    def test_empty_and_timeout(self):
        design = Design([(-4,), (-1,), (5,)], 1, '0.01', '0.01')
        tree = completions(design)
        self.assertEqual(tree.count, 0)
        with self.assertRaises(ValueError):
            tree.draw(Random(3))
        with self.assertRaises(TimeoutError):
            design.reject(Random(3), max_trials=10)

    def test_singleton_and_scalar_design(self):
        rows = [(-4,), (-1,), (5,)]
        design = Design(rows, 1, Fraction(1, 14), Fraction(1, 14))
        tree = completions(design)
        self.assertEqual(tree.count, 1)
        self.assertEqual(tree.draw(Random(7)), (1,))
        self.assertEqual(design.reject(Random(7))[0], (1,))
        for rank in (-1, 1):
            with self.assertRaises(IndexError):
                tree.unrank(rank)
        pair = completions(Design(rows, 1, '1.25', '1.25'))
        self.assertEqual({pair.unrank(i) for i in range(pair.count)}, {(0,), (1,)})

    def test_large_integer_count(self):
        tree = completions(Design([(0,)]*30 + [(1,)]*30, 30, 59, 59))
        self.assertEqual(tree.count, comb(60, 30))
        self.assertEqual(tree.unrank(0), tuple(range(30, 60)))
        self.assertEqual(tree.unrank(tree.count-1), tuple(range(30)))

    def test_input_domain(self):
        for rows, m in [(ROWS, 0), (ROWS, len(ROWS)), ([(1,), (1,)], 1),
                        ([(1, 2), (2, 4), (3, 6)], 1), ([(0,), (0, 1)], 1)]:
            with self.assertRaises(ValueError):
                Design(rows, m, X, Y)
