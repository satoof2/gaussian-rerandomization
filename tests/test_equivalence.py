"""Compare acceptance regions at common p in whitened coordinates."""
import unittest
from fractions import Fraction
from itertools import combinations

from mpmath import mp

from experiments.floor_check.check import calibrate


def normalize(weights):
    return tuple(Fraction(w, weights[-1]) for w in weights)


def matched_weights(lam, c):
    a, h = lam[0], lam[-1]
    rho = a * Fraction(h-c, c-a)
    b = h * Fraction(c-a, h-c)
    return ([max(x, c) for x in lam],
            [x/(x+rho) for x in lam],
            [x+b for x in lam])


def compact_weights(lam, s):
    # s = parameter / (1 + parameter), with s=1 the rescaled limit.
    return ([x/((1-s)*x+s) for x in lam], [(1-s)*x+s for x in lam])


class EquivalenceTest(unittest.TestCase):
    def test_two_groups(self):
        for a, c, h in combinations(range(1, 11), 3):
            floor, ridge, weighted = matched_weights([a, h], c)
            for weights in (ridge, weighted):
                self.assertEqual(normalize(weights), normalize(floor))
                scale = weights[-1]/h
                # Original coordinates divide each coefficient by its eigenvalue.
                self.assertEqual([w/x for w, x in zip(weights, (a, h))],
                                 [scale*Fraction(c, a), scale])

    def test_middle_groups(self):
        # Matching both extremes leaves no freedom at any intermediate eigenvalue.
        for k in (3, 4, 5):
            for lam in combinations(range(1, 8), k):
                for j in range(2*lam[0]+1, 2*lam[-1]):
                    c = Fraction(j, 2)
                    floor, ridge, weighted = map(normalize, matched_weights(lam, c))
                    for w in (ridge, weighted):
                        self.assertEqual(w[0], floor[0])
                        self.assertTrue(all(u > v for u, v in zip(w[1:-1], floor[1:-1])))
                    for s in (Fraction(0), Fraction(1)):
                        for weights in compact_weights(lam, s):
                            self.assertNotEqual(normalize(weights), floor)

    def test_endpoints_and_isotropic(self):
        for lam in ([3], [2, 5], [1, 3, 7]):
            euclidean = normalize([max(x, lam[0]) for x in lam])
            ball = normalize([max(x, lam[-1]) for x in lam])
            self.assertEqual(euclidean, normalize(lam))
            self.assertEqual(ball, (1,)*len(lam))
            for j in range(11):
                ridge, weighted = map(normalize, compact_weights(lam, Fraction(j, 10)))
                self.assertEqual(ridge == ball, j == 0 or len(lam) == 1)
                self.assertEqual(weighted == euclidean, j == 0 or len(lam) == 1)
                self.assertEqual(ridge == euclidean, j == 10 or len(lam) == 1)
                self.assertEqual(weighted == ball, j == 10 or len(lam) == 1)

    def test_joint_boundary(self):
        # x=1, y=z. On the extreme eigenspace plane the inverse squared
        # radius of a sign-invariant ellipsoid is affine in the high-axis share.
        a, h = 1, 5
        for j in range(1, 13):
            z = Fraction(j, 2)
            low = max(1, a/z)
            high = max(1, h/z)
            mid = max(1, (a+h)/(2*z))
            self.assertEqual(2*mid == low+high, z <= a or z >= h)
            if a < z < h:
                self.assertLess(2*mid, low+high)

    def test_independent_thresholds(self):
        lam = [2, 7]
        with mp.workdps(55):
            for c in (3, 5, 6):
                for p in map(mp.mpf, (".01", ".5")):
                    results = []
                    for raw in matched_weights(lam, c):
                        weights = [mp.mpf(x.numerator)/x.denominator for x in raw]
                        t, f, v = calibrate(weights, p, mp.mpf("1e-45"))
                        self.assertLess(abs(f-p), mp.mpf("1e-40"))
                        results.append((t/weights[-1], f, *v, max(v), 2*mp.fdot(lam, v)))
                    for result in results[1:]:
                        for actual, expected in zip(result, results[0], strict=True):
                            self.assertLess(abs(actual-expected), mp.mpf("1e-40"))
