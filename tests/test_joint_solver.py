import unittest
from unittest.mock import patch

import numpy as np
from scipy.special import gammainc, gammaincinv

from experiments.joint_solver.search import solve
from experiments.solver.certificate import certify
from experiments.transport.quadrature import Model, Ray

LAM = (.1, .5, 2.4)
BASE = (2, 2, 2)
SINGULAR = (1, 2, 1)


class JointSolverTest(unittest.TestCase):
    def test_reference_interval(self):
        result = solve(LAM, BASE, .01, .18)
        self.assertEqual((result.method, result.status), ("bisection", "joint"))
        self.assertEqual(result.optimality, "numerical")
        self.assertFalse(result.pending)
        left, right, low, high = certify()
        self.assertTrue(left < result.z_interval[0] < result.point.z < right)
        self.assertTrue(low < result.loss_interval[0] < result.point.loss < high)
        self.assertLessEqual(result.point.worst, .18)
        self.assertAlmostEqual(result.point.f, .01, places=14)
        self.assertEqual(len(result.points), result.splits+2)
        self.assertGreater(result.cdf_calls, len(result.points))
        self.assertEqual(result.moment_calls, 0)

    def test_endpoints(self):
        m = gammainc(4, gammaincinv(3, .01))/.01
        ball = solve(LAM, BASE, .01, m)
        self.assertEqual(ball.status, "X")
        np.testing.assert_array_equal(ball.point.v, [m]*3)
        self.assertEqual(solve(LAM, BASE, .01, .5).status, "Y")
        iso = solve([2], [6], .01, .5)
        self.assertEqual(iso.status, "isotropic")
        self.assertAlmostEqual(iso.point.loss, 12*m)
        bad = solve(LAM, BASE, .01, .05)
        self.assertEqual(bad.status, "infeasible")
        self.assertFalse(bad.candidate_feasible)
        self.assertFalse(bad.pending)
        near = solve(LAM, BASE, .01, np.nextafter(m, 0))
        self.assertEqual(near.status, "unresolved")
        self.assertEqual(near.pending[0].state, "roundoff")

    def test_two_blocks(self):
        result = solve((.1, 2.4), (2, 4), .01, .18)
        self.assertEqual(result.method, "bisection")
        self.assertEqual(result.status, "joint")
        self.assertAlmostEqual(result.point.worst, .18, delta=1e-11)
        self.assertLessEqual(result.point.worst, .18)
        self.assertEqual(result.point.worst, result.point.v[0])
        short = solve((.1, 2.4), (2, 4), .01, .18, max_splits=1)
        self.assertEqual(short.reason, "budget")
        self.assertTrue(short.candidate_feasible)
        self.assertEqual(short.optimality, "unresolved")
        self.assertTrue(short.z_interval[0] < result.point.z <= short.z_interval[1])

    def test_singular_knot(self):
        result = solve(LAM, SINGULAR, .01, .07, z_tol=1e-5)
        self.assertEqual(result.method, "rectangles")
        self.assertEqual(result.status, "unresolved")
        self.assertTrue(result.candidate_feasible)
        self.assertLessEqual(result.point.worst, .07)
        self.assertAlmostEqual(result.point.z, .63152, delta=1e-5)
        self.assertAlmostEqual(result.point.f, .01, places=13)
        self.assertEqual(result.z_interval, (result.pending[0].left, result.point.z))
        self.assertTrue(all(i.right-i.left <= 1e-5 for i in result.pending))
        self.assertTrue(all(i.right <= result.point.z for i in result.pending))
        self.assertEqual(len(result.points), result.splits+len(LAM))
        self.assertTrue(any(i.state == "excluded" for i in result.intervals))
        self.assertEqual({pt.z for pt in result.points[:3]}, set(LAM))
        self.assertTrue(all(pt.state is None for pt in result.points))
        for i, j in zip(result.intervals, result.intervals[1:]):
            self.assertEqual(i.right, j.left)
        self.assertFalse(any(i.left < .5 < i.right for i in result.intervals))

    def test_unseen_contact_and_fixed_denominator(self):
        # Neither endpoint of sector 1 passes. Its lower bound still allows
        # a contact, so absence of a sign change cannot discard this sector.
        result = solve(LAM, SINGULAR, .01, .07, max_splits=0)
        self.assertEqual(result.reason, "budget")
        self.assertEqual(len(result.pending), 2)
        self.assertEqual(result.moment_calls, 4)
        interval = result.pending[0]
        _, left, right = result.points
        self.assertGreater(min(left.worst, right.worst), .07)
        self.assertLess(interval.lower, .07)
        m = Model(LAM, SINGULAR)
        for x, y, bound in [(right.x, left.y, interval.lower), (left.x, right.y, interval.upper)]:
            f, v, _ = Ray(m, y/x).evaluate(x)
            self.assertNotAlmostEqual(f, m.p)
            self.assertAlmostEqual(bound, f*v[0]/m.p, places=13)
        other = solve(LAM, SINGULAR, .01, .15, max_splits=0)
        self.assertEqual(other.intervals[-1].state, "feasible")
        self.assertEqual(other.point.z, .5)
        self.assertEqual(other.optimality, "unresolved")

    def test_close_eigenvalues(self):
        # As the two lowest eigenvalues coalesce, their block ratios agree.
        lam = (1., 1.+1e-10, 2.)
        result = solve(lam, SINGULAR, .01, .054, max_splits=0)
        self.assertEqual(result.reason, "budget")
        self.assertEqual(result.intervals[0].right, lam[1])
        merged = solve((1., 2.), (3, 1), .01, .1).point
        for pt in result.points[1:]:
            self.assertAlmostEqual(pt.y, merged.y, delta=1e-9)
            np.testing.assert_allclose(pt.v, merged.v[[0, 0, 1]], atol=1e-10, rtol=0)

    def test_four_blocks_and_integration_failure(self):
        lam = (.1, .4, .9, 2.)
        result = solve(lam, (1, 1, 1, 1), .01, .1, max_splits=1)
        self.assertEqual(result.method, "rectangles")
        self.assertEqual({pt.z for pt in result.points[:4]}, set(lam))
        self.assertEqual(result.splits, 1)
        with patch("experiments.joint_solver.search.Ray", side_effect=ArithmeticError("quadrature")):
            failure = solve(LAM, SINGULAR, .01, .1)
        self.assertTrue(failure.candidate_feasible)
        self.assertEqual(failure.status, "unresolved")
        self.assertEqual(failure.reason, "quadrature")
        self.assertEqual(failure.pending[0].right, failure.point.z)

    def test_invalid(self):
        for kw in (dict(z_tol=0), dict(max_splits=-1), dict(max_splits=.5)):
            with self.assertRaises(ValueError):
                solve(LAM, BASE, .01, .18, **kw)
        for lam in ((.1, .1, 1.), (1., .5, 2.), (0., .1, 1.)):
            with self.assertRaises(ValueError):
                solve(lam, BASE, .01, .18)
