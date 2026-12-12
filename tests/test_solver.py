import unittest
from fractions import Fraction as Q

from experiments.solver.certificate import certify
from experiments.solver.report import lower_bounds
from experiments.solver.search import solve


class SolverTest(unittest.TestCase):
    def test_joint(self):
        result = solve(.01, .18)
        self.assertEqual(result.status, "joint")
        point = result.point
        left, right, low, high = certify()
        self.assertTrue(left < point.z < right)
        self.assertTrue(low < point.loss < high)
        self.assertLess(high-low, Q("1e-11"))
        self.assertAlmostEqual(point.f, .01, places=14)
        self.assertAlmostEqual(point.worst, .18, places=13)
        self.assertAlmostEqual(point.loss, .423990376229, places=11)

    def test_endpoints(self):
        self.assertEqual(solve(.01, .5).status, "Y")
        from experiments.transport.contour import trace
        ball = trace([2.4], method="direct").points[0]
        self.assertEqual(solve(.01, ball.worst).status, "X")
        self.assertEqual(solve(.01, .1).status, "infeasible")

    def test_failure(self):
        self.assertEqual(solve(.01, .18, maxiter=1).status, "unresolved")
        with self.assertRaises(ValueError):
            solve(0, .18)

    def test_dual(self):
        common, directional = [bound for _, _, bound in lower_bounds()]
        self.assertTrue(Q(".34633") < common < Q(".34634"))
        self.assertTrue(Q(".40695") < directional < Q(".40696"))
