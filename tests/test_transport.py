import unittest
from unittest.mock import patch

import numpy as np
from scipy.stats import chi2

from experiments.reference.integral import X, Y, integrate
from experiments.transport.benchmark import PILOT, Reference, audit
from experiments.transport.contour import trace
from experiments.transport.quadrature import Model, Ray


class TransportTest(unittest.TestCase):
    def test_pilot(self):
        run = trace(PILOT)
        self.assertEqual(run.counts["seeds"], 1)
        self.assertEqual(run.counts["fallback"], 0)
        self.assertAlmostEqual(run.points[0].x, float(X), delta=1e-12)
        self.assertAlmostEqual(run.points[0].y, float(Y), delta=1e-12)
        self.assertEqual(len(run.points), 21)
        errors, failed = audit(run.points)
        self.assertEqual(failed, 0)
        self.assertLess(errors[0], 1e-12)
        self.assertLess(max(errors[1:]), 1e-10)

    def test_both_directions_and_guard(self):
        zs = [.1, .100001, .15, .3, .499999, .5, .500001, .7, 1.2, 2.399999, 2.4]
        for grid in (zs, zs[::-1]):
            run = trace(grid)
            self.assertEqual(run.counts["seeds"], 2)
            self.assertIn("restart", run.times)
            self.assertEqual(run.counts["guard"], 5)
            self.assertEqual(run.counts["fallback"], 0)
            self.assertEqual([pt.z for pt in run.points], grid)
            self.assertEqual(audit(run.points)[1], 0)
            for pt in run.points:
                if pt.z in (.15, .3, .7, 1.2):
                    self.assertEqual(pt.state.shape, (9,))
                else:
                    self.assertIsNone(pt.state)
                self.assertEqual(pt.y, pt.z*pt.x)
        # No explicit knot in the grid. It must still be two separate IVPs.
        self.assertEqual(trace([.2, .3, .8, 1.1]).counts["seeds"], 2)

    def test_analytic_endpoints(self):
        low, left, right, high = trace([.05, .1, 2.4, 3.]).points
        self.assertAlmostEqual(low.y, left.y, delta=1e-12)
        self.assertAlmostEqual(left.y, .4817016390476, delta=1e-12)
        self.assertEqual(right.x, high.x)
        self.assertAlmostEqual(right.worst, chi2.cdf(right.x, 8)/.01, delta=1e-13)
        iso = trace([.5, 1., 2.], [1.], [6], p=.1)
        for pt in iso.points:
            self.assertEqual(pt.source, "single")
            self.assertAlmostEqual(min(pt.x, pt.y), chi2.ppf(.1, 6), delta=1e-13)
            self.assertAlmostEqual(pt.loss, 6*pt.worst, delta=1e-13)

    def test_close_eigenvalues(self):
        # The narrow interval has no safe seed, the next sector does.
        lam = (1., 1.+1e-10, 2.)
        grid = [1., 1.+5e-11, lam[1], 1.1, 1.5, 2.]
        run = trace(grid, lam)
        self.assertEqual(run.points[1].source, "guard")
        self.assertEqual(run.counts["seeds"], 1)
        self.assertEqual(run.counts["fallback"], 0)
        for pt in run.points[1:4]:
            f, *_, loss, worst = integrate(tuple(map(str, lam)), str(pt.x), str(pt.y))
            np.testing.assert_allclose([float(f), float(loss), float(worst)],
                                       [.01, pt.loss, pt.worst], atol=1e-10, rtol=0)
        # A less narrow sector can still be integrated.
        run = trace([.10000001, .10000004, .10000009, .2, 1.2], [.1, .1000001, 2.4])
        self.assertEqual(run.counts["seeds"], 2)
        self.assertTrue(all(pt.source == "hgm" for pt in run.points))

    def test_singular_direction_densities(self):
        # M2 is infinite at z=1. No initial state is requested there.
        zs = [.6, .8, 1-1e-6, 1., 1+1e-6, 1.1, 1.4]
        run = trace(zs, [.5, 1., 1.5], [1, 2, 1])
        self.assertEqual(run.counts["seeds"], 2)
        self.assertEqual(run.counts["fallback"], 0)
        self.assertEqual(run.points[3].source, "guard")
        self.assertLess(abs(run.points[2].x-run.points[4].x), 1e-6)
        for pt in run.points:
            self.assertLess(abs(pt.f-.01), 1e-10)
        # A square-root singularity just beyond a split must be resolved.
        pair = trace([1., 1+1e-12, 1.5, 2-1e-12, 2.], [1., 2.], [1, 1])
        self.assertAlmostEqual(pair.points[-2].x, pair.points[-1].x, delta=1e-11)
        self.assertAlmostEqual(pair.points[1].y, pair.points[0].y, delta=1e-11)

    def test_interpolation_and_fallback(self):
        grid = [.2, .3, .6, 1.2]
        run = trace(grid, method="interpolate")
        self.assertEqual(run.counts["nodes"], 50)
        self.assertEqual(run.counts["fallback"], 0)
        self.assertEqual(audit(run.points)[1], 0)
        coarse = trace(grid, method="interpolate", degree=2)
        self.assertGreater(coarse.counts["fallback"], 0)
        self.assertEqual(audit(coarse.points)[1], 0)
        with patch("experiments.transport.contour.solve_ivp", side_effect=RuntimeError("ODE")):
            recovered = trace(grid)
        self.assertTrue(all(pt.reason == "ODE" for pt in recovered.points))
        self.assertEqual(audit(recovered.points)[1], 0)

    def test_constant_state_probability_is_insufficient(self):
        # Perturb both the threshold and a moment, leaving the F component at p.
        pt, other = trace([.7, .8]).points
        bad = [(pt.x*1.01, pt.v, pt.state), (other.x, other.v*1.01, other.state)]
        with patch("experiments.transport.contour._transport", return_value=bad):
            run = trace([.7, .8])
        self.assertEqual(len(run.rejected), 2)
        self.assertEqual(run.counts["fallback"], 2)
        self.assertEqual(audit(run.points)[1], 0)

    def test_independent_integrals(self):
        # Check the rescaled reference implementation and the HGM seed separately.
        from hgm.moment_system import initial
        m = Model([.1, .5, 2.4], [2, 2, 2])
        x, y = float(X), float(Y)
        ray = Ray(m, y/x)
        np.testing.assert_allclose(ray.initial(x), initial(x, y, m.lam, m.n),
                                   atol=1e-12, rtol=0)
        np.testing.assert_allclose(Reference(y/x).evaluate(x)[:3],
                                   [.01, .43756407019260745, .16894440823410322],
                                   atol=1e-13, rtol=0)

    def test_warm_and_fixed_nodes(self):
        grid = [.1, .13, .38, .5, .71, 1.7, 2.4]
        for zs in (grid, grid[::-1]):
            for method in ("warm", "reuse"):
                with self.subTest(method=method, first=zs[0]):
                    run = trace(zs, method=method)
                    self.assertEqual(run.counts[method], 4)
                    self.assertEqual(run.counts["fallback"], 0)
                    self.assertEqual(audit(run.points)[1], 0)

    def test_stop_and_restart_distances(self):
        grid = [.75, 1-1e-6, 1., 1+1e-6, 1.25]
        for counts in ([2, 2, 2], [1, 2, 1]):
            run = trace(grid, [.5, 1., 1.5], counts, guard=0)
            self.assertEqual(run.counts["seeds"], 2)
            self.assertEqual(run.points[2].source, "guard")
            self.assertEqual(run.counts["guard"], 1)
            self.assertTrue(all(abs(pt.f-.01) < 1e-10 for pt in run.points))

    def test_bad_inputs(self):
        for grid in ([], [0], [np.nan], [1., 1.], [1., 2., 1.]):
            with self.assertRaises(ValueError):
                trace(grid)
        for kw in (dict(p=1), dict(counts=[1, 0, 1]), dict(lam=[1, 1, 2])):
            with self.assertRaises(ValueError):
                trace([.5], **kw)
