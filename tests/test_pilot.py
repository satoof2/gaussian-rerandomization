"""Regression test using the pilot solver. Independent checks belong to reference."""
import io
import unittest
from contextlib import redirect_stdout

import numpy as np

from experiments.pilot.pilot import calibrate


class PilotTest(unittest.TestCase):
    def test_feasible_example(self):
        lam = np.array([0.1, 0.5, 2.4])
        counts = np.array([2, 2, 2])
        with redirect_stdout(io.StringIO()):
            y, state = calibrate(lam, counts)
        self.assertAlmostEqual(y, 0.72483371297, places=8)
        self.assertAlmostEqual(state[0], 0.01, places=10)
        v = 1 - 2 * (state[1:4] + lam * state[4:7]) / (counts * state[0])
        self.assertAlmostEqual((counts * lam) @ v, 0.43756407, places=7)
        self.assertAlmostEqual(v.max(), 0.16894441, places=7)
        self.assertLessEqual(v.max(), 0.18)
