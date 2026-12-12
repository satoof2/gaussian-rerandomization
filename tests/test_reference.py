import unittest

from mpmath import mp

from experiments.reference.check import CASES, errors, pilot_values
from experiments.reference.integral import integrate


class ReferenceTest(unittest.TestCase):
    def test_precision_and_pilot(self):
        with mp.workdps(50):
            for name, args in CASES.items():
                with self.subTest(name=name):
                    ref = integrate(*args, 50, 32)
                    low = integrate(*args, 30, 16)
                    self.assertLess(max(errors(low, ref)), mp.mpf("1e-25"))
                    if name == "pilot":
                        f, *_, loss, worst = ref
                        self.assertAlmostEqual(f, mp.mpf("0.01"), delta=1e-14)
                        self.assertAlmostEqual(loss, 0.437564, delta=5e-7)
                        self.assertAlmostEqual(worst, 0.168944, delta=5e-7)
                    if name in ("pilot", "left", "right", "small"):
                        for err, value in zip(errors(pilot_values(*args), ref), ref):
                            self.assertLess(err, mp.mpf("1e-24") + 1e-10 * abs(value))

    def test_chi_square(self):
        with mp.workdps(40):
            f = mp.gammainc(3, 0, mp.mpf("0.5"), regularized=True)
            m = 2 * mp.gammainc(4, 0, mp.mpf("0.5"), regularized=True)
            for name in ("isotropic", "X only"):
                expected = (f, m, m, m, 3*m/f, m/(2*f))
                self.assertLess(max(errors(integrate(*CASES[name]), expected)), 1e-25)

    def test_y_only(self):
        # Differentiate the hypoexponential CDF with respect to log scale.
        with mp.workdps(40):
            weights, _, y = CASES["Y only"]
            lam = list(map(mp.mpf, weights))

            def cdf(ws):
                return 1 - sum(mp.exp(-mp.mpf(y)/(2*w)) *
                               mp.fprod(w/(w-v) for v in ws if v != w) for w in ws)

            f = cdf(lam)
            moments = []
            for i, w in enumerate(lam):
                grad = mp.diff(lambda t: cdf(lam[:i]+[t]+lam[i+1:]), w)
                moments.append(2 * (f + w*grad))
            expected = (f, *moments, mp.fdot(lam, moments)/f, max(moments)/(2*f))
            self.assertLess(max(errors(integrate(*CASES["Y only"]), expected)), 1e-25)
