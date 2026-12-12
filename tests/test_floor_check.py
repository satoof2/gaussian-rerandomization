import csv
import unittest
from fractions import Fraction
from pathlib import Path

from mpmath import mp

from experiments.floor_check.check import BASE, cdf, components, rows, verify

EXPERIMENTS = Path(__file__).resolve().parents[1] / "experiments"


def read_csv(path):
    with path.open(newline="") as stream:
        return list(csv.DictReader(stream))


class FloorCheckTest(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.results = list(rows())

    def test_saved(self):
        saved = read_csv(EXPERIMENTS / "floor_check/results.csv")
        self.assertEqual(saved, [{k: str(v) for k, v in r.items()} for r in self.results])

    def test_boundary(self):
        benchmark = next(r for r in read_csv(EXPERIMENTS / "benchmark/candidates.csv")
                         if r["rule"] == "floor")
        for r in self.results:
            if r["kind"] != "boundary":
                continue
            tol = Fraction(r["tol"])
            self.assertEqual(r["status"], "pending")
            for key in ("F_minus_p", "V_minus_tau", "gap"):
                self.assertLess(abs(Fraction(r[key])), tol)
            if r["case"] == "base":
                for key in ("c", "t", "v1", "v2", "v3", "L", "V"):
                    target = benchmark["threshold" if key == "t" else key]
                    self.assertLess(abs(Fraction(r[key])-Fraction(target)), Fraction("1e-13"))
            else:
                self.assertEqual(r["case"], "other_p")
                self.assertEqual(r["v1"], r["v2"])

    def test_certificates(self):
        for r in self.results:
            if r["kind"] == "interior":
                self.assertEqual(r["status"], "feasible")
                self.assertLess(Fraction(r["V_minus_tau"]), -100*Fraction(r["tol"]))
                self.assertGreater(Fraction(r["gap"]), 100*Fraction(r["tol"]))
            elif r["kind"] == "ball":
                self.assertEqual(r["status"], "infeasible")
                self.assertGreater(float(r["V"]), .1065)
            elif r["kind"] == "unfloored":
                self.assertEqual(r["status"], "feasible")
                self.assertEqual(r["L"], r["B"])
        with self.assertRaises(ArithmeticError):
            verify(dict(self.results[0], t="0.74"), BASE, 30)

    def test_repeated_scales(self):
        with mp.workdps(45):
            for n in (3, 4):
                expected = mp.gammainc(n, 0, mp.mpf("0.4"), regularized=True)
                actual = cdf(mp.mpf("0.8"), components([mp.one]*n))
                self.assertLess(abs(actual-expected), mp.mpf("1e-42"))
            # Convolve Gamma(2, 1) and Gamma(2, 4) directly.
            expected = mp.quad(lambda x: x*mp.exp(-x)*mp.gammainc(2, 0, (1-x)/4), [0, 1])
            actual = cdf(mp.one, components(list(map(mp.mpf, [".5", ".5", "2", "2"]))))
            self.assertLess(abs(actual-expected), mp.mpf("1e-42"))
