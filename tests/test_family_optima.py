import json
from fractions import Fraction as Q

import unittest

from experiments.family_optima.run import (
    BASE, CONTROL, ROOT, TARGET, TAU, certify, weights,
)


def interval(row, key):
    lo, hi = map(Q, row[key])
    assert lo <= hi
    return lo, hi


def check_certificate(case, lam, method):
    row = certify(method, lam)
    assert row == json.loads((ROOT/"bounds.json").read_text())[case][method]
    assert row["status"] == "certified"
    assert weights(method, Q(0), lam) == lam
    assert weights(method, Q(1), lam) == (1,)*len(lam)
    left, right = row["violating"], row["feasible"]
    assert 0 < Q(left["u"]) < Q(right["u"]) < 1
    assert interval(left, "V")[0] > TAU > interval(right, "V")[1]
    for key in ("u", "L", "relative"):
        lo, hi = interval(row, key)
        assert hi-lo < TARGET
    if case == "base":
        assert interval(row["fixed"], "V")[1] < TAU
        assert interval(row, "improvement")[0] > 0
        for key in ("relative", "fixed_relative"):
            assert {round(x*10000) for x in interval(row, key)} == {
                432 if method == "sum" else 1888}
    else:
        assert interval(row, "relative") == (0, 0)


class TestFamilyOptima(unittest.TestCase):
    def test_certificates(self):
        for case, lam in (("base", BASE), ("control", CONTROL)):
            for method in ("sum", "ridge"):
                with self.subTest(case=case, method=method):
                    check_certificate(case, lam, method)

    def test_control_agreement(self):
        rows = json.loads((ROOT/"bounds.json").read_text())["control"]
        def ratio(method, u):
            a, b = weights(method, Q(u), CONTROL)
            return a/b
        for key in ("L", "ratio"):
            intervals = [interval(row, key) if key == "L" else
                         tuple(ratio(method, row[k]["u"]) for k in ("violating", "feasible"))
                         for method, row in rows.items()]
            assert max(a for a, _ in intervals) <= min(b for _, b in intervals)


    def test_budget_retains_bracket(self):
        row = certify("sum", BASE, steps=0)
        assert row["status"] == "pending: iteration budget"
        assert interval(row, "u") == (0, 1)
