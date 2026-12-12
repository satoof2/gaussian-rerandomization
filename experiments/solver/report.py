"""Reproduce the certified joint benchmark without fitting to the saved CSV."""
import csv
from fractions import Fraction as Q
from pathlib import Path

from mpmath import mp

from experiments.floor_check.check import calibrate, cdf_bounds, solve as floor_solve
from experiments.reference.integral import WEIGHTS, integrate
from experiments.transport.contour import trace
from .certificate import certify, p, tau
from .search import solve


def lower_bounds():
    """Choose multipliers numerically, then bound the dual by rational arithmetic."""
    lam = list(map(Q, WEIGHTS))
    with mp.workdps(40):
        def common(c):
            weights = [mp.mpf(w)+c for w in WEIGHTS]
            return calibrate(weights, mp.mpf(".01"), mp.mpf("1e-32"))
        # Stationarity of the common-multiplier dual.
        c = mp.findroot(lambda x: sum(common(x)[2])-mp.mpf(".54"), (0, ".1"))
        floor = floor_solve("base", ".01", ".18", 40)[0]
        for name, value, threshold in [
            ("common", str(c), str(common(c)[0])),
            ("directional", floor["c"], floor["t"]),
        ]:
            multiplier, t = Q(value), Q(threshold)
            w = [x+multiplier if name == "common" else max(x, multiplier) for x in lam]
            if any(y < x for x, y in zip(lam, w)):
                raise ArithmeticError("negative multiplier")
            mass_hi = cdf_bounds(t, w, 50)[1]
            moment_lo = sum(2*y*cdf_bounds(t, w+[y], 50)[0] for y in w)
            dual = t+(moment_lo-t*mass_hi)/p-2*tau*sum(y-x for x, y in zip(lam, w))
            yield name, multiplier, dual


def independent(z):
    with mp.workdps(35):
        def evaluate(x):
            return integrate(WEIGHTS, x, z*x, 35, 20)
        x = mp.findroot(lambda t: evaluate(t)[0]-mp.mpf(".01"), (1, 2))
        return x, *evaluate(x)[-2:]


def rounded_down(value):
    scale = 10**14
    return f"{int(value*scale)//scale}.{(value*scale//1)%scale:014d}"


def main():
    for cap in (.1, .11, .18, .5):
        result = solve(.01, cap)
        print(f"tau {cap} {result.status} {result.reason}".rstrip())
    joint = solve(.01, .18).point
    print("numerical z x y F L V V-tau independent_dx independent_dL independent_dV")
    for pt in trace([.1, .5, joint.z, 2.4], method="direct").points:
        ref = independent(mp.mpf(float(pt.z)))
        print(*(float(v) for v in (pt.z, pt.x, pt.y, pt.f, pt.loss, pt.worst, pt.worst-.18)),
              *(float(a)-b for a, b in zip(ref, (pt.x, pt.loss, pt.worst))))
    left, right, low, high = certify()
    print("certified z", rounded_down(left), rounded_down(right))
    print("certified L", rounded_down(low), rounded_down(high+Q(1,10**14)))
    for name, multiplier, dual in lower_bounds():
        print(name, "c", float(multiplier), "certified lower", rounded_down(dual),
              "numerical gap", float(joint.loss-dual))
    path = Path(__file__).parents[1]/"benchmark"/"candidates.csv"
    with path.open() as f:
        saved = {row["rule"]: row for row in csv.DictReader(f)}
    row = saved["joint"]
    print("saved joint max abs difference", max(abs(v-float(row[k])) for k, v in
          zip(("x","threshold","F","L","V"), (joint.x,joint.y,joint.f,joint.loss,joint.worst))))
    pilot = float(saved["pilot"]["L"])
    print("pilot improvement", pilot-joint.loss, "fraction", 1-joint.loss/pilot)


if __name__ == "__main__":
    main()
