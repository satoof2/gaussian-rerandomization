"""Run from the project root with python -m experiments.reference.check."""
import numpy as np
from hgm.moment_system import initial
from mpmath import mp

from .integral import WEIGHTS, X, Y, integrate

CASES = {
    "pilot": (WEIGHTS, X, Y),
    "isotropic": (("1",)*3, "2", "1"),
    "Y only": (WEIGHTS, "1", "0.09"),
    "X only": (WEIGHTS, "1", "2.5"),
    "left": (WEIGHTS, "1", "0.499999"),
    "right": (WEIGHTS, "1", "0.500001"),
    "small": (WEIGHTS, "0.001", "0.0006"),
}


def pilot_values(weights, x, y):
    lam = np.array(weights, dtype=float)
    state = initial(float(x), float(y), lam, np.full(3, 2))
    f = state[0]
    moments = 2 * (f - state[1:4] - lam * state[4:7])
    return f, *moments, lam @ moments / f, max(moments)/(2*f)


def errors(values, ref):
    return [abs(mp.mpf(v)-r) for v, r in zip(values, ref, strict=True)]


if __name__ == "__main__":
    with mp.workdps(50):
        print("python -m experiments.reference.check")
        print("F M1 M2 M3 L V | absolute errors | multiplicities 2 2 2")
        for name, args in CASES.items():
            print("\n", name, "weights x y", *args)
            ref = integrate(*args, 50, 32)
            print("50 digits n=32", mp.nstr(ref, 30))
            print("30 digits n=16 error", mp.nstr(errors(integrate(*args, 30, 16), ref), 5))
            try:
                print("HGM error", mp.nstr(errors(pilot_values(*args), ref), 6))
            except ValueError as exc:
                print("HGM unavailable", exc)
