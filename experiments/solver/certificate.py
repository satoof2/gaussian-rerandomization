from fractions import Fraction as Q
from math import factorial

a, b, c = map(Q, ("0.1", "0.5", "2.4"))
p, tau = Q("0.01"), Q("0.18")

def tetra(w, D, B, moment, degree):
    coef = [Q(1)] + [Q(0)] * degree
    for value in w + [w[0]] * moment:
        for j in range(1, degree + 1):
            coef[j] += value * coef[j-1]
    return D * B**moment / 8 * sum(
        v / ((-2)**j * factorial(3 + moment + j))
        for j, v in enumerate(coef))

def bound(z, x, quantity, degree):
    """Integrate positive weights over the clipped simplex."""
    if not b < z < c or x <= 0:
        raise ValueError("upper sector required")
    u, v, t = (c-z)/(c-a), (c-z)/(c-b), z/c
    whole, cap = [x,x,x,0], [x,x,x,x*t]
    D = x**3*u*v*(1-t)
    if quantity == "F":
        return tetra(whole, x**3, 1, 0, degree) - tetra(cap, D, 1, 0, degree)
    if quantity == "G1":
        return tetra(whole, x**3, x, 1, degree) - tetra(cap, D, x*u, 1, degree)
    # Y values at the three cap vertices with X=x are cx,zx,zx.
    # The remaining vertex has X=xt and Y=zx.
    return (tetra(whole, x**3, x*(a+b+c), 1, degree)
            - tetra(cap, D, x*(c+2*z), 1, degree)
            - tetra(cap[::-1], D, x*z, 1, degree))


def certify():
    left, right = Q("0.57705602121"), Q("0.57705602123")
    losses = []
    for z, lo, hi in [(left, Q("1.187624239060"), Q("1.187624239061")),
                      (right, Q("1.187624239041"), Q("1.187624239042"))]:
        if not bound(z, lo, "F", 18) < p < bound(z, hi, "F", 19):
            raise ArithmeticError("quantile enclosure failed")
        if z == left:
            if bound(z, lo, "G1", 19) <= 2*p*tau:
                raise ArithmeticError("left sign unresolved")
            losses.append(bound(z, lo, "Y", 19)/p)
        else:
            if bound(z, hi, "G1", 18) >= 2*p*tau:
                raise ArithmeticError("right sign unresolved")
            losses.append(bound(z, hi, "Y", 18)/p)
    return left, right, *losses
