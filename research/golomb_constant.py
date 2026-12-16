#!/usr/bin/env python3
"""Exact rational integration for Golomb.md. Python 3.9+, standard library.

The three rational coverage integrals are exact. The displayed coefficients
after multiplication by 3/pi^2 are decimal approximations. The final strict
lower bound is verified separately with an upper rational bound for pi.
"""

from fractions import Fraction as F
from math import lcm, pi


def quadrature(n):
    """Integrate polynomials of degree <= n on [0,1] using nodes i/n.

    Integrate the Lagrange basis polynomials and then independently check
    every moment through degree n. Return integer weights and a denominator.
    """
    weights = []
    for i in range(n + 1):
        coeffs = [1]
        divisor = 1
        for j in range(n + 1):
            if j == i:
                continue
            # Multiply by (n*x - j)/(i - j).
            coeffs = [n*a - j*b for a, b in zip([0]+coeffs, coeffs+[0])]
            divisor *= i - j
        weights.append(sum(F(a, (k+1)*divisor) for k, a in enumerate(coeffs)))
    for k in range(n + 1):
        assert sum(w*F(i, n)**k for i, w in enumerate(weights)) == F(1, k+1)
    den = lcm(*(w.denominator for w in weights))
    return [int(w*den) for w in weights], den


def miss(x, y, t, d):
    """Integer d^4 times the miss probability at (x/d,y/d), scale t."""
    r = max(d - t*x, 0)
    s = max(d - t*y, 0)
    u = min(r, d-r)
    v = min(s, d-s)
    w = max(0, u+v-d//2)
    area = 2*r*s - max(0, 2*r-d)*max(0, 2*s-d)
    result = (d*d-area)**2 - 4*(u*v)**2 + (4*d//3)*w**3
    assert 0 <= result <= d**4
    return result


def coverage():
    """Return the square integrals using scales 1, 1..2 and 1..3."""
    # All affine break lines lie on the 12-by-12 grid or on its diagonals.
    # Each small square splits into four triangles of determinant 1/288.
    # Vertices below are integers in units of 1/24.
    n = 13
    weights, den = quadrature(n)
    d = 24*n*n
    assert d % 6 == 0
    sums = [0, 0, 0]
    for a in range(1, 24, 2):
        for b in range(1, 24, 2):
            corners = [(a-1,b-1), (a+1,b-1), (a+1,b+1), (a-1,b+1)]
            for (bx,by), (cx,cy) in zip(corners, corners[1:]+corners[:1]):
                assert abs((bx-a)*(cy-b) - (by-b)*(cx-a)) == 2
                # A + u(B-A) + (1-u)v(C-A) with A=(a,b)/24.
                # Jacobian (1-u)/288. Degree <=12 in either variable
                # before multiplying by the Jacobian, hence <=13 after.
                for i, wi in enumerate(weights):
                    for j, wj in enumerate(weights):
                        x = a*n*n + i*n*(bx-a) + (n-i)*j*(cx-a)
                        y = b*n*n + i*n*(by-b) + (n-i)*j*(cy-b)
                        term = wi*wj*(n-i)
                        for t in range(1, 4):
                            term *= miss(x, y, t, d)
                            sums[t-1] += term
    return [1 - F(sums[t-1], 288*n*den**2*d**(4*t)) for t in range(1,4)]


def atan_partial(q, terms):
    """Alternating series for atan(1/q), upper if terms odd, lower if even."""
    return sum(F((-1)**k, (2*k+1)*q**(2*k+1)) for k in range(terms))


if __name__ == '__main__':
    results = coverage()
    for t, val in enumerate(results, 1):
        print(f'T={t}  integral={val}  coefficient~{3*float(val)/pi**2:.15f}')
    assert results == [F(143, 240), F(439441, 737280), F(227049854737, 380936908800)]
    assert results[0] < results[1] < results[2]
    # Machin's formula gives pi = 16 atan(1/5) - 4 atan(1/239).
    pi_upper = 16*atan_partial(5, 13) - 4*atan_partial(239, 4)
    assert 3*results[2] / pi_upper**2 > F(181171418, 10**9)
    print('Verified 3*integral/pi^2 > 0.181171418 exactly')
