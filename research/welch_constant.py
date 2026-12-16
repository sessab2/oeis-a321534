"""Exact rational integration and bounds for the paired Welch construction."""
from fractions import Fraction as F
from math import factorial


def integral(k):
    """Integral of the missing fraction over 0 < x < y, 1/(k+1) < y < 1/k."""
    h = k // 2
    poly = {(2*h, 2*h): 4**h * factorial(h)**4}
    for d in range(h+1, k+1):
        factor = {(0,0): -1, (1,0): 2*d, (0,1): 2*d, (1,1): -2*d*d}
        for _ in range(2):
            q = {}
            for (i,j), c in poly.items():
                for (u,v), z in factor.items():
                    key = i+u, j+v
                    q[key] = q.get(key, 0) + c*z
            poly = q
    value = F()
    for (i,j), c in poly.items():
        exponent = i+j+2
        value += F(c,(i+1)*exponent) * (F(1,k**exponent)-F(1,(k+1)**exponent))
    return value


def atan_inv(z):
    # Consecutive partial sums of the alternating arctangent series.
    s = sum(F((-1)**j, (2*j+1)*z**(2*j+1)) for j in range(20))
    return s, s + F(1,41*z**41)


def bounds(K):
    missing = sum(integral(k) for k in range(1, K+1))
    h = (K+1)//2
    error = F(4**h * factorial(h)**4, (2*h+1)*(4*h+2)*(K+1)**(4*h+2))
    # Machin's formula for pi.
    a,b = atan_inv(5)
    c,d = atan_inv(239)
    pi_lo,pi_hi = 16*a-4*d,16*b-4*c
    return 6*(F(1,2)-missing-error)/pi_hi**2, 6*(F(1,2)-missing)/pi_lo**2


if __name__ == '__main__':
    lower, upper = bounds(20)
    scale = 10**18
    lo = (scale*lower).__floor__()
    hi = (scale*upper).__ceil__()
    assert (lo, hi) == (175649974842044751, 175649974842044752), (lo,hi)
    print(f"0.{lo:018d} < C < 0.{hi:018d}")
