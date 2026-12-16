"""Exact integral bounds for the quarter-shifted Welch family in Welch.md."""
from fractions import Fraction as Q
from math import factorial
from uniform_check import pi_bounds


def product(P, R):
    """Multiply bivariate polynomials stored as (x exponent, y exponent) -> coefficient."""
    out = {}
    for (i, j), p in P.items():
        for (a, b), r in R.items():
            key = (i+a, j+b)
            out[key] = out.get(key, 0) + p*r
    return {key: v for key, v in out.items() if v}


def moment(a, b, r):
    return (b**(r+1) - a**(r+1)) / (r+1)


def area(K):
    """Integrate 1 - product_k (1-h(kx,ky))^2 for 1 <= k <= K."""
    cuts = sorted({Q(0)} | {Q(1, d*k) for d in (1, 2) for k in range(1, K+1)})
    result = Q(1)
    for i, (x, u) in enumerate(zip(cuts, cuts[1:])):
        for j, (y, v) in enumerate(zip(cuts, cuts[1:])):
            if i > j:
                continue
            P = {(0, 0): 1}
            for k in range(1, K+1):
                if k*y >= 1:
                    break
                # Each cut rectangle lies in a single polynomial region of 1-h.
                if 2*k*v <= 1:
                    R = {(1, 1): 2*k*k}
                else:
                    R = {(0, 0): -1, (0, 1): 2*k, (1, 0): 2*k, (1, 1): -2*k*k}
                P = product(P, product(R, R))
            miss = sum(z * moment(x, u, r) * moment(y, v, t)
                       for (r, t), z in P.items())
            result -= miss if i == j else 2*miss
    return result


def main():
    pl, pu = pi_bounds()
    assert area(1) == Q(83, 144)
    for K in (1, 2, 4, 8, 12):
        A = area(K)
        low = 3*A / pu**2
        m = (K+1) // 2
        tail = Q((2**m * factorial(m)**2)**2, (2*m+1)**2 * (K+1)**(4*m+2))
        high = 3*(A + tail) / pl**2
        a, b = low * 10**12 // 1, -((-high * 10**12) // 1)
        print(f"K={K:2d}    0.{a:012d} < W < 0.{b:012d}")
    assert Q(175649974842, 10**12) < low <= high < Q(175649974843, 10**12)


if __name__ == "__main__":
    main()
