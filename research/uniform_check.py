"""Rational bounds for the limiting uniform-permutation mean in Random.md."""
from fractions import Fraction as Q
from functools import lru_cache

N = 420                      # grid subdivisions per axis
K = 7                        # last retained scale
M = 2 * N                    # coordinate denominator for corners and midpoints
Z = 10**13                   # integer units per probability
assert all(N % k == 0 for k in range(1, K + 1))


@lru_cache(None)
def probability(s):
    """Enclose 1-exp(-s/M^2) in units of 1/Z, using outward rounding."""
    assert 0 <= s <= 4 * K * M * M
    d = 32 * M * M
    lo = hi = v = Z
    w = 1
    for j in range(1, 14):
        # v/w is the exact jth Taylor term for Z exp(-s/d).
        v *= -s
        w *= d * j
        lo += v // w
        if j <= 12:
            hi += -((-v) // w)
    assert 0 < lo <= hi
    for _ in range(5):
        lo = lo * lo // Z
        hi = (hi * hi + Z - 1) // Z
    return Z - hi, Z - lo


def sample(i, j, upper):
    s = 4 * sum(max(M - k*i, 0) * max(M - k*j, 0) for k in range(1, K+1))
    return probability(s)[upper]


def pi_bounds():
    """Machin's identity, with alternating series through degrees 23 and 25."""
    def atan(n):
        lo = sum(Q((-1)**j, (2*j + 1)*n**(2*j + 1)) for j in range(12))
        return lo, lo + Q(1, 25 * n**25)
    l, u = atan(5)
    a, b = atan(239)
    return 16*l - 4*b, 16*u - 4*a


def main():
    pl, pu = pi_bounds()
    weights = [1] + [2]*(N - 1) + [1]
    lower = sum(weights[i] * weights[j] * sample(2*i, 2*j, False)
                for i in range(N+1) for j in range(N+1))
    upper = sum(Z if max(i, j) < N // K else sample(2*i+1, 2*j+1, True)
                for i in range(N) for j in range(N))
    a = 3 * Q(lower, 4*Z*N*N) / pu**2
    b = 3 * Q(upper, Z*N*N) / pl**2
    assert Q(157975128, 10**9) < a <= b < Q(157976241, 10**9)
    print("Certified 0.157975128 < L(1) < 0.157976241")


if __name__ == "__main__":
    main()
