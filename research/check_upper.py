#!/usr/bin/env python3
"""Enclose the optimized high-gap constant with integer and rational arithmetic.

Run: python3 check_upper.py
Python 3.9+ standard library only. See HighGap.md for the proof.
"""

from fractions import Fraction as F
from math import isqrt

# Change these only in conjunction with the stated output bounds below.
N = 1_000_000  # prime cutoff
L = 48         # longest path, counted in edges
D = 10**30     # fixed-point denominator; every rounding is downward


def primes_through(n):
    sieve = bytearray(b"\x01") * (n + 1)
    for p in range(2, isqrt(n) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n - p*p) // p + 1)
    return (p for p in range(2, n + 1) if sieve[p])


def path_products():
    # For each m, a[m]/D is a lower bound on the finite product of
    # probabilities that a path of m edges passes every test p <= N.
    a = [D] * (L + 1)
    for p in primes_through(N):
        prev, count = p, p*p - 1
        denom = p*p
        for m in range(1, L + 1):
            a[m] = a[m] * count // denom
            prev, count = count, (p-1) * (prev + count)
            denom *= p
    # Local probabilities are at most 1, so the total error is at most N/D.
    return [(F(x, D), F(x + N, D)) for x in a]


def zeta_two():
    # Telescope 1/(k*k - 1/4) above 1/(k*k), with total excess <= 1/(9N^3).
    partial = sum(D // (k*k) for k in range(1, N + 1))
    approx = F(partial, D) + F(2, 2*N + 1)
    return approx - F(1, 9*N**3), approx + F(N, D)


def enclosure():
    products = path_products()
    zl, zu = zeta_two()
    pl, pu = products[1]
    # r = product over p > N of (1 - 1/p^2).
    rl, ru = 1 / (zu * pu), 1 / (zl * pl)
    lo = hi = F(0)
    for m in range(1, L + 1):
        pl, pu = products[m]
        lower = pl * rl**m
        upper = pu * ru**m + F(m-1, 2*N*N)
        if m % 2:
            lo += lower / 2**m
            hi += upper / 2**m
        else:
            lo -= upper / 2**m
            hi -= lower / 2**m
    return lo - F(1, 2**L), hi + F(1, 2**L)


if __name__ == "__main__":
    lower, upper = enclosure()
    places = 14
    scale = 10**places
    below = lower * scale // 1
    above = -((-upper * scale) // 1)
    print(f"0.{below:0{places}d} <= c <= 0.{above:0{places}d}")
    assert below == 22361540095852 and above == 22361540095904
