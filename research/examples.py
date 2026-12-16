#!/usr/bin/env python3
"""Score half-shifted Golomb boards. Run with --large for primes above 503."""

import argparse
from fractions import Fraction
from math import gcd


def golomb(p):
    """Return the least primitive root and the zero-based row permutation."""
    if p < 3 or p % 2 == 0:
        raise ValueError("p must be an odd prime")
    n = p - 1
    for g in range(2, p):
        logs = {}
        x = 1
        while x not in logs:
            logs[x] = len(logs)
            x = (x * g) % p
        if x == 1 and len(logs) == n:
            break
    else:
        raise ValueError("p must be an odd prime")

    rows = [n // 2] * n  # The missing point is (0, n/2).
    for x, i in logs.items():
        if i:
            j = logs[(1 - x) % p]
            rows[i] = (j + n // 2) % n
    assert sorted(rows) == list(range(n))
    return g, rows


def score(rows):
    """Count distinct sorted primitive gaps by visiting all unordered pairs."""
    n = len(rows)
    seen = bytearray(n * n)
    for i, y in enumerate(rows):
        for j in range(i):
            a, b = i - j, abs(y - rows[j])
            if a > b:
                a, b = b, a
            d = gcd(a, b)
            seen[(a // d) * n + b // d] = 1
    return seen.count(1)


def self_test():
    assert golomb(5) == (2, [2, 0, 3, 1])
    g, rows = golomb(41)
    for i in range(1, 40):
        j = (rows[i] - 20) % 40
        assert (pow(g, i, 41) + pow(g, j, 41)) % 41 == 1
    ratios = set()
    for i, y in enumerate(rows):
        for j in range(i):
            r = Fraction(i - j, abs(y - rows[j]))
            ratios.add(min(r, 1 / r))
    assert score(rows) == len(ratios)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true", help="include 1009, 2003 and 4001")
    args = parser.parse_args()
    self_test()
    print("p     g     n     score      score/n^2")
    for p in (41, 101, 251, 503, 1009, 2003, 4001):
        if p > 503 and not args.large:
            continue
        g, rows = golomb(p)
        s = score(rows)
        n = len(rows)
        print(f"{p:<5} {g:<5} {n:<5} {s:<10} {s / (n*n):.9f}")
