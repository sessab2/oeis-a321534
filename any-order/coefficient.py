#!/usr/bin/env python3
"""Compute both rook sequences by polynomial arithmetic, with no board search.

Python 3.9+ standard library. For small orders only. The coefficient array has
n**n slots. Use rook_all.py for practical evaluation of the two top statistics.
"""
from argparse import ArgumentParser
from collections import defaultdict
from math import factorial, gcd


def gap_minus(v, n, i, j):
    """Multiply by x_i - x_j in the reduced falling factorial basis."""
    a, b = n**i, n**j
    w = [0]*len(v)
    for r, value in enumerate(v):
        if value:
            p, q = r//a % n, r//b % n
            w[r] += (p-q)*value
            if p+1 < n:
                w[r+a] += value
            if q+1 < n:
                w[r+b] -= value
    return w


def gap_squared(v, n, i, j):
    return gap_minus(gap_minus(v, n, i, j), n, i, j)


def direction_factors(n):
    """Group all possible tests of a row gap h by their primitive direction."""
    factors = defaultdict(list)
    for i in range(n):
        for j in range(i+1, n):
            for h in range(1, n):
                a, b = sorted((j-i, h))
                d = gcd(a, b)
                factors[a//d, b//d].append((i, j, h))
    return factors


def remove_gap(v, n, i, j, h):
    """Return (1 - L_h((x_i-x_j)^2)) v using exact integer division."""
    w, den = v, 1
    for s in range(1, n):
        if s == h:
            continue
        u = gap_squared(w, n, i, j)
        w = [a - s*s*b for a, b in zip(u, w)]
        den *= h*h - s*s
    # v vanishes at collisions and has integral permutation weights. On this
    # subspace L_h is an integral projection, despite its rational formula.
    if any(c % den for c in w):
        raise ArithmeticError("nonintegral projection")
    return [c - a//den for c, a in zip(v, w)]


def packed(n):
    """All scores packed as the base-(n!+1) digits of a single integer."""
    if n < 1:
        raise ValueError("the order must be positive")
    base = factorial(n)+1
    w = [1] + [0]*(n**n - 1)
    for i in range(n):
        for j in range(i+1, n):
            w = gap_squared(w, n, i, j)
    sign = (-1)**(n*(n-1)//2)
    if sign*w[-1] != factorial(n):
        raise ArithmeticError("wrong normalization")
    for tests in direction_factors(n).values():
        missing = w
        for i, j, h in tests:
            missing = remove_gap(missing, n, i, j, h)
        w = [base*c - (base-1)*m for c, m in zip(w, missing)]
    return sign*w[-1]


def histogram(n):
    c, base = packed(n), factorial(n)+1
    if c <= 0:
        raise ArithmeticError("empty distribution")
    out = []
    while c:
        c, digit = divmod(c, base)
        out.append(digit)
    if sum(out) != base-1:
        raise ArithmeticError("wrong count")
    return out


def solve(n):
    h = histogram(n)
    return len(h)-1, h[-1]


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="+", type=int)
    parser.add_argument("--histogram", action="store_true")
    args = parser.parse_args()
    for n in args.n:
        bins = histogram(n)
        print(f"n={n}  A321531={len(bins)-1}  A321532={bins[-1]}", flush=True)
        if args.histogram:
            print({k: v for k, v in enumerate(bins) if v}, flush=True)
