#!/usr/bin/env python3
"""Direct evaluation of the signed edge-set formula in AnyOrder.pdf.

This deliberately simple implementation is useful for checking small examples.
It enumerates compatible sets of pairs, with no list of permutations as input.
"""
from argparse import ArgumentParser
from itertools import combinations
from math import comb, factorial, gcd


def edges(n):
    """Return triples encoding each edge, the squares it forbids and its label."""
    squares = [(x, y) for x in range(n) for y in range(n)]
    conflicts = [sum(1 << j for j, (u, v) in enumerate(squares)
                     if (x == u) != (y == v)) for x, y in squares]
    labels = {}
    for i, j in combinations(range(n*n), 2):
        x, y = squares[i]
        u, v = squares[j]
        a, b = sorted((abs(x-u), abs(y-v)))
        if a == 0:
            continue
        g = gcd(a, b)
        bit = labels.setdefault((a//g, b//g), 1 << len(labels))
        yield (1 << i) | (1 << j), conflicts[i] | conflicts[j], bit


def histogram(n):
    if n < 1:
        raise ValueError("Use a positive order.")
    pairs = list(edges(n))
    # Group the signed terms first in the basis (1-z)^d.
    sums = [0]*(n*(n-1)//2 + 1)
    fact = [factorial(i) for i in range(n+1)]
    stack = [(0, 0, 0, 0, 1)]
    while stack:
        start, used, forbidden, seen, sign = stack.pop()
        vertex_count = bin(used).count("1")
        direction_count = bin(seen).count("1")
        sums[direction_count] += sign*fact[n-vertex_count]
        # Every nonempty edge set has a unique last edge. An edge meeting
        # an existing square is allowed, unless its other end conflicts.
        for i in range(start, len(pairs)):
            ends, blocks, label = pairs[i]
            if not ends & forbidden:
                stack.append((i+1, used | ends, forbidden | blocks,
                              seen | label, -sign))

    out = [(-1)**s * sum(comb(d, s)*sums[d] for d in range(s, len(sums)))
           for s in range(len(sums))]
    assert all(x >= 0 for x in out) and sum(out) == factorial(n)
    while out[-1] == 0:
        out.pop()
    return out


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, nargs="+")
    for n in parser.parse_args().n:
        h = histogram(n)
        print(f"n={n}  counts={h}  maximum={len(h)-1}  optimal={h[-1]}")
