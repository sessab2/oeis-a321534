#!/usr/bin/env python3
"""Test the entire distribution from the coefficient, independently of the solver."""
from argparse import ArgumentParser
from fractions import Fraction
from itertools import permutations
from math import factorial

from coefficient import histogram
from edge_sum import histogram as by_edges


def reference(n):
    bins = [0]*(n*(n-1)//2+1)
    for p in permutations(range(n)):
        directions = set()
        for j in range(n):
            for i in range(j):
                slope = Fraction(abs(p[j]-p[i]), j-i)
                directions.add(min(slope, 1/slope))
        bins[len(directions)] += 1
    while not bins[-1]:
        bins.pop()
    return bins


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Please enable assertions.")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--long", action="store_true", help="also do order 7")
    args = parser.parse_args()
    for n in range(1, 8 if args.long else 7):
        h = histogram(n)
        assert sum(h) == factorial(n)
        assert h == reference(n)
        if n <= 5:
            assert h == by_edges(n)
        print("n =", n, "  score counts", dict(enumerate(h)), flush=True)
    print("Every coefficient agrees with direct enumeration.")
