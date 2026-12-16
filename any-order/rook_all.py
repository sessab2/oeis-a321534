#!/usr/bin/env python3
"""Exact A321531 and A321532 for arbitrary positive orders.

Uses Python 3.9+ and its standard library. No tables of scores or known witnesses.
Counts all placements. See AllOrders.md for the proof and running-time bound.
"""

import argparse
from heapq import nsmallest
from math import gcd

pop = getattr(int, "bit_count", lambda i: bin(i).count("1"))


def make_tables(n, cuts):
    """Index the directions and retain a few of the best large-gap bounds."""
    bit = [[0] * n for _ in range(n)]
    touches = [0] * n
    labels = 0
    for q in range(1, n):
        for a in range(1, q + 1):
            g = gcd(a, q)
            if g == 1:
                mask = 1 << labels
                labels += 1
            else:
                mask = bit[a // g][q // g]
            bit[a][q] = bit[q][a] = mask
            if g == 1:
                touches[a] |= mask
                touches[q] |= mask

    def bounds():
        # Recomputing the small unions keeps the memory polynomial.
        start = (n + 1) // 2
        for subset in range(1, 1 << (n - start)):
            h = subset << start
            mask = cost = 0
            while h:
                d = (h & -h).bit_length() - 1
                mask |= touches[d]
                cost += 2 * (n - d)
                h &= h - 1
            yield labels - pop(mask) + cost, mask, subset << start

    data = []
    for cap, mask, h in nsmallest(cuts, bounds()):
        neighbors = [sum(1 << j for j in range(n) if (h >> abs(i-j)) & 1)
                     for i in range(n)]
        data.append((cap, mask, neighbors))
    return bit, labels, data


def solve(n, cuts=6):
    """Return (maximum score, number of optimal placements) exactly."""
    if n < 1 or cuts < 0:
        raise ValueError("Use positive n and nonnegative cuts.")
    if n == 1:
        return 0, 1
    bit, labels, data = make_tables(n, cuts)
    all_free = (1 << n) - 1
    caps = tuple(cap for cap, _, _ in data)
    pairs = n * (n - 1) // 2

    def count(target):
        # State: free columns, free rows, board, direction mask, residual caps.
        stack = [(all_free, all_free, (), 0, caps)]
        tied = [0] * 9
        while stack:
            xs, ys, placed, seen, residual = stack.pop()
            k = len(placed)
            if pop(seen) + pairs - k * (k - 1) // 2 < target:
                continue
            if any(rem + pop(seen & mask) < target
                   for rem, (_, mask, _) in zip(residual, data)):
                continue
            if k == n:
                # Count boundary ties, retaining multiplicity at corners.
                y0 = placed[0][1]
                m = 0
                for x, y in placed:
                    if x == 0 or x == n - 1:
                        m += (y == y0) + (n - 1 - y == y0)
                    if y == 0 or y == n - 1:
                        m += (x == y0) + (n - 1 - x == y0)
                tied[m] += 1
                continue
            # Pick an outermost free axis coordinate deterministically.
            row = k & 2
            fixed, choices = (ys, xs) if row else (xs, ys)
            a = (fixed if k & 1 else fixed & -fixed).bit_length() - 1
            while choices:
                b = (choices & -choices).bit_length() - 1
                choices &= choices - 1
                x, y = (b, a) if row else (a, b)
                # Keep the orientations with the least possible first row.
                y0 = placed[0][1] if k else y
                if (x == 0 or x == n - 1) and min(y, n - 1 - y) < y0:
                    continue
                if (y == 0 or y == n - 1) and min(x, n - 1 - x) < y0:
                    continue
                more = seen
                for u, v in placed:
                    more |= bit[abs(u-x)][abs(v-y)]
                # Each newly resolved axis pair is charged once to every cut
                # containing that gap. Neighbor masks contain only n bits.
                rest = tuple(rem - pop(nb[x] & ~xs) - pop(nb[y] & ~ys)
                             for rem, (_, _, nb) in zip(residual, data))
                stack.append((xs ^ (1 << x), ys ^ (1 << y),
                              placed + ((x, y),), more, rest))
        # Each class of m-way ties contributes an integral total.
        assert all((8 * tied[m]) % m == 0 for m in range(1, 9))
        return sum(8 * tied[m] // m for m in range(1, 9))

    for target in range(min((pairs, labels) + caps), -1, -1):
        ways = count(target)
        if ways:
            return target, ways
    raise AssertionError("Every positive order has a permutation.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", nargs="+", type=int)
    parser.add_argument("--cuts", type=int, default=6,
                        help="retain this many gap cuts, 0 disables them")
    args = parser.parse_args()
    for order in args.n:
        maximum, ways = solve(order, args.cuts)
        print(f"n={order}  A321531={maximum}  A321532={ways}", flush=True)
