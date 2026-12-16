"""Proof checks for RowKings.pdf. Python 3.9+, no external packages."""
import argparse
from itertools import combinations
from math import comb, log


def tree_count(k):
    """Sum of walk counts over balanced words, identifying complementary words."""
    total = 0
    for apositions in combinations(range(1, 2*k), k-1):
        a = set(apositions)
        a.add(0)
        i = j = 0
        edges = [(0, 0)]
        for pos in range(2*k):
            if pos in a:
                i += 1
            else:
                j += 1
            edges.append((i,j))
        left = [1]*(k+1)
        for r in range(2*k):
            right = [0]*(k+1)
            for i,j in edges:
                right[j] += left[i]
            if r+1 < 2*k:
                left = [0]*(k+1)
                for i,j in edges:
                    left[i] += right[j]
        # Complementing the word interchanges the two sides. Reverse each
        # walk to put it back on the stipulated starting side.
        total += 2*sum(right)
    return total


def by_rows(n, k):
    """Compare against brute-force row transitions, independent of the trees."""
    masks = []
    for columns in combinations(range(n), k):
        m = sum(1 << i for i in columns)
        if m & (m << 1) == 0:
            masks.append(m)
    neighbors = [[j for j,b in enumerate(masks) if not b & (a | a<<1 | a>>1)]
                 for a in masks]
    vec = [1]*len(masks)
    for _ in range(n-1):
        vec = [sum(vec[j] for j in choices) for choices in neighbors]
    return sum(vec)


def constant():
    lo, hi = 0, 1
    for _ in range(50):
        x = (lo+hi)/2
        if 2/x + log((1-x)/(2-x)) > 0:
            lo = x
        else:
            hi = x
    return x, x*x*(2-x)**(2-x)/(1-x)**(1-x)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--through', type=int, default=7,
                   help='Largest k to evaluate by summing over words')
    args = p.parse_args()
    if not __debug__ or args.through < 1:
        p.error('Use a positive bound and leave Python assertions enabled.')
    # Values from A390419 and its columns A390782, A390920, A390984.
    known = {1:16, 2:1550, 3:263928, 4:63537916,
             5:20253507346, 7:4347856956317310}
    print('k  U(4k-1,k)  U(4k,k)')
    for k in range(1, args.through+1):
        small, big = comb(2*k,k), tree_count(k)
        if k in known:
            assert big == known[k]
        if k <= 4:
            assert by_rows(4*k-1, k) == small
            assert by_rows(4*k, k) == big
        print(k, small, big, flush=True)
    x, c = constant()
    print(f'Numerical approximations: x = {x:.12f}, C = {c:.12f}')
