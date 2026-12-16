"""Construct and check configurations for OEIS A387098. Python 3.9+, standard library."""
from collections import Counter
from itertools import combinations
from math import comb
from argparse import ArgumentParser


def spaced(n, k, gap):
    """The k-subsets of a cycle with successive distances >= gap."""
    for a in combinations(range(n), k):
        if all(v-u >= gap for u, v in zip(a, a[1:]+(a[0]+n,))):
            yield a


def count(n, k, gap):
    return n*comb(n-(gap-1)*k-1, k-1)//k


def odd(m, offsets):
    return {(i, (2*i+s) % m) for i in range(m) for s in offsets}


def lift(m, D):
    """m is odd. D is a nonempty sorted independent subset of the (m-1)/2-cycle."""
    assert m % 2 and D and min(D) == D[0]
    board = odd(m, [2*d+1 for d in D])
    for d in D:
        i, j = d-D[0], 2*d+1
        board.remove((i, j))
        board.add((m, j))
        board.add((i, m))
    return board


def witness(n, k):
    if n == k == 1:
        return {(0, 0)}
    if n < 1 or k < 1 or n < 4*k:
        raise ValueError("No valid positive-parameter board of that size.")
    if n == 4*k:
        return {(2*i + (j < k), 2*j + (i >= k))
                for i in range(2*k) for j in range(2*k)}
    if n % 2:
        return odd(n, range(0, 4*k, 4))
    return lift(n-1, tuple(range(0, 2*k, 2)))


def check(n, k, board):
    assert len(board) == n*k
    for axis in (0, 1):
        assert Counter(p[axis] for p in board) == {r: k for r in range(n)}
    for i, j in board:
        for u, v in ((0, 1), (1, -1), (1, 0), (1, 1)):
            assert (i+u, j+v) not in board


def self_test():
    check(1, 1, witness(1, 1))
    for n in range(4, 133):
        for k in range(1, n//4+1):
            check(n, k, witness(n, k))
    print("One witness for (1,1) and every 1 <= k <= floor(n/4), n <= 132.")
    total = 0
    for m in range(5, 22, 2):
        q = (m-1)//2
        for k in range(1, q//2+1):
            a, b = 0, 0
            for S in spaced(m, k, 4):
                board = odd(m, S)
                check(m, k, board)
                assert tuple(sorted(j for i, j in board if i == 0)) == S
                a += 1
            for D in spaced(q, k, 2):
                board = lift(m, D)
                check(m+1, k, board)
                assert tuple(sorted((j-1)//2 for i, j in board if i == m)) == D
                b += 1
            assert a == count(m, k, 4) and b == count(q, k, 2)
            total += a+b
    print("All", total, "boards in both spaced-set families for odd m <= 21 verified.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    p = ArgumentParser(description=__doc__)
    p.add_argument("nk", nargs="*", type=int, help="optional n and k for a single witness")
    args = p.parse_args()
    if not args.nk:
        self_test()
    elif len(args.nk) == 2:
        n, k = args.nk
        points = witness(n, k)
        check(n, k, points)
        print("Occupied columns per row, counting from zero")
        for i in range(n):
            print(i, sorted(j for r, j in points if i == r))
    else:
        p.error("Supply either no arguments or n and k.")
