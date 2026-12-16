"""Small exact tests for Semibishops.pdf and Border.pdf. Python 3.9+."""
from itertools import permutations, product
from collections import Counter
from fractions import Fraction as F


def semi(n):
    # Independent count over permutations of the two parity classes.
    def cycles(p):
        seen = set()
        c = 0
        for i in range(len(p)):
            if i not in seen:
                c += 1
                while i not in seen:
                    seen.add(i)
                    i = p[i]
        return c

    c = Counter()
    for odd in permutations(range(n + 1)):
        a = cycles(odd)
        for even in permutations(range(n)):
            c[2*n + 1 - a - cycles(even)] += 1
    # List diagonal lengths directly from coordinates.
    lengths = Counter(x + y for x in range(n) for y in range(n))
    b = Counter({0: 1})
    for length in lengths.values():
        b += Counter({k + 1: v * length for k, v in b.items()})
    assert b == c
    return b[n]


def weights(n):
    N = n-1
    def w(t):
        if n == 7:
            return F([0, -36, -21, 11, 49, 72, 72][t], 36)
        return -1 if t == 1 else 0 if t <= 3 else 3 if t == N-1 else 2 if t == N else 1

    def a(t):
        return 2-w(t)-w(N-t)

    def cost(x, y):
        lines = [(a(y), x, N-x), (a(x), y, N-y),
                 (w(N-y+x), x, N-y), (w(x+y), x, y)]
        return sum(max(0, u+2-d) for u, p, q in lines for d in (p, q))

    assert all(w(t) <= t-2 for t in range(1, N+1))
    assert all(a(t) < n-3 for t in range(1, N))
    assert w(N) == 2 < n-3
    assert max(cost(x, y) for y in range(1, N//2+1) for x in range(1, y+1)) < 8
    return [cost(x, y) for x in range(1, 4) for y in range(x, 4)]


def line(length):
    for p in product((0, 1), repeat=length):
        moves = 0
        for i, piece in enumerate(p):
            if piece:
                for step in (1, -1):
                    j = i+step
                    while 0 <= j < length and not p[j]:
                        moves += 1
                        j += step
        loss = 2*(length-2) - moves
        v = 2-p[0]-p[-1]
        assert length < 3 or loss >= 0
        assert length < 4 or loss or (v == 0 and sum(p) == 2)
        assert length < 5 or loss >= v
        inside = sum(p[1:-1])
        dist = sum(t.index(1) if any(t) else length for t in (p, p[::-1]))
        assert loss == 2*inside - 2*v + dist


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    counts = [semi(n) for n in range(1, 6)]
    assert counts == [1, 5, 51, 769, 15345]
    print("All semi-bishop counts agree with permutation counts through order 5.")
    print("Central counts", *counts)
    for n in range(2, 15):
        line(n)
    print("Every occupied subset tested on lines of lengths 2 through 14.")
    for n in range(7, 101):
        cells = weights(n)
        if n <= 9:
            print("Cost row for n =", n, *cells)
        if n >= 9:
            assert cells == [7, 7, 6, 6, 5, 1]
    print("The weighted cost is below 8 at every interior square through order 100.")
