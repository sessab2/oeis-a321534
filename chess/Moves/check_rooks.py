"""Directly score all 8^4 corner combinations in RookMoves.pdf."""
from itertools import product
from collections import Counter
from math import comb


def patches():
    # Enumerate the legal local choices from the equality conditions.
    for mask in range(16):
        rooks = {(1+i//2, 1+i%2) for i in range(4) if mask >> i & 1}
        xs, ys = {x for x, y in rooks}, {y for x, y in rooks}
        if len(xs) != len(rooks) or len(ys) != len(rooks):
            continue
        rooks |= {(x, 0) for x in (1, 2) if x not in xs}
        rooks |= {(0, y) for y in (1, 2) if y not in ys}
        if 1 in xs and 1 in ys:
            yield frozenset(rooks | {(0, 0)})
        if len(xs) < 2:
            yield frozenset(rooks)


def score(n, board):
    moves = 0
    for x, y in board:
        for dx, dy in ((1, 0), (-1, 0), (0, 1), (0, -1)):
            i, j = x+dx, y+dy
            while 0 <= i < n and 0 <= j < n and (i, j) not in board:
                moves += 1
                i += dx
                j += dy
    return moves


def verify(n):
    N = n-1
    fixed = {(x, y) for x in range(n) for y in range(n)
             if ((x in (0, N) and 3 <= y <= N-3) or
                 (y in (0, N) and 3 <= x <= N-3))}
    regions = []
    for sx, sy in product([0, N], repeat=2):
        regions.append([frozenset((abs(sx-x), abs(sy-y)) for x, y in p)
                        for p in patches()])
    seen = set()
    representatives = set()
    sizes = Counter()
    for combo in product(*regions):
        board = frozenset(fixed.union(*combo))
        key = sum(1 << (n*x+y) for x, y in board)
        assert key not in seen
        seen.add(key)
        images = []
        for x0, y0 in product((0, N), repeat=2):
            images.append(sum(1 << (n*abs(x0-x)+abs(y0-y)) for x,y in board))
            images.append(sum(1 << (n*abs(x0-y)+abs(y0-x)) for x,y in board))
        representatives.add(min(images))
        sizes[len(board)] += 1
        assert score(n, board) == 4*(n-2)**2+8
    assert len(seen) == 4096
    assert len(representatives) == 610
    assert sizes == {4*n-12+j: comb(4,j)*6**(4-j)*2**j for j in range(5)}
    print(n, len(representatives), "classes. Distribution by piece count", sorted(sizes.items()))
    print(n, len(seen), "distinct placements each scoring", 4*(n-2)**2+8)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    assert len(set(patches())) == 8
    for n in (8, 9, 10, 14):
        verify(n)
