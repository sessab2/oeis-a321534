"""Verify the examples and certificates in HexQueens.pdf with Python 3.9+."""
from itertools import permutations
from pathlib import Path


def labels(p):
    a, b, c = p
    return a, b, c, a-b, b-c, c-a


def verify(n, board):
    assert len(board) == 2*n-1
    assert all(x+y+z == 0 and max(abs(x), abs(y), abs(z)) < n
               for x, y, z in board)
    assert all(len(set(values)) == len(board)
               for values in zip(*(labels(p) for p in board)))


def orbit(p):
    x, y, z = p
    return frozenset((s*a, s*b, s*c) for s in (-1, 1)
                     for a, b, c in [(x, y, z), (y, z, x), (z, x, y)])


def reflect(board):
    return frozenset((y, x, z) for x, y, z in board)


CENTER = (0, 0, 0)
Q = orbit((1, 2, -3)) | {CENTER}


def lift(board, pattern=Q):
    return frozenset((7*x+a, 7*y+b, 7*z+c)
                     for x, y, z in board for a, b, c in pattern)


def recover(board):
    return frozenset(((x-1)//7, (y-2)//7, (z+3)//7)
                     for x, y, z in board | reflect(board)
                     if (x % 7, y % 7, z % 7) == (1, 2, 4))


def variants(board):
    groups = sorted({orbit(p) for p in board if p != CENTER}, key=min)
    assert all(g <= board for g in groups)
    for mask in range(1 << len(groups)):
        placed = {CENTER}
        for i, g in enumerate(groups):
            placed.update(reflect(g) if mask >> i & 1 else g)
        yield frozenset(placed)


def count_partitions(t):
    # Enumerate unordered partitions exactly once by covering the smallest
    # remaining integer a in each step. The third member of its triple is a+b.
    def visit(rest, used):
        if not rest:
            return 1
        a = min(rest)
        total = 0
        for b in rest - {a}:
            if a+b in rest:
                ds = {b-a, 2*a+b, a+2*b}
                if used.isdisjoint(ds):
                    total += visit(rest - {a, b, a+b}, used | ds)
        return total

    return visit(set(range(1, 3*t+1)), set())


def check_certificate(t, pairs):
    assert len(pairs) == t and all(0 < a < b for a, b in pairs)
    assert sorted(v for a, b in pairs for v in (a, b, a+b)) == list(range(1, 3*t+1))
    assert len({v for a, b in pairs for v in (b-a, 2*a+b, a+2*b)}) == 3*t
    board = {CENTER}
    for a, b in pairs:
        board.update(orbit((a, b, -a-b)))
    verify(3*t+1, board)


def direct(n):
    # A second attack check uses axial move vectors, without the six labels.
    r = n-1
    moves = {(d*x, d*y) for x, y in [(1, 0), (0, 1), (1, -1), (1, 1),
                                       (2, -1), (-1, 2)]
             for d in range(-2*r, 2*r+1) if d}
    cells = range(-r, r+1)
    choices = {x: [y for y in cells if abs(x+y) <= r] for x in cells}

    def visit(placed):
        if len(placed) == 2*n-1:
            yield frozenset((i-r, y, r-i-y) for i, y in enumerate(placed))
            return
        x = len(placed)-r
        for y in choices[x]:
            if all((x-i+r, y-z) not in moves for i, z in enumerate(placed)):
                yield from visit(placed + [y])

    yield from visit([])


def canonical(board):
    return min(tuple(sorted(tuple(s*p[i] for i in order) for p in board))
               for s in [-1, 1] for order in permutations(range(3)))


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    verify(4, Q)
    assert all(len({v % 7 for v in values}) == 7
               for values in zip(*(labels(p) for p in Q)))
    assert Q & reflect(Q) == {CENTER}
    for n, a, b in [(1, 1, 1), (2, 0, 0), (3, 0, 0), (4, 2, 1),
                    (5, 0, 0), (6, 0, 0), (7, 0, 0), (8, 6, 1)]:
        boards = list(direct(n))
        assert len(boards) == a and len({canonical(p) for p in boards}) == b
        lifted = {lift(p, q) for p in boards for q in (Q, reflect(Q))}
        assert len(lifted) == 2*a
        for p in lifted:
            verify(7*n-3, p)
    print("Direct attack checks match A309746 and A309669 through side 8.")
    boards = {frozenset({CENTER})}
    for k in (1, 2):
        n = (7**k+1)//2
        new = set()
        for p in boards:
            for t in variants(lift(p)):
                assert recover(t) == p
                verify(n, t)
                new.add(t)
        assert len(new) == 2**((7**(k+1)-7-6*k)//36)
        assert len({canonical(b) for b in new}) == len(new)//2
        print(f"Side {n}, constructed {len(new)} distinct placements in {len(new)//2} classes.")
        boards = new
    board = frozenset({CENTER})
    for k in range(1, 7):
        board = lift(board)
        verify((7**k+1)//2, board)
    print("Checked individual examples through 7^6 queens.")
    for t, expected in [(0, 1), (1, 1), (4, 0), (5, 0), (8, 5), (9, 4)]:
        total = count_partitions(t)
        assert total == expected
        print(f"t={t}, exact partition count {total}, S({3*t+1})={2**t*total}.")
    checked = set()
    for line in Path(__file__).with_name("certificates.txt").read_text().splitlines():
        number, *rest = line.split()
        t = int(number)
        check_certificate(t, [tuple(map(int, s.split(","))) for s in rest])
        checked.add(t)
    bound = 43
    assert checked == {t for t in range(1, bound+1) if t % 4 < 2 and t not in {4, 5}}
    print("Certified t =", sorted(checked))
    print(f"Together with the proven parity obstruction this checks the conjecture through t={bound}.")


if __name__ == "__main__":
    main()
