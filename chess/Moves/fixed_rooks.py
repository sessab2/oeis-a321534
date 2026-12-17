"""A278215. Construct and check a best placement of k friendly rooks.

Run without arguments for finite checks, or use --table 16 for OEIS b-file
rows through side 16. Coordinates start at zero. Requires Python 3.9+.
"""
import argparse
from itertools import combinations, islice, product

if __package__:
    from .check_rooks import score as moves
else:
    from check_rooks import score as moves


def params(n, k):
    """Return the number of singleton pairs, corner total and its division by 4."""
    if not n < k < 4*n - 4:
        raise ValueError("Expected n < k < 4n - 4")
    cap = 4 + 4*(n-1)//3
    singles = max(0, 2*n-k, (4*n-k-cap+2)//3)
    t = 4*n-k-3*singles
    return singles, t, *divmod(t, 4)


def bonus(n, t):
    return n % 3 == 0 and t == 4*(n//3) + 2


def maximum(n, k):
    if n < 1 or not 0 <= k <= n*n:
        raise ValueError("Expected n >= 1 and 0 <= k <= n²")
    if k <= n:
        return 2*k*(n-1)
    if k >= 4*n - 4:
        return 4*(n*n-k)
    singles, t, q, u = params(n, k)
    loss = (n-1)*singles + 2*q*(q-1) + u*q
    return 4*(n*n-k) - 2*loss + bonus(n, t)


def corners(n, a, b, d):
    """One anti-diagonal per corner, measured from that corner inward."""
    board = set()
    for size, row, col in [(a, 0, 0), (b, 0, n-1), (b, n-1, 0), (d, n-1, n-1)]:
        for i in range(size):
            j = size-1-i
            board.add((abs(row-i), abs(col-j)))
    return board


def placement(n, k):
    """Return a set of (row, column) pairs attaining maximum(n, k)."""
    if n < 1 or not 0 <= k <= n*n:
        raise ValueError("Expected n >= 1 and 0 <= k <= n²")
    if k <= n:
        return {(i, i) for i in range(k)}
    if k >= 4*n - 4:
        board = {(i, j) for i in (0, n-1) for j in range(n)}
        board |= {(j, i) for i, j in board}
        board.update(islice(product(range(1, n-1), repeat=2), k-len(board)))
        return board

    singles, t, q, u = params(n, k)
    size = n - singles
    extra = bonus(n, t)
    if t == 2*size and u == 2 and singles and not extra:
        # Two enlarged corners would overlap after compression. Use three
        # vertices of the inner square and fill its interior diagonal.
        board = corners(n, q, q, q)
        last = n-1-q
        board.update([(q, q), (q, last), (last, q)])
        board.update((i, i) for i in range(q+1, last))
        return board

    # Opposite off-diagonal corners have equal size to preserve symmetry.
    a, b, d = [(q,q,q), (q+1,q,q), (q+1,q,q+1), (q,q+1,q+1)][0 if extra else u]
    board = corners(n, a, b, d)
    start = max(a, b)
    gap = range(start, start+singles+extra)
    for row, left, right in [(0, a, b), (n-1, b, d)]:
        board.update((row, j) for j in range(left, n-right) if j not in gap)
    board |= {(j, i) for i, j in board}
    board.update((i, i) for i in gap)
    if extra:
        board.add((n-1, q))
    return board


def check(n, k):
    board = placement(n, k)
    assert len(board) == k and all(0 <= i < n and 0 <= j < n for i, j in board), (n, k)
    assert moves(n, board) == maximum(n, k), (n, k)


def verify():
    if not __debug__:
        raise SystemExit("Enable Python assertions.")
    for n in range(1, 5):
        cells = list(product(range(n), repeat=2))
        for k in range(n*n+1):
            best = max(moves(n, set(p)) for p in combinations(cells, k))
            assert best == maximum(n, k), (n, k)
    print("Exhaustive maxima agree for every rook count through side 4.")
    for n in range(1, 23):
        for k in range(n*n+1):
            check(n, k)
    for n in (31, 32, 33, 64, 65, 66):
        for k in range(n, 4*n-3):
            check(n, k)
    print("Direct moves agree for all counts through side 22 and selected larger boards.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=int, metavar="N", help="print rows through side N")
    args = parser.parse_args()
    if args.table is None:
        verify()
    elif args.table < 1:
        parser.error("N must be positive")
    else:
        values = (maximum(n, k) for n in range(1, args.table+1) for k in range(n*n+1))
        for index, value in enumerate(values, 1):
            print(index, value)
