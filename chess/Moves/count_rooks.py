"""Count all maximal rook placements at n=7,8 via equality in RookMoves.pdf.

Python 3.9+. The proof of the maximum is required. At n=8 the number
is also known geometrically, giving a separate test of this enumeration.
"""
from collections import defaultdict, Counter
from itertools import product
from sys import argv


def moves(row):
    """Moves on one line, counted as the reachable vacant squares from each rook."""
    total = 0
    for i, bit in enumerate(row):
        if bit:
            for step in (-1, 1):
                j = i+step
                while 0 <= j < len(row) and not row[j]:
                    total += 1
                    j += step
    return total


def solve(n):
    assert 7 <= n <= 8
    N = n-1
    mid = range(1, N)
    a = [1 if j in (1, N-1) else 2 for j in range(n)]

    def cost(i, j):
        return max(0, 2+a[i]-j) + max(0, 2+a[i]-(N-j))

    for i in mid:
        for j in mid:
            assert cost(i, j)+cost(j, i) <= 4
    words = list(product((0, 1), repeat=n))
    scores = {w: moves(w) for w in words}
    # Each side of a maximizing board must reach its own side bound.
    side = {w for w in words if scores[w] ==
            2+sum(a[j]*(1-w[j]) for j in mid)}
    assert all(scores[w] <= 2+sum(a[j]*(1-w[j]) for j in mid) for w in words)
    # A line is retained only at equality in the weighted interior-line bound.
    options = [defaultdict(list) for i in range(n)]
    for i in mid:
        for w in words:
            loss = 2*(n-2)-scores[w]
            bound = a[i]*(2-w[0]-w[-1])+sum(w[j]*(2-cost(i, j)) for j in mid)
            assert loss >= bound
            if loss == bound and all(not w[j] or cost(i, j)+cost(j, i) == 4 for j in mid):
                options[i][w[1:-1]].append((w[0], w[-1]))
    # Given a full interior, choices of top and bottom border cells depend
    # only on column interiors. Choices of left and right depend only on rows.
    # The four corners are the only common variables of these two tests.
    from functools import lru_cache

    @lru_cache(None)
    def allowed_corners(endpoint_lists):
        counts = Counter()
        for pairs in product(*endpoint_lists):
            u, v = zip(*pairs)
            for p, q, r, s in product((0, 1), repeat=4):
                if (p, *u, q) in side and (r, *v, s) in side:
                    counts[p, q, r, s] += 1
        return counts

    prefixes = [{p[:i] for p in options[j]} for i in range(n-1) for j in mid]

    def visit(rows, cols):
        if len(rows) == n-2:
            left_right, top_bottom = [
                allowed_corners(tuple(tuple(options[j][w]) for j, w in zip(mid, lines)))
                for lines in (rows, cols)]
            return sum(v*top_bottom[p, r, q, s] for (p, q, r, s), v in left_right.items())
        i = len(rows)+1
        total = 0
        for row in options[i]:
            ext = tuple(c+(x,) for c, x in zip(cols, row))
            if all(c in prefixes[(n-2)*i+j] for j, c in enumerate(ext)):
                total += visit(rows+(row,), ext)
        return total

    return visit((), ((),)*(n-2))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Keep assertions enabled.")
    for n in map(int, argv[1:] or ("7", "8")):
        total = solve(n)
        print(n, 4*(n-2)**2+8, total, flush=True)
        if n == 8:
            assert total == 8**4
