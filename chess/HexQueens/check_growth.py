"""Certificates for the two hexagon expansions. Python 3.9+, standard library only.

Each positive pair (a,b) means all six rotations of (a,b,-a-b).
For a full mathematical proof and a description of the holes, see Growth.md.
"""
from itertools import product


ZERO = (0, 0, 0)
SEED = [
    (1, 31), (2, 11), (3, 25), (4, 30), (5, 18), (6, 33), (7, 15),
    (8, 19), (9, 29), (10, 16), (12, 24), (14, 21), (17, 20),
]
FULL = [
    (1, 107), (2, 26), (3, 36), (4, 54), (5, 134), (6, 62), (7, 142),
    (8, 150), (9, 159), (10, 105), (11, 126), (12, 136), (13, 110), (14, 98),
    (15, 25), (16, 44), (17, 127), (18, 103), (19, 109), (20, 113), (21, 143),
    (22, 138), (23, 27), (24, 122), (29, 101), (30, 132), (31, 66), (32, 120),
    (33, 96), (34, 72), (35, 84), (37, 45), (38, 118), (41, 73), (42, 124),
    (43, 104), (46, 65), (47, 94), (48, 69), (49, 76), (51, 102), (52, 93),
    (53, 87), (55, 99), (56, 79), (57, 59), (61, 100), (63, 92), (64, 67),
    (70, 81), (71, 86), (74, 91), (75, 95), (77, 90), (78, 85), (80, 89),
    (83, 88),
]
PATCH = [
    (4, 121), (5, 34), (8, 20), (10, 133), (11, 97), (12, 134), (13, 19),
    (14, 113), (15, 129), (16, 48), (17, 123), (18, 120), (21, 29), (22, 104),
    (23, 124), (24, 46), (25, 85), (26, 122), (27, 131), (30, 130), (31, 101),
    (33, 73), (35, 107), (36, 119), (37, 80), (38, 112), (40, 116), (41, 118),
    (42, 109), (43, 56), (44, 59), (45, 91), (47, 105), (49, 86), (51, 115),
    (52, 62), (53, 92), (54, 74), (55, 82), (57, 111), (58, 96), (60, 81),
    (61, 102), (63, 94), (65, 88), (66, 83), (67, 100), (68, 71), (69, 93),
    (72, 98), (75, 89), (76, 95), (77, 84), (78, 87), (79, 90),
]
RIM = [
    (0, 3), (1, 8), (2, 11), (4, 10), (5, 6), (7, 9),
]
FINAL_Y = [
    15, 3, 12, 4, 23, 8, -6, 19, 22, 2, 9, -5,
    -10, 18, -4, 24, -13, 11, 14, 17, 20, -16, -21, 0,
    21, 16, -20, -17, -14, -11, 13, -24, 7, -18, 10, 5,
    -9, -2, -22, -19, 6, -8, -23, -7, -12, -3, -15,
]


def orbit(p):
    return [tuple(s * a for a in p[i:] + p[:i])
            for i in range(3) for s in (1, -1)]


def groups(pairs):
    return [ZERO] + [p for a, b in pairs for p in orbit((a, b, -a-b))]


def labels(p):
    x, y, z = p
    return x, y, z, x-y, y-z, z-x


def check(board, coords, forbidden=()):
    assert len(board) == len(coords)
    assert all(x+y+z == 0 for x, y, z in board)
    values = [set(v) for v in zip(*(labels(p) for p in board))]
    assert all(v == coords for v in values[:3])
    for diffs in values[3:]:
        assert len(diffs) == len(board)
        assert not set(map(abs, diffs)).intersection(forbidden)
    return values


def interval(r):
    return set(range(-r, r+1))


def tile(centers, factor, offsets):
    return [tuple(factor * a + b for a, b in zip(p, q))
            for p, q in product(centers, offsets)]


Q7 = groups([(1, 2)])
Q49 = tile(Q7, 7, Q7)
Q343 = tile(Q49, 7, Q7)
FINAL = [(x, y, -x-y) for x, y in zip(sorted(interval(24) - {-1, 1}), FINAL_Y)]


def expand(board, option):
    """The two repeatable steps add 0 or 24 to 343 times the queen count.

    'finish' is the optional final step that adds 4 to 49 times the count.
    """
    r = len(board) // 2
    other = [p for p in board if p != ZERO]
    if option == 'finish':
        size, pattern, center, rim = 49, Q49, FINAL, [(0, 1)]
    else:
        assert option in (0, 24)
        size, pattern = 343, Q343
        center = groups(PATCH if option else FULL)
        rim = RIM if option else []
    R = size * r + size // 2 + 2 * len(rim)
    edge = [p for i, j in rim for p in orbit((R-i, j-R, i-j))]
    return tile(other, size, pattern) + center + edge


def properties(r, board):
    check(board, interval(r), {1, r, r+1})
    points = set(board)
    assert ZERO in points
    assert all((-y, -z, -x) in points for x, y, z in points)


def main():
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    seed = groups(SEED)
    properties(39, seed)
    for m, block, cap in [(49, Q49, 40), (343, Q343, 285)]:
        for values in check(block, interval(m//2)):
            assert len({x % m for x in values}) == m
            assert max(map(abs, values)) <= cap
    check(groups(FULL), interval(171), {1})
    missing = {j-i for i, j in RIM}
    assert len(missing) == 6
    check(groups(PATCH), interval(171) - missing - {-x for x in missing}, {1})
    check(FINAL, interval(24) - {-1, 1})
    assert sorted(v for pair in RIM for v in pair) == list(range(12))
    assert len({i+j for i, j in RIM}) == 6
    offsets = [d for i, j in RIM for d in (i-2*j, j-2*i)]
    assert len(set(offsets)) == 12 and {0, 1}.isdisjoint(offsets)
    assert min(offsets) == -20 and max(offsets) == 7
    for option in (0, 24):
        board = expand(seed, option)
        R = 343*39 + 171 + option//2
        properties(R, board)
        print(f"Verified the expansion at side {R+1} with {len(board)} queens.")
    check(expand(seed, 'finish'), interval(49*39 + 26))
    print("Verified the final step at side 1938 and all fixed templates.")


if __name__ == '__main__':
    main()
