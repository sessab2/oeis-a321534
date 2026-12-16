"""Directly check the supplied optimal representatives and their images.

This checks witnesses, orbit sizes and non-overlap. Completeness and
optimality require the exhaustive search in enumerate_rooks.cpp.
Rows are one-based. Each line is a permutation, a bar and the orbit size.
"""
from fractions import Fraction
from itertools import combinations
from pathlib import Path


def require(test, label):
    if not test:
        raise ValueError("Failed check for " + str(label))


def images(p):
    # Apply four rotations and their mirror images to point coordinates.
    n = len(p)
    points = set(enumerate(p, 1))
    result = set()
    for _ in range(4):
        result.add(tuple(sorted(points)))
        result.add(tuple(sorted((x, n+1-y) for x, y in points)))
        points = {(y, n+1-x) for x, y in points}
    return result


def directions(board):
    slopes = set()
    for (x, y), (u, v) in combinations(board, 2):
        slope = Fraction(abs(x-u), abs(y-v))
        slopes.add(min(slope, 1/slope))
    return len(slopes)


seen = set()
values = set()
count = 0
n = 4
for line in Path(__file__).with_name('representatives.txt').read_text().splitlines():
    if line.startswith('n='):
        require(len(values) == 1, (n, "different scores"))
        summary = f"n={n} best={values.pop()} placements={len(seen)} orbits={count}"
        require(line == summary, line)
        print(summary)
        seen.clear()
        n += 1
        count = 0
    else:
        data, size = line.split('|')
        p = tuple(map(int, data.split()))
        require(sorted(p) == list(range(1, n+1)), p)
        orbit = images(p)
        require(len(orbit) == int(size) and seen.isdisjoint(orbit), p)
        require(tuple(enumerate(p, 1)) == min(orbit), p)
        seen.update(orbit)
        values.add(directions(tuple(enumerate(p, 1))))
        count += 1
require(n == 19 and count == 0, "missing or extra records")
