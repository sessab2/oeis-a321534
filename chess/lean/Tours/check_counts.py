"""Recompute the finite data from the move rules. Python 3.9+, no dependencies."""

from collections import Counter
from itertools import product
from pathlib import Path


def directions(left):
    if left:
        dx, dy = 1, 2
        for _ in range(4):
            yield dx, dy
            dx, dy = -dy, dx
    else:
        for dx, dy in product(range(-2, 3), repeat=2):
            if dx * dx + dy * dy in (1, 2, 5):
                yield dx, dy


def span_counts(left, max_steps):
    """Enumerate outward from the origin, forbidding any repeated square."""
    moves = tuple(directions(left))
    visited = {(0, 0)}
    totals = [Counter() for _ in range(max_steps + 1)]

    def visit(x, y, lo_x, hi_x, lo_y, hi_y):
        steps = len(visited) - 1
        totals[steps][hi_x - lo_x, hi_y - lo_y] += 1
        if steps < max_steps:
            for dx, dy in moves:
                i, j = x + dx, y + dy
                if (i, j) not in visited:
                    visited.add((i, j))
                    visit(i, j, min(lo_x, i), max(hi_x, i), min(lo_y, j), max(hi_y, j))
                    visited.remove((i, j))

    visit(0, 0, 0, 0, 0, 0)
    return totals


def check(source, label, steps, histogram):
    bound = 2 * steps
    if any(max(width, height) > bound for width, height in histogram):
        raise ValueError(f"A{label} has a span larger than {bound}")

    def placements(n):
        return sum(max(0, n - x) * max(0, n - y) * weight
                   for (x, y), weight in histogram.items())

    prefix = [placements(n) for n in range(bound)]
    a = sum(histogram.values())
    b = sum((x + y) * weight for (x, y), weight in histogram.items())
    c = sum((x * y) * weight for (x, y), weight in histogram.items())
    expected = f"def f{label} := closed {prefix} {bound} {a} {b} {c}"
    if expected not in source:
        raise ValueError(f"Counts.lean disagrees with this calculation\n{expected}")

    # Read the numerator of the generating function by taking third differences.
    terms = [0, 0, 0] + [placements(n) for n in range(bound + 3)]
    numerator = [t - 3 * u + 3 * v - w
                 for w, v, u, t in zip(terms, terms[1:], terms[2:], terms[3:])]
    gf = Path(__file__).with_name("Series.lean").read_text(encoding="utf-8").splitlines()
    if f"def num{label} : List Int := {numerator}" not in gf:
        raise ValueError(f"Series.lean disagrees with the numerator of A{label}")
    print(f"A{label}  {a} shapes  {a} n^2 - {b} n + {c}  for n >= {bound}")
    print("  Earlier terms starting with n = 0", prefix)
    print("  Numerator starting with constant term", numerator)


def check_example(histogram):
    """Read the displayed two-jump formula and check each term by its spans."""
    paper = (Path(__file__).resolve().parents[2] / "Tours" / "Tours.tex").read_text(encoding="utf-8")
    actual = Counter()
    for (w, h), count in histogram.items():
        actual[tuple(sorted((w, h)))] += count
    terms = [rf"{count}\pos{{n-{w}}}\pos{{n-{h}}}"
             for (w, h), count in sorted(actual.items(), reverse=True)]
    formula = "F_2(n)=" + "+".join(terms)
    if formula + "," not in paper:
        raise ValueError(f"The example in Tours.tex should read {formula}")


def main():
    source = Path(__file__).with_name("Counts.lean").read_text(encoding="utf-8").splitlines()
    for left, first, max_steps in [(True, 187173, 6), (False, 187851, 5)]:
        counts = span_counts(left, max_steps)
        if left:
            check_example(counts[2])
        for steps in range(2, max_steps + 1):
            check(source, first + steps - 2, steps, counts[steps])


if __name__ == "__main__":
    main()
