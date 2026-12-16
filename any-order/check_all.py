"""Compare the all-orders procedure to independent rational-slope counts."""
import argparse
from fractions import Fraction
from itertools import permutations
from rook_all import solve


def reference(n):
    # Rational slopes from the gaps, folded about the diagonal.
    slopes = {(i, j): Fraction(min(i, j), max(i, j))
              for i in range(1, n) for j in range(1, n)}
    histogram = [0] * (n * (n - 1) // 2 + 1)
    for board in permutations(range(n)):
        s = len({slopes[(i-j, abs(board[i] - board[j]))]
                 for i in range(n) for j in range(i)})
        histogram[s] += 1
    return max((i, count) for i, count in enumerate(histogram) if count)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Use Python without -O.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--long', action='store_true',
                        help='also compare orders 13 and 14 against recorded results')
    args = parser.parse_args()
    assert Fraction(181171418 - 157976241, 10**9)**2 / 2 > Fraction(1, 3718)
    recorded = {10: (23, 144), 11: (28, 24), 12: (33, 24),
                13: (38, 48), 14: (43, 1816)}
    for n in range(1, 15 if args.long else 13):
        expected = reference(n) if n <= 9 else recorded[n]
        value = solve(n)
        assert value == expected, (n, value, expected)
        if n <= 7:
            assert solve(n, cuts=0) == solve(n, cuts=1) == expected
        print(n, *value, flush=True)
    print('All checks passed.')
