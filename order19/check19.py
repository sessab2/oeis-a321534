"""Check the order-19 witnesses quickly. Pass --full to repeat both searches."""
from fractions import Fraction
from itertools import combinations
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import sys

root = Path(__file__).resolve().parent


def require(ok, why):
    if not ok:
        raise SystemExit(why)


def images(rows):
    board = set(enumerate(rows, 1))
    out = set()
    for _ in range(4):
        for reflection in (False, True):
            out.add(tuple(y if not reflection else 20-y for x,y in sorted(board)))
        board = {(y, 20-x) for x,y in board}
    return out


def score(rows):
    directions = set()
    for (i,a), (j,b) in combinations(enumerate(rows), 2):
        s = Fraction(abs(b-a), j-i)
        directions.add(min(s, 1/s))
    return len(directions)


def witnesses():
    records = (root / 'representatives19.txt').read_text().splitlines()
    require(records[-1] == 'n=19 best=80 placements=24 orbits=3', 'Unexpected summary')
    seen = set()
    for line in records[:-1]:
        values, count = line.split('|')
        p = tuple(map(int, values.split()))
        require(sorted(p) == list(range(1,20)), 'Illegal placement')
        orbit = images(p)
        require(len(orbit) == int(count) == 8 and p == min(orbit), 'Orbit error')
        require(seen.isdisjoint(orbit), 'Orbit overlap')
        require(all(score(q) == 80 for q in orbit), 'Wrong score')
        seen.update(orbit)
    require(len(seen) == 24, 'Missing placement')
    print('Verified 24 distinct placements with 80 directions in 3 orbits.', flush=True)
    return records


def searches(expected):
    with TemporaryDirectory() as d:
        def build(stem):
            exe = str(Path(d) / stem)
            subprocess.run([os.environ.get('CXX', 'c++'), '-O3', '-std=c++17',
                            str(root / (stem+'.cpp')), '-o', exe], check=True)
            return exe

        def run(*args):
            print('Running', Path(args[0]).name, *args[1:], flush=True)
            return subprocess.check_output(args, text=True).splitlines()

        first = build('rook19')
        require(run(first, '--higher') == ['No board scores 81 or more.'], 'Upper bound failed')
        require(run(first) == expected, 'First search differs from the expected list')
        second = build('independent19')
        require(run(second, '81') == ['n=19 threshold=81 placements=0 orbits=0'],
                'Independent upper bound failed')
        require(run(second, '80') == expected[:-1] + ['n=19 threshold=80 placements=24 orbits=3'],
                'Independent search differs from the expected list')
    print('Both exhaustive searches agree at both thresholds.')


if __name__ == '__main__':
    require(sys.argv[1:] in ([], ['--full']), 'Usage: python3 check19.py [--full]')
    rows = witnesses()
    if len(sys.argv) > 1:
        searches(rows)
