"""Verify the finite diagonal cases and compare the first scores independently."""
from collections import Counter
from csv import reader
from fractions import Fraction
from itertools import combinations, permutations
from pathlib import Path
from math import gcd
from subprocess import check_output, check_call
from tempfile import TemporaryDirectory
from argparse import ArgumentParser
import sys

HERE = Path(__file__).resolve().parent

def radii(n):
    return list(range(1, n, 2) if n % 2 == 0 else range(1, n//2 + 1))

def predicted(n):
    R = radii(n)
    return len(R) - max(sum(a < r and r*r % a == 0 and r*r//a in R for a in R) for r in R)

def colorings(n):
    """Return minimum crossing counts among singleton and nonsingleton cuts."""
    R = radii(n)
    m = len(R)
    edges = [(1 << i, 1 << j, Fraction(R[i], R[j])) for i, j in combinations(range(m), 2)]
    best = [m*m, m*m]
    for bits in range(1, 1 << (m - 1)):
        k = bin(bits).count('1')
        kind = int(1 < k < m - 1)
        distinct = {label for i, j, label in edges if bool(i & bits) != bool(j & bits)}
        best[kind] = min(best[kind], len(distinct))
    assert best[0] == predicted(n)-1 and best[1] > best[0]
    return best

def scores(n):
    gap = {(a,b): Fraction(min(a,b), max(a,b)) for a in range(1,n) for b in range(1,n)}
    def score(p):
        return len({gap[i-j, abs(p[i]-p[j])] for i in range(n) for j in range(i)})
    return score

def check_simple():
    for n in range(4,22):
        d, e = colorings(n)
        if max(radii(n)) < 11 and n >= 8:
            print("R =", radii(n), "  singleton", d, " other", e)
    for n in range(4,51):
        score = scores(n)
        p = list(range(n))
        low = n*n
        for i, j in combinations(range(n), 2):
            p[i], p[j] = p[j], p[i]
            low = min(low, score(p))
            p[i], p[j] = p[j], p[i]
        assert low == min(predicted(n), predicted(n+1))
    print("Diagonal cuts checked through order 21. Single swaps checked through order 50.")
    with (HERE/'results.csv').open() as stream:
        records = list(reader(stream))[1:]
    for n, data in enumerate(records, 4):
        k, d, e, s, winners, *counts = map(int,data)
        assert k==n and (d,e)==(predicted(n), predicted(n+1)) and s==min(d,e)
        if n <= 9:
            c = Counter(map(scores(n), permutations(range(n))))
            assert c[1] == 2 and min(set(c)-{1}) == s and c[s]==winners
            assert [c[j] for j in range(2,8)]==counts
    assert len(records) >= 24
    print("All permutations through order 9 agree with the saved table.")

def check_search():
    with TemporaryDirectory() as tmp:
        binary = str(Path(tmp)/'search')
        check_call(['c++','-std=c++17','-O3',str(HERE/'search.cpp'),'-o',binary])
        table = (HERE/'results.csv').read_text()
        last = table.splitlines()[-1].split(',')[0]
        result = check_output([binary,last],text=True)
        assert table == result
        print("Full C++ enumeration through order", last, "matches the saved table.")

if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('--full',action='store_true',help='rebuild and run C++ search')
    args=parser.parse_args()
    if not __debug__:
        sys.exit('Run with assertions enabled.')
    check_simple()
    if args.full:
        check_search()
