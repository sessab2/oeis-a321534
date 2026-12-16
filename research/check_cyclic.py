"""Finite tests for CyclicLimit.md. Standard library only, Python 3.9+."""
from fractions import Fraction as F
from itertools import permutations, combinations
from math import gcd


def not_long_count(n):
    return sum(4*(n-a)*(n-b) >= n*n and gcd(a,b)==1
               for b in range(1,n) for a in range(1,b+1))


def inspect(rows, short):
    n = len(rows)
    assert sorted(rows)==list(range(n))
    labels = set()
    modular = set()
    long_pairs = 0
    for i, j in combinations(range(n),2):
        a,b = j-i, rows[j]-rows[i]
        modular.add((a,b%n))
        modular.add((n-a,(-b)%n))
        a,b = sorted((a,abs(b)))
        d = gcd(a,b)
        labels.add((a//d,b//d))
        if d==1 and 4*(n-a)*(n-b)<n*n:
            long_pairs += 1
    score = len(labels)
    excess = n*(n-1)-len(modular)
    assert score <= short + long_pairs
    assert excess >= n-1
    return score, excess, short + long_pairs


def lempel(p):
    n=p-1
    for g in range(2,p):
        logs = {pow(g,i,p):i for i in range(n)}
        if len(logs)==n:
            break
    assert len(logs)==n
    return [(logs[(1-pow(g,i,p))%p]+n//2)%n if i else n//2 for i in range(n)]


def constant():
    # Alternating arctangent series and the positive expansion of 4*atanh(1/3).
    def atan(k):
        s = sum(F((-1)**i, (2*i+1)*k**(2*i+1)) for i in range(20))
        return s, s+F(1,41*k**41)
    a,b = atan(5)
    c,d = atan(239)
    pi_lo,pi_hi=16*a-4*d, 16*b-4*c
    l = sum(F(4,(2*i+1)*3**(2*i+1)) for i in range(20))
    h = l + F(4,41*3**41)*F(9,8)
    lo = 3*(F(13,16)-h/8)/pi_hi**2
    hi = 3*(F(13,16)-l/8)/pi_lo**2
    assert F("0.194297515548686") < lo < hi < F("0.194297515548687")
    print("0.194297515548686 < C_cyc < 0.194297515548687")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    constant()
    for n in range(1,9):
        short = not_long_count(n)
        best = max(inspect(p,short)[0] for p in permutations(range(n)))
        assert best==(0,1,2,4,6,8,11,14)[n-1]
    print("Finite inequality passed for every permutation through order 8.")
    print("n  score  repetitions  bound")
    for p in (5,11,41,101,251,503):
        n=p-1
        s,e,b=inspect(lempel(p),not_long_count(n))
        assert e<=2*(n-1)
        print(n,s,e,b)
