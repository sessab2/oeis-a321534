#!/usr/bin/env python3
"""Reproduce the finite statements in EightImages.tex, with exact integers.

Python 3.9+ and its standard library suffice. The only input is the
list of 159 permutations embedded in the companion A321534.lean.
"""
import re
from itertools import combinations, permutations
from math import gcd, isqrt
from pathlib import Path

if not __debug__:
    raise SystemExit("Run without -O. The assertions are part of the checks.")

def score(p):
    directions = set()
    for i,j in combinations(range(len(p)),2):
        a,q = sorted((j-i, abs(p[j]-p[i])))
        d = gcd(a,q)
        directions.add((a//d,q//d))
    return len(directions)

def images(p):
    n = len(p)
    inverse = tuple(p.index(y) for y in range(n))
    return {v for u in (p,p[::-1],inverse,inverse[::-1])
            for v in (u, tuple(n-1-y for y in u))}

for n,best,symmetric in [(4,4,3),(5,6,4),(6,8,7),(7,11,8),(8,14,12)]:
    pairs = [(score(p),len(images(p))) for p in permutations(range(n))]
    assert max(s for s,m in pairs) == best
    assert max(s for s,m in pairs if m<8) == symmetric < best
    print(f"n={n}  maximum {best}  symmetric maximum {symmetric}")

# Four primes in [49y/50, y] for every real 4000 <= y < 212000.
# For floor(y)=m check p <= m and 50p >= 49(m+1).
last = []
for m in range(3900,212000):
    if all(m % j for j in range(2,isqrt(m)+1)):
        last = (last+[m])[-4:]
    if m>=4000:
        assert len(last)==4 and 50*last[0]>=49*(m+1)
print("Four-prime test passed on every unit interval.")

# The long-digit strings in the witness namespace are just lists of rows.
src = Path(__file__).with_name("A321534.lean").read_text(encoding="utf-8")
src = src.split("namespace RookWitnesses\n",1)[1].split("end RookWitnesses",1)[0]
samples = [tuple(map(int,s.split(','))) for s in re.findall(r'"([0-9][0-9,]+)"',src)]
assert len(samples)==159
scores = []
for p in samples:
    assert sorted(p)==list(range(len(p)))
    scores.append((len(p),score(p)))
print(f"{len(scores)} permutations and their scores recomputed.")

phi = [sum(gcd(a,q)==1 for a in range(q)) for q in range(4001)]
def half(n):
    return sum(max(0,phi[q]-2*(n-q)-4) for q in range((n+1)//2,n))

def moved(B):
    # If c_1,...,c_j are the j smallest costs, (j-1)r <= sum(c_i)-2.
    costs = sorted(B+2-phi[q]+4*(B-q+1) for q in range(B//2+1,B+1))
    top = B+1
    total = 0
    for j,c in enumerate(costs,1):
        total += c
        if j>=2:
            top = min(top,(total-2)//(j-1))
    return top-top%2

hmargin = min((half(n)-3*(n-1),n) for n in range(54,4001))
assert hmargin[0]==8
print("Minimum half-turn excess and order",hmargin)
bounds = [moved(B) for B in range(4000)]
assert all(r<=132 or 6*r<=B+1 for B,r in enumerate(bounds))
print("For B < 4000, r <= 132 or 6r <= B+1.")
margins = [[],[],[]]
for n in range(9,800):
    w = max(s for m,s in scores if m<=n)
    if n<54:
        bound = sum(min(phi[q],2*((n-q+1)//2)) for q in range(1,n))
        idx = 0
    elif n<150:
        bound = sum(min(phi[q],n-q) for q in range(1,n))
        idx = 1
    else:
        r = max(bounds[:n])
        assert r<n
        bound = 1+r*(2*n-r-2)//4
        if n==257:
            assert r==90 and bound==9496 and (245,9497) in scores
        idx = 2
    margins[idx].append((w-bound,n))
assert [min(a)[0] for a in margins]==[2,15,1]
print("Minimum witness margins and orders", [min(a) for a in margins])
print("All finite checks for EightImages.tex passed.")
