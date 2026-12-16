"""External check of the embedded examples, using Python integer arithmetic only.
This does not check any Lean theorem or prove the argument for arbitrary n."""
import re
from itertools import permutations,combinations
from pathlib import Path

if not __debug__:
    raise SystemExit("Run Python with assertions enabled.")

from math import gcd,isqrt
R = Path(__file__).resolve().parent

def score(p):
    dirs = set()
    for i,j in combinations(range(len(p)),2):
        x,y = sorted((j-i, abs(p[i]-p[j])))
        d = gcd(x,y)
        dirs.add((x//d,y//d))
    return len(dirs)

def imgs(p):
    n = len(p)
    t = tuple(p.index(i) for i in range(n))
    return {s for u in (p,p[::-1],t,t[::-1]) for s in (u,tuple(n-1-i for i in u))}

for n,best,raw,reps in [(4,4,8,1),(5,6,16,2),(6,8,168,21),(7,11,88,11),(8,14,592,74)]:
    scores = [(p,score(p)) for p in permutations(range(n))]
    assert max(s for p,s in scores)==best
    winners = [p for p,s in scores if s==best]
    assert all(len(imgs(p))==8 for p in winners)
    assert len(winners)==raw and len(set(min(imgs(p)) for p in winners))==reps
print('Orders 4-8: scores, counts and orbit sizes confirmed.')
p = list(map(int,re.search(r'"([0-9][0-9,]+)"', (R/'RookIntervals.lean').read_text()).group(1).split(',')))
x=3872
for q in p:
    assert x<q and 128*q<=129*x and q<=250000
    assert all(q%d for d in range(2,501))
    x=q
assert x>=205216
print(f'Prime chain: {len(p)} links from 3872 to {x}.')
samples = [tuple(map(int,line.split(','))) for line in re.findall(r'"([0-9][0-9,]+)"',(R/'RookWitnesses.lean').read_text())]
assert len(samples)==159
for p in samples:
    assert sorted(p)==list(range(len(p)))
scores = {len(p):score(p) for p in samples}
phi = [sum(gcd(a,q)==1 for a in range(q)) for q in range(150)]
cuts = [(int(t),int(r)) for t,r in re.findall(r'if n ≤ (\d+) then (\d+)',(R/'RookBounds.lean').read_text().split('def cut (n : Nat) :=')[1].split('theorem')[0])] + [(799,132)]
def cap(n):
    if n<54: return sum(min(phi[q],n-q+(n-q)%2) for q in range(n))
    if n<150: return sum(min(phi[q],n-q) for q in range(n))
    r = next(r for t,r in cuts if n<=t)
    return 1+r*(2*n-r-2)//4
margin, closest = min((max(v for m,v in scores.items() if m<=n)-cap(n),n) for n in range(9,800))
assert margin>0
print(f'Orders 9-799: {len(samples)} examples, minimum margin {margin} at n={closest}.')
