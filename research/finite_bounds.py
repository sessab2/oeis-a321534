"""Exact optimized two-coordinate bounds. Python 3.9+ standard library."""
from itertools import combinations_with_replacement
from math import gcd
from pathlib import Path
from csv import reader

def bounds(n):
    # Bits index primitive directions, one bit per attainable label in principle.
    # A label is covered when at least one of its coordinates is a selected gap.
    covered = [0] * n
    d = 0
    for a,q in combinations_with_replacement(range(1,n),2):
        if gcd(a,q)==1:
            covered[a] |= 1<<d
            covered[q] |= 1<<d
            d += 1
    def visit(h,chosen,mask,cost):
        if h==n:
            return cost+d-bin(mask).count('1'), chosen
        return min(visit(h+1,chosen,mask,cost),
                   visit(h+1,chosen+(h,),mask|covered[h],cost+2*(n-h)))
    return visit((n+1)//2,(),0,0)

if __name__=='__main__':
    print("n    M(n)    U(n)    optimal gap set (one minimizer)")
    with (Path(__file__).resolve().parent.parent/'order19'/'counts4-19.csv').open() as f:
        data=reader(f)
        next(data)
        for row in data:
            n,m,b,r = map(int,row)
            u,H=bounds(n)
            assert b==8*r and m<=u
            print(f"{n:2}   {m:3}     {u:3}     {H}")
    assert (n,m,b,r,u)==(19,80,24,3,82)
