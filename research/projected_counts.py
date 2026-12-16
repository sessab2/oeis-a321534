"""Exact distribution of selected direction counts among completions.
Run python3 projected_counts.py for a small independent verification.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, permutations
from math import factorial, gcd


def direction(p, q):
    a, b = sorted(abs(x-y) for x,y in zip(p,q))
    g = gcd(a,b)
    return a//g, b//g


def all_dirs(board):
    return {direction(x,y) for x,y in combinations(board,2)}


def directions(n):
    return {(a,q) for q in range(1,n) for a in range(1,q+1) if gcd(a,q)==1}


def projected(n, fixed, wanted):
    """Return exact projected histogram and search diagnostics, zero-based cells."""
    fixed = tuple(fixed)
    X = sorted(set(range(n)) - {x for x,_ in fixed})
    Y = sorted(set(range(n)) - {y for _,y in fixed})
    r = n-len(fixed)
    assert len(X)==len(Y)==r
    known = all_dirs(fixed) & wanted
    labels = {d:1<<i for i,d in enumerate(sorted(wanted-known))}
    cells = [(x,y) for x in X for y in Y]
    base = dict.fromkeys(cells,0)
    for z in cells:
        for p in fixed:
            base[z] |= labels.get(direction(z,p),0)
    edges = []
    for u,v in combinations(cells,2):
        if u[0]==v[0] or u[1]==v[1]:
            continue
        d = labels.get(direction(u,v),0)
        if d and not ((base[u]|base[v]) & d):
            edges.append((u,v,d))

    stats=Counter()
    def solve(X,Y,A,E):
        if not E:
            stats['permanents']+=1
            @lru_cache(None)
            def perm(cols):
                i = len(X)-bin(cols).count('1')
                if not cols:
                    return Counter({0:1})
                ans=Counter()
                remaining = cols
                while remaining:
                    b=remaining & -remaining
                    remaining -= b
                    z=(X[i],Y[b.bit_length()-1])
                    if z in A:
                        mask=A[z]
                        for d,c in perm(cols^b).items():
                            ans[d|mask]+=c
                return ans
            res = perm((1<<len(Y))-1)
            stats['states']+=perm.cache_info().currsize
            return res
        degree=Counter(z for u,v,_ in E for z in [u,v])
        z=degree.most_common(1)[0][0]
        A0=A.copy()
        del A0[z]
        E0=[e for e in E if z!=e[0] and z!=e[1]]
        ans=solve(X,Y,A0,E0)
        A1={u:d for u,d in A0.items() if u[0]!=z[0] and u[1]!=z[1]}
        for u,v,d in E:
            if u==z and v in A1: A1[v]|=d
            if v==z and u in A1: A1[u]|=d
        E1=[(u,v,d) for u,v,d in E0 if u in A1 and v in A1 and not ((A1[u]|A1[v]|A[z])&d)]
        inc=solve([x for x in X if x!=z[0]],[y for y in Y if y!=z[1]],A1,E1)
        for mask,c in inc.items():
            ans[mask|A[z]]+=c
        return ans

    hist=Counter()
    for d,c in solve(X,Y,base,edges).items():
        hist[len(known)+bin(d).count('1')]+=c
    assert sum(hist.values())==factorial(r)
    return hist,stats


if __name__=='__main__':
    for n in range(3,8):
        D = directions(n)
        hist,_ = projected(n,(),D)
        direct = Counter(len(all_dirs(list(enumerate(p)))) for p in permutations(range(n)))
        assert hist == direct
        print('full',n,dict(sorted(hist.items())))

    n=18
    fixed=tuple(enumerate([0,2,15,1,17,14,16]))
    X=range(7,18)
    Y=range(3,14)
    D=directions(n)
    seen=all_dirs(fixed)
    W={d for d in D if d[1]>=13}
    assert len(D-W)==46 and len(W & seen)==7
    slot=0
    for q in range(1,n):
        cap=sum(d[1]==q for d in D)
        if 2*q>=n:
            pending=sum(x in U or (x+q) in U for U in [X,Y] for x in range(n-q))
            cap=min(cap,pending+sum(d[1]==q for d in seen))
        slot+=cap
    assert slot==71
    alpha=[0]*6+[1,2,3,3,4]
    beta=[2,1]+[0]*8+[1]
    for x in X:
        for y in Y:
            gain={direction((x,y),p) for p in fixed} & (W-seen)
            assert len(gain)<=alpha[x-7]+beta[y-3]
    dual=len(D-W)+len(W & seen)+sum(alpha)+sum(beta)
    assert dual==70
    hist,stats=projected(n,fixed,W)
    exact=len(D-W)+max(hist)
    assert exact==68 and hist[22]==1242
    print('projected',n,dict(sorted(hist.items())),dict(stats))
    print('upper bounds from slots, potentials, projection:',slot,dual,exact)
