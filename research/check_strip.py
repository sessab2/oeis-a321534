"""Verify the strip bound with rational arithmetic. Python 3.9+ standard library."""
from fractions import Fraction as F
from math import prod, isqrt

def prime(p):
    return all(p % d for d in range(2, isqrt(p)+1))

def check():
    P = [p for p in range(3, 1001, 2) if prime(p)]
    small = [p for p in P if p <= 31]
    def tail(k, j=2):
        return sum(F(1,p**j) for p in P if p>k) + F(1, 1000**(j-1))
    assert F('.8') < prod(1-F(1,p*p) for p in P)-F(1,1000)
    assert prod(1-F(1,p*p) for p in P) < F('.812')
    assert F('.25') * (1-F('.389') * F('.812')) > F('.171')
    assert F('.25') * (1-F('.305') * F('.8')) < F('.19')
    assert F('.01')*(1-F('.2')/(1-F('.04')/F('.15'))) > F('.007')
    assert prod(1-F(1,p) for p in [2]+P if p<=97) > F('.12')
    assert tail(97) < F('.0027')
    assert F('.005')*F('.12')*(1-F('.0027')/F('.016')) > F('.00049')
    assert tail(31) < F('.0071')
    A = F('.162')
    assert prod(1-F(1,p) for p in small) > F('.55')**2
    mass = area = 0
    for mask in range(1 << len(small)):
        S = [p for i,p in enumerate(small) if mask>>i & 1]
        r = prod(1-F(1,p) for p in S)
        if r > F('.55'):
            continue
        density = prod(F(1,p) if p in S else 1-F(1,p) for p in small)/2
        T = tail(2)-sum(F(1,p*p) for p in S)
        V = tail(2,3)-sum(F(1,p**3) for p in S)
        O = r*(1-F('.3875')*(1-T)+V/4)/2
        E = F('.405')*F('.965')*r
        assert r/4 < O
        if O >= min(A,E):
            continue
        m = (O+E)/2
        area += density*((min(m,A)-O)**2+(E-m)**2-max(0,E-max(m,A))**2)/2
        mass += density*(min(A,E)-O)
    area *= 1-F('.0071')/F('.035')
    print('Mass upper bound', float(mass))
    print('Tent area lower bound', float(area))
    assert mass < F('.00017')
    assert area > F('.00000104')
    W = F('.00000070')
    m = W/F('.002')
    assert W/(F('.007')-m) < F('.00011')
    assert W/(F('.00049')-F('.00011')) < F('.00185')
    assert F('.00000104')-F('.00185')*F('.00017') > W
    assert F('.22361540095904') - W < F('.223614701')
    print('All strip checks passed.')

if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Disable Python optimization before running.')
    check()
