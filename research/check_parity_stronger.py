"""Exact rational audit of the numerical margins in parity_stronger.md.

The asymptotic arguments appear in the proof. This script checks only its
finite products, density margins and last contradiction.
"""
from fractions import Fraction as F
from math import prod

primes = [p for p in range(3, 101, 2) if all(p % d for d in range(2, p))]
small = [p for p in primes if p <= 13]
M = prod(small[:-1])
r = prod(1 - F(1, p) for p in small[:-1])
assert M == 1155 and r == F(480, M)

assert F(1,2)*(1-F(1,2)*F(5,16)*F(3,4)) < F('.442')
odd = F(1, 2) - F('.442')/2 * prod(1 - F(1, p*p) for p in small)
assert odd > F('.3178')
assert odd - F('.01') > F('.3075') > 2 * (1 - F('.8465'))
tail = F(1, 200)
cut = F('.02')
gamma = F('32e-6')
density = F(1, 2) * prod(1 - F(2, p) for p in primes)
assert density > F('.019')
assert density * F('.0035') * (1 - 2 * tail / cut) > gamma
assert F('.9965') - F('.15') == F('.85') - F('.0035') == F('.8465')

hlo, hhi = F('.148'), F('.150')
q_density = ((hhi-hlo) / (2*M) * prod(1 - F(1, p) for p in primes if p > 11)
             * (1 - tail/cut))
assert q_density > F('3e-7')
assert F(3, 8) * (1 - cut) * r > F('.1527') > F('.1525')
assert F(1, 4) * (1 - cut) * r > F('.09')
assert r / 2 < F('.208')
odd_upper = r / 2 * (1 - F(5, 16) * (1 - F(1, 24)))
assert odd_upper < F('.146')
assert min(F('.1525') - hhi, F('.09'), hlo-F('.146'), 2*hlo-F('.208')) > F('.0015')
loss = F('1e-10')
assert 6*loss/gamma < F('2e-5') < 2*gamma/3
assert (F('.0015') - F('2e-5')) * F('3e-7') > 2*loss
print('All rational margins pass.')
for name, value in [('odd candidates', odd), ('neighbor density', density),
                    ('Q density lower bound', q_density), ('odd labels upper bound', odd_upper)]:
    print(f'{name} = {float(value):.12g}')
