"""Reproduce the numerical illustrations in the written asymptotic proof."""
from itertools import combinations, groupby
from math import comb, exp, fsum, log, lgamma, sqrt
from pathlib import Path
from check_row_kings import constant

root = Path(__file__).resolve().parent


def direct(k):
    """Count the weight of every marked run by enumerating the words."""
    value = 0
    for positions in combinations(range(2*k), k):
        word = [0]*(2*k)
        for j in positions:
            word[j] = 1
        for _, run in groupby(word):
            value += (len(list(run))+1)**(2*k)
    return value


def marked(k):
    return 2*(k+1)*sum(comb(2*k-l-1,k-1)*(l+1)**(2*k) for l in range(1,k+1))


def normalized_weight(k,c):
    """Use logs to avoid overflow. Float output is only illustrative."""
    return 2*(k+1)/k * fsum(
        exp(lgamma(2*k-l)-lgamma(k)-lgamma(k-l+1)
            + 2*k*log((l+1)/k)-k*log(c)) for l in range(1,k+1))


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run Python with assertions enabled.')
    a,c = constant()
    prefactor = 2*exp(2/a)/sqrt(1+2*(2-a)*(1-a)/a**2)
    print(f'Maximizer {a:.12f}, rate {c:.12f}, prefactor {prefactor:.12f}')
    for k in range(1,10):
        assert direct(k) == marked(k)
    print('All marked-run sums agree through k=9.')
    print('k, normalized actual count, normalized marked-run weight')
    for row in (root/'walks.txt').read_text().splitlines():
        k,u = map(int,row.split())
        scale = k**(2*k+1)*c**k
        assert abs(marked(k)/scale-normalized_weight(k,c)) < 1.e-8
        print(f'{k:6d}  {u/scale:14.6f}   {marked(k)/scale:13.6f}')
    print('Larger k, normalized marked-run weight only')
    for k in (50,100,500,1000,10000,100000):
        print(f'{k:6d}  {normalized_weight(k,c):13.6f}')
