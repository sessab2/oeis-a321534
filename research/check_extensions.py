"""Check the exact extension count and the construction on small examples."""
from math import gcd
from itertools import combinations, permutations
from fractions import Fraction
from functools import lru_cache


@lru_cache(None)
def mobius(d):
    # Sum of mu over divisors of d is one for d=1 and zero otherwise.
    return 1 if d == 1 else -sum(mobius(t) for t in range(1, d) if d % t == 0)


def count(d, c, length):
    # Number of k in 1..length such that c+2k is zero mod d.
    if d == 1:
        return length
    first = (-c * ((d+1)//2)) % d or d
    return (length-first)//d + 1


def gain(n, p, q):
    return sum(mobius(d) * count(d, n+p-1, q) * count(d, n-p-1, p)
               for d in range(1, p+q, 2))


def direction(u, v):
    a, b = sorted((abs(u[0]-v[0]), abs(u[1]-v[1])))
    g = gcd(a, b)
    return a//g, b//g


def directions(board):
    return {direction(u, v) for u, v in combinations(board, 2)}


def cross(n, p, q):
    left = [(-i, n+i-1) for i in range(1, p+1)]
    right = [(n-1+j, n+p+j-1) for j in range(1, q+1)]
    all_cells = left + right + [(i, i) for i in range(n)]
    assert sorted(x for x, y in all_cells) == list(range(-p, n+q))
    assert sorted(y for x, y in all_cells) == list(range(n+p+q))
    result = [direction(u, v) for u in left for v in right
              if gcd(v[0]-u[0], v[1]-u[1]) == 1]
    assert len(result) == len(set(result)) == gain(n, p, q)
    assert all(b >= n+1 for a, b in result)
    return len(result)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit("Run without Python optimization")
    checked = 0
    for n in range(2, 65):
        h = Fraction(1)
        for r in range(3, 2*n+1):
            h += Fraction(1, r-1)
            p = min(range(2-n%2, n+1, 2), key=lambda p: abs(2*p-r))
            assert 1 <= p <= n and abs(2*p-r) <= 2
            g = cross(n, p, r-p)
            # Since pi > 3, this rational check implies the weaker bound in the note.
            assert g >= Fraction(2*r*r, 9) - r*h - 2*r - 1
            checked += 1
    print(checked, 'extensions agreed with the inclusion-exclusion count.')
    for n in range(2, 1001):
        t = sum(gcd(k, n) > 1 and gcd(k+1, n) > 1 for k in range(n))
        phi, both, m = n, n, n
        for p in range(2, n+1):
            if m % p == 0:
                while m % p == 0:
                    m //= p
                phi = phi//p * (p-1)
                both = both//p * (p-2)
        assert t == n - 2*phi + both
    print("Boundary count formula checked for orders 2 through 1000.")
    total = 0
    for n in range(1, 9):
        for perm in permutations(range(n)):
            old = list(enumerate(perm))
            before = directions(old)
            assert len(directions(old + [(-1, n), (n, n+1)])) > len(before)
            boundary = (perm[0], perm[-1], perm.index(0), perm.index(n-1))
            free = any(gcd(k, n) == 1 or gcd(k+1, n) == 1 for k in boundary)
            gains = {direction(c, u) for x in (-1, n) for y in (-1, n)
                     for c in [(x,y)] for u in old} - before
            assert free == any(b == n for a, b in gains)
            if n in (2, 3, 5, 7):
                corners = [(x,y) for x in (-1,n) for y in (-1,n)]
                ext = [directions(old + [c]) - before for c in corners]
                if max(map(len, ext)) == 1:
                    a,b,c,d = boundary
                    assert a == c and b == d and a+b == n-1
                    unique = 0
                    for (x,y), new in zip(corners, ext):
                        opposite = (n-1 if x == -1 else 0, n-1 if y == -1 else 0)
                        unique += bool(new) and opposite not in old
                    assert unique >= 2
            total += 1
    print(total, 'boards passed the two-step and edge-position checks.')
