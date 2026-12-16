"""Verify finite examples for BalancedKings.pdf using Python 3.9+."""
from fractions import Fraction
from itertools import permutations
from math import factorial, prod

# These comparison data are inputs, not output from the asymptotic formula.
# First index in each row is n=4k.
# https://oeis.org/A002464, https://oeis.org/A389766,
# https://oeis.org/A389770, https://oeis.org/A387098 (comments for n=17).
counts = {
    1: [2, 14, 90, 646, 5242, 47622, 479306, 5296790, 63779034, 831283558,
        11661506218, 175203184374, 2806878055610, 47767457130566, 860568917787402,
        16362838542699862, 327460573946510746, 6880329406055690790,
        151436547414562736234, 3484423186862152966838],
    2: [2, 664, 146510, 31197434, 6798881226, 1567979086356, 390673279156006,
        106280659533411296, 31714093249071901942],
    3: [2, 42732, 596777194, 8095998115214],
    4: [2, 3758020],
}


def probability(n, k, value):
    return Fraction(factorial(k)**(2*n)*value, factorial(n*k))


def check_series():
    for k in range(1, 51):
        d = 3*k-1
        t = d*(d-1)-2*k*k
        mean = Fraction(d*d, 2)
        matching = -mean*(1-Fraction(4*k*k, d)) - (2-Fraction(2, d))*mean**2
        path = Fraction(d*d*(d-1)**2, 2)
        triangle = -Fraction(t*t, 6)
        c = Fraction(4*d*k*k - d**3, 2) - Fraction(t*t, 6)
        assert matching+path+triangle == c
        assert (c == 0 if k == 1 else c < 0)
    print("First-order correction agrees with the sum over shapes for k = 1 through 50.")


def check_conflicts():
    for k in range(1, 7):
        for n in (4, 7, 12):
            N = n*k
            adj = [{y for y in range(N) if x != y and abs(x//k-y//k) <= 1}
                   for x in range(N)]
            d = 3*k-1
            assert sum(map(len, adj)) == N*d - 2*k*k
            for x in range(k, N-k):
                assert len(adj[x]) == d
                assert sum(len(adj[y] & adj[x]) for y in adj[x]) == d*(d-1)-2*k*k
    print("Slot graph edge and triangle counts checked.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    a = [1, 1, 0, 0]
    for n in range(4, 201):
        a.append((n+1)*a[-1]-(n-2)*a[-2]-(n-5)*a[-3]+(n-3)*a[-4])
        if n >= 5:
            assert a[n] > n*a[n-1]
        if n <= 9:
            direct = sum(all(abs(x-y) != 1 for x, y in zip(p, p[1:]))
                         for p in permutations(range(n)))
            assert direct == a[n]
    assert counts[1] == a[4:24]
    print("k = 1 recurrence matches direct counts through n = 9 and OEIS through 23.")
    for k, row in counts.items():
        for n, (x, y) in enumerate(zip(row, row[1:]), start=4*k):
            assert probability(n+1, k, y) > probability(n, k, x)
            assert factorial(k)**2*y > x*prod(range(n*k+1, n*k+k+1))
        print("Strict increase on tabulated sizes", 4*k, "through", 4*k+len(row)-1,
              "for k =", k)
    check_conflicts()
    check_series()
