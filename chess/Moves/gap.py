"""Reproduce the finite part of RunnerUp.pdf using exact arithmetic."""
from fractions import Fraction
from itertools import combinations


def check(n, limit):
    N = n-1
    inside = [(x, y) for x in range(1, N) for y in range(1, N)]
    edge = [(x, y) for x in range(n) for y in range(n)
            if x in (0, N) or y in (0, N)]

    def shortening(x, y, p, q):
        """Ray index and decrease in distance if (p,q) is first from (x,y)."""
        if x == p or y == q:
            return (0, N - abs(x-p) - abs(y-q))
        if x-y == p-q:
            return (1, N - abs(x-y) - abs(x-p))
        if x+y == p+q:
            return (2, N - abs(x+y-N) - abs(x-p))
        return None

    rays = {}
    for queen in inside:
        rays[queen] = []
        for i, hole in enumerate(edge):
            hit = shortening(*hole, *queen)
            if hit is not None:
                ray, saved = hit
                rays[queen].append((3*i + ray, saved))

    # With no interior queens, the two diagonal distances at a noncorner
    # add to N. The perpendicular also has distance N.
    base = [4-N if x in (0, N) and y in (0, N) else 8-2*N for x, y in edge]

    def max_gain(queens):
        by_ray = {}
        for queen in queens:
            for key, delta in rays[queen]:
                if delta > by_ray.get(key, 0):
                    by_ray[key] = delta
        gains = base.copy()
        for key, delta in by_ray.items():
            gains[key//3] += delta
        return sum(max(x, 0) for x in gains)

    for k in range(1, limit+1):
        bound = 8*k - max(max_gain(p) for p in combinations(inside, k))
        print(n, k, bound)
        assert bound >= min(n-5, 5)


def weight_check(n):
    N = n-1

    def w(t):
        if t == 1:
            return -1
        if t == N:
            return 2
        return max(0, Fraction(4*(t-3), N-3))

    def a(t):
        return 2 - w(t) - w(N-t)

    def cost(x, y):
        lines = [(a(y), x, N-x), (a(x), y, N-y),
                 (w(N-y+x), x, N-y), (w(x+y), x, y)]
        return sum(max(0, t+2-d) for t, i, j in lines for d in (i, j))

    assert all(w(t) <= t-2 for t in range(1, N+1))
    assert all(a(t) < n-3 for t in range(1, N))
    return max(cost(x, y) for x in range(1, N//2+1) for y in range(x, N//2+1))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    for n, k in [(7, 6), (8, 2), (9, 3), (10, 2), (11, 2)]:
        check(n, k)
    for n in (10, 11):
        c = weight_check(n)
        print("Maximum weighted cost", n, c)
        assert 3*(8-c) >= 5
    for n in range(12, 61):
        assert weight_check(n) <= 6
    print("All additional cost checks passed through order 60.")
