"""Independently check all directed line bounds in RunnerAll.lean with integers."""
from itertools import product
from pathlib import Path
import re

STEPS = [(1, 1), (-1, 1), (1, -1), (-1, -1), (1, 0), (-1, 0), (0, 1), (0, -1)]


def lines(n):
    """Visit the lines in storage order, tracing each from its first square."""
    for di, dj in STEPS:
        starts = [(i, j) for i, j in product(range(n), repeat=2)
                  if not (0 <= i-di < n and 0 <= j-dj < n)]
        if di and dj:
            starts.sort(key=lambda p: p[0]-p[1] if di == dj else p[0]+p[1])
        for i, j in starts:
            line = []
            while 0 <= i < n and 0 <= j < n:
                line.append((i, j))
                i, j = i+di, j+dj
            yield line


def check(n, raw):
    paths = list(lines(n))
    assert len(paths) == 12*(n-1)+8
    inside = list(product(range(1, n-1), repeat=2))
    assert len(raw) == len(paths)*len(inside)
    for index, anchor in enumerate(inside):
        cost = dict.fromkeys(product(range(n), repeat=2), 0)
        vacant = cost.copy()
        weights = raw[index*len(paths):(index+1)*len(paths)]
        for ray, w in zip(paths, weights):
            assert w <= 36*max(0, len(ray)-2)
            vacant[ray[0]] -= w
            for k, square in enumerate(ray[1:]):
                vacant[square] += 36
                cost[square] += max(0, w-36*k)
        for p in cost:
            target = 288 if p in inside else 0
            if p == anchor:
                target -= 36*(min(n-5, 5)-1)+1
            else:
                assert vacant[p] <= target, (n, anchor, p)
            assert cost[p] <= target, (n, anchor, p)
    return len(inside)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable assertions.")
    text = Path(__file__).with_name("RunnerAll.lean").read_text()
    tables = re.findall(r'\| (\d+) => "([0-9a-f]+)"', text)
    assert [int(key) for key, _ in tables] == list(range(6, 11))
    total = sum(check(int(key)+1, bytes.fromhex(data)) for key, data in tables)
    print(f"Verified {total} certificates for orders 7 through 11.")
