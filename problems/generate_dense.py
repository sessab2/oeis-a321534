"""Draw a diagonal uncrossed path and check its coordinates independently of Lean.

Run in the problems directory or supply an output filename as the first argument.
The tests use integer determinants, so shallow and steep crossings need no rounding.
"""
from pathlib import Path
import sys


def sweeps(n):
    """Return (even diagonal label, list of visited squares) in walking order."""
    assert n >= 7
    m = n - 3
    lanes = []
    for d in range(-(n-5) + (n-5) % 2, n-7, 2):
        start = (2-d, 2) if d <= -4 else (2, 5+d)
        end = (m, m+d) if d <= -2 else (m-3-d, m)
        p = start
        lane = [p]
        while p != end:
            x, y = p
            p = (x-1, y+2) if (x+y) % 2 == 0 else (x+2, y-1)
            lane.append(p)
            assert sum(p) <= sum(end)
        if d % 4:
            lane.reverse()
        lanes.append((d, lane))
    return lanes


def bridge(u, v, n):
    """Join neighboring endpoints along one side via the outermost row or column."""
    x, y = u
    a, b = v
    if x == a:
        assert x in (2, n-3) and abs(y-b) == 2
        return (0 if x == 2 else n-1, (y+b)//2)
    assert y == b and y in (2, n-3) and abs(x-a) == 2
    return ((x+a)//2, 0 if y == 2 else n-1)


def trail(n):
    route = []
    for _, lane in sweeps(n):
        if route:
            route.append(bridge(route[-1], lane[0], n))
        route.extend(lane)
    return route


def side(p, q, v):
    return (q[0]-p[0])*(v[1]-p[1]) - (q[1]-p[1])*(v[0]-p[0])


def check(n):
    points = trail(n)
    assert len(set(points)) == len(points) == n*n-11*n+30
    assert all(0 <= x < n and 0 <= y < n for x, y in points)
    # A pair of intersecting segments must share a unit square intersecting both
    # bounding boxes. Adjacent segments meet at their common vertex only.
    by_cell = {}
    for p, q in zip(points, points[1:]):
        x, y = p
        a, b = q
        assert sorted((abs(x-a), abs(y-b))) == [1, 2]
        for i in range(min(x, a), max(x, a)):
            for j in range(min(y, b), max(y, b)):
                cell = by_cell.setdefault((i, j), [])
                for u, v in cell:
                    assert side(p,q,u)*side(p,q,v) >= 0 or side(u,v,p)*side(u,v,q) >= 0
                cell.append((p,q))


def draw(path):
    ink, green, orange = "#183c4a", "#006558", "#bb4f1d"
    n = 13
    lanes = sweeps(n)
    parts = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="880" height="370" viewBox="0 0 880 370">',
        '<title>How diagonal sweeps fit together on a 13 by 13 board</title>',
        '<rect width="880" height="370" rx="15" fill="#f7faf9"/>',
        '<g font-family="Arial, Helvetica, sans-serif" text-anchor="middle" font-weight="600">'
    ]
    for panel, (title, footer) in enumerate([
        ("One diagonal sweep", "13 moves"),
        ("Join three sweeps", "Two turns in orange"),
        ("All seven sweeps", "55 moves, 56 squares")
    ]):
        mid = 149 + 291*panel

        def at(p):
            return mid+20*(p[0]-6), 185-20*(p[1]-6)

        def line(route, color):
            coords = " ".join(f"{x},{y}" for x, y in map(at, route))
            if len(route) >= 2:
                parts.append(f'<polyline points="{coords}" stroke="{color}" stroke-width="2.4" '
                             'fill="none" stroke-linejoin="round"/>')

        def mark(p, color, radius):
            x, y = at(p)
            parts.append(f'<circle cx="{x}" cy="{y}" r="{radius}" fill="{color}"/>')

        parts.append(f'<text x="{mid}" y="32" font-size="20" fill="{ink}">{title}</text>')
        parts.append(f'<text x="{mid}" y="348" font-size="17" fill="{green}">{footer}</text>')
        parts.append(f'<rect x="{mid-130}" y="55" width="260" height="260" fill="#edf1ef"/>')
        parts.append(f'<rect x="{mid-90}" y="95" width="180" height="180" fill="white"/>')
        for i in range(-130, 131, 20):
            parts.append(f'<path d="M{mid+i} 55v260 M{mid-130} {185+i}h260" '
                         'stroke="#c5d6d2" stroke-width=".8"/>')
        chosen = [row for d, row in lanes if abs(d+2) <= [0, 2, n][panel]]
        for row in chosen:
            line(row, green)
            for p in row:
                mark(p, green, 2.8)
        for row, nxt in zip(chosen, chosen[1:]):
            apex = bridge(row[-1], nxt[0], n)
            line([row[-1], apex, nxt[0]], orange)
            mark(apex, orange, 3.2)
        for p in [chosen[0][0], chosen[-1][-1]]:
            mark(p, ink, 4.7)
            mark(p, "white", 2.2)
    path.write_text("\n".join(parts + ['</g>', '</svg>', '']), encoding="utf-8")


if __name__ == "__main__":
    for size in (*range(7, 51), 75, 100, 150, 200):
        check(size)
    draw(Path(sys.argv[1]) if len(sys.argv) > 1 else Path(__file__).parent / "figures" / "DiagonalSweeps.svg")
