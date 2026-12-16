"""Recheck the 61-move witness in Ten.lean and draw both views. Python 3.9+."""
from pathlib import Path
from itertools import combinations
from ast import literal_eval

HERE = Path(__file__).resolve().parent
INK, GREEN, ORANGE = "#183c4a", "#006558", "#b94a19"


def turn(p, q, s):
    return (q[0]-p[0])*(s[1]-p[1]) - (q[1]-p[1])*(s[0]-p[0])


def disjoint(p, q, r, s):
    # Strictly on the same side of a line, or separated in one coordinate.
    return (turn(p, q, r)*turn(p, q, s) > 0 or turn(r, s, p)*turn(r, s, q) > 0
            or any(max(a[i], b[i]) < min(c[i], d[i])
                   for a, b, c, d in ((p,q,r,s), (r,s,p,q)) for i in (0,1)))


def check():
    src = (HERE.parent / "chess/lean/Uncrossed/Ten.lean").read_text(encoding="utf-8")
    data = src.split("def tenSquares : List Point :=")[1].split("def tenPath")[0]
    points = literal_eval(data.strip())
    assert len(points) == len(set(points)) == 62
    assert all(0 <= x < 10 and 0 <= y < 10 for x, y in points)
    edges = list(zip(points, points[1:]))
    assert all((a-x)**2 + (b-y)**2 == 5 for (a,b), (x,y) in edges)
    for i, j in combinations(range(len(edges)), 2):
        if j != i+1:
            assert disjoint(*edges[i], *edges[j]), (i, j)
    # Compare the C++ enumeration's representative with all eight
    # orientations of Lean’s independently generated witness.
    images = set()
    route = points
    for _ in range(4):
        for reflected in (False, True):
            order = tuple(10*y + (9-x if reflected else x) for x, y in route)
            images.add(min(order, order[::-1]))
        route = [(9-y, x) for x, y in route]
    assert len(images) == 8
    record = (HERE.parent / "chess/Uncrossed/classify.txt").read_text()
    assert "Classes 1   Undirected 8   Directed 16" in record.splitlines()
    assert record.splitlines()[-1] == "Representative " + " ".join(f"{u:02d}" for u in min(images))
    return points


def draw(points):
    out = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="880" height="504" viewBox="0 0 880 504">',
        '<title>A 61-move knight path on a ten-by-ten board</title>',
        '<desc>Left, a path with no crossings. Right, the same 62 squares numbered in order.</desc>',
        '<rect width="880" height="504" rx="14" fill="#f7faf9"/>',
        '<g font-family="Arial, Helvetica, sans-serif" text-anchor="middle" fill="#183c4a">',
    ]

    def text(x, y, s, size, color=INK):
        out.append(f'<text x="{x}" y="{y}" fill="{color}" font-size="{size}" font-weight="bold">{s}</text>')

    def dot(x, y, size, color):
        out.append(f'<circle cx="{x}" cy="{y}" r="{size}" fill="{color}"/>')

    for left, heading in [(24, "61 moves"), (456, "62 squares in order")]:
        text(left+200, 35, heading, 22)
        for i in range(10):
            for j in range(10):
                fill = "#e1eeeb" if (i+j)%2 else "#ffffff"
                out.append(f'<rect x="{left+40*i}" y="{54+40*j}" width="40" height="40" '
                           f'fill="{fill}" stroke="#b6ceca" stroke-width="0.8"/>')
    centers = [(44+40*i, 74+40*j) for i,j in points]
    line = " ".join(f"{x},{y}" for x,y in centers)
    out.append(f'<polyline points="{line}" stroke="{GREEN}" fill="none" '
               'stroke-width="3.5" stroke-linejoin="round"/>')
    for i, (x,y) in enumerate(centers, 1):
        if i in (1,62):
            color = ORANGE if i == 1 else INK
            dot(x, y, 12, color)
            text(x, y+5, i, 14, "white")
            dot(x+432, y, 15, color)
            text(x+432, y+6, i, 17, "white")
        else:
            dot(x, y, 4, GREEN)
            text(x+432, y+6, i, 17, GREEN)
    text(224, 484, "Start at 1 and finish at 62.", 17)
    text(656, 484, "Each new number is one jump away.", 17)
    out.extend(["</g>", "</svg>"])
    target = HERE / "figures" / "Ten.svg"
    target.parent.mkdir(exist_ok=True)
    target.write_text("\n".join(out)+"\n", encoding="utf-8")


if __name__ == "__main__":
    draw(check())
