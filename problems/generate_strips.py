"""Draw the side-61 and side-121 examples from the same checked certificate."""
from math import sqrt
from pathlib import Path
import re

BASE = Path(__file__).resolve().parent
LEAN = BASE.parent / "chess/lean/HexQueens/NearFull.lean"
INK, TEAL, GOLD = "#183c4a", "#006558", "#c45b24"


def draw(source, target):
    text = source.read_text(encoding="utf-8")
    block = re.search(r"private def base61 : List Segment :=\s*\[(.*?)\]", text, re.S)
    segments = [tuple(map(int, row.split(","))) for row in re.findall(r"⟨([^⟩]+)⟩", block[1])]
    assert len(segments) == 12
    svg = [
        '<svg xmlns="http://www.w3.org/2000/svg" width="880" height="456" viewBox="0 0 880 456">',
        '<title>Each of twelve parallel strings gains ten queens</title>',
        '<desc>Side 61 has 117 queens. Side 121 has 237. Orange marks new queens.</desc>',
        '<rect width="880" height="456" rx="14" fill="#f7faf9"/>',
        '<g font-family="Arial, Helvetica, sans-serif" text-anchor="middle" fill="#183c4a">'
    ]

    def caption(x, y, value, size, fill=INK):
        svg.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{fill}" '
                   f'font-weight="600">{value}</text>')

    for t, cx in enumerate((224, 656)):
        m = 60*(t+1)
        scale = 184 / m

        def xy(x, y):
            return cx+scale*(x+y/2), 209-scale*sqrt(3)*y/2

        def coord(x, y):
            u, v = xy(x, y)
            return f"{u:.2f},{v:.2f}"

        caption(cx, 31, f"Side {m+1}", 22)
        boundary = [(m, 0), (0, m), (-m, m), (-m, 0), (0, -m), (m, -m)]
        poly = " ".join(coord(a, b) for a, b in boundary)
        svg.append(f'<polygon points="{poly}" fill="white" stroke="#96b9b4" stroke-width="1.4"/>')
        for i in range(-m+10, m, 10):
            lo, hi = max(-m, -m-i), min(m, m-i)
            svg.append(f'<path d="M{coord(lo,i)} L{coord(hi,i)}" stroke="#e1edeb"/>')
        queens = []
        for x, y, dx, dy, b in segments:
            x, y = x+dx*t, y+dy*t
            last = b-1+10*t
            svg.append(f'<path d="M{coord(x,y)} L{coord(x+last,y+2*last)}" '
                       'stroke="#85a9a4" stroke-width="1"/>')
            for i in range(last+1):
                a, h = x+i, y+2*i
                assert max(abs(a), abs(h), abs(a+h)) <= m
                queens.append((a, h, -a-h, a-h, a+2*h, 2*a+h))
                u, v = xy(a, h)
                color = GOLD if i >= b else TEAL
                size = 1.78 if t else 3.1
                svg.append(f'<circle cx="{u:.2f}" cy="{v:.2f}" r="{size}" fill="{color}"/>')
            u, v = xy(x, y)
            svg.append(f'<circle cx="{u:.2f}" cy="{v:.2f}" r="{4 if not t else 2.6}" '
                       f'stroke="{TEAL}" stroke-width="{2.2 if not t else 1.65}" fill="white"/>')
        assert all(len(set(axis)) == 2*m-3 for axis in zip(*queens))
        caption(cx, 401, f"{len(queens)} queens on {2*m+1} rows", 19)
        caption(cx, 431, "Rings mark the 12 starts" if t == 0 else "10 more queens per string",
                17, GOLD if t else TEAL)
    target.write_text("\n".join(svg + ["</g>", "</svg>", ""]), encoding="utf-8")


if __name__ == "__main__":
    draw(LEAN, BASE / "figures/NearFull.svg")
