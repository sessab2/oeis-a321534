"""Regenerate and check the order-four rook diagrams. Python 3.9+, standard library."""

from collections import defaultdict
from html import escape
from itertools import combinations, permutations
from math import gcd
from pathlib import Path
from xml.etree import ElementTree

HERE = Path(__file__).resolve().parent / "figures"
BG, INK, GREEN, ORANGE = "#f7faf9", "#183c4a", "#006558", "#C45B24"
GRID, LIGHT, WARM = "#b7ceca", "#dcece8", "#f9e7dc"
BOARD = (1, 3, 4, 2)  # row in each column, with row 1 at the bottom


def groups(rows):
    """Group the six pairs of rooks by their reduced, sorted direction."""
    pairs = defaultdict(list)
    for i, j in combinations(range(4), 2):
        x, y = sorted((j - i, abs(rows[j] - rows[i])))
        d = gcd(x, y)
        pairs[x // d, y // d].append((i, j))
    return pairs


class Figure:
    def __init__(self, height, title, desc):
        self.lines = [
            f'<svg xmlns="http://www.w3.org/2000/svg" width="880" height="{height}" '
            f'viewBox="0 0 880 {height}" role="img" aria-labelledby="title desc">',
            f'<title id="title">{escape(title)}</title>',
            f'<desc id="desc">{escape(desc)}</desc>',
            f'<rect width="880" height="{height}" rx="16" fill="{BG}"/>',
            '<g font-family="Arial, Helvetica, sans-serif">',
        ]

    def text(self, x, y, s, size=18, fill=INK, bold=False, anchor="start"):
        self.lines.append(f'<text x="{x}" y="{y}" fill="{fill}" font-size="{size}" '
                          f'font-weight="{700 if bold else 400}" text-anchor="{anchor}">'
                          f'{escape(str(s))}</text>')

    def line(self, a, b, color=GRID, width=1, dash=False):
        style = ' stroke-dasharray="6 6"' if dash else ''
        self.lines.append(f'<path d="M{a[0]} {a[1]} L{b[0]} {b[1]}" fill="none" '
                          f'stroke="{color}" stroke-width="{width}" stroke-linecap="round"{style}/>')

    def dot(self, x, y, r, color):
        self.lines.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{color}"/>')

    def rect(self, x, y, w, h, color, radius=0):
        self.lines.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" '
                          f'rx="{radius}" fill="{color}"/>')

    def grid(self, x, y, cell, rows):
        self.rect(x, y, 4*cell, 4*cell, "white")
        for i in range(4):
            for j in range(4):
                if (i + j) % 2:
                    self.rect(x+i*cell, y+j*cell, cell, cell, LIGHT)
        for i in range(5):
            xx, yy = x+i*cell, y+i*cell
            edge = i in (0, 4)
            style = ("#709d99" if edge else GRID, 1.4 if edge else 1)
            self.line((xx, y), (xx, y+4*cell), *style)
            self.line((x, yy), (x+4*cell, yy), *style)
        return [(x+(i+0.5)*cell, y+(4.5-r)*cell) for i, r in enumerate(rows)]

    def save(self, label):
        data = "\n".join(self.lines + ["</g>", "</svg>", ""])
        ElementTree.fromstring(data)
        HERE.mkdir(exist_ok=True)
        (HERE / f"{label}.svg").write_text(data, encoding="utf-8")


def directions():
    f = Figure(398, "Six pairs give four directions",
               "Rooks A through D are in rows 1, 3, 4, 2 from left to right. "
               "The three solid segments AB, BD and CD have direction (1, 2).")
    points = f.grid(62, 29, 78, BOARD)
    for i in range(4):
        f.text(36, 29+(3.5-i)*78+6, i+1, anchor="middle")
        f.text(62+(i+0.5)*78, 372, i+1, anchor="middle")
    f.line((407, 29), (407, 366))
    f.text(448, 58, "Six pairs, four directions", 28, INK, True)
    f.text(448, 103, "Direction", 18, GREEN, True)
    f.text(651, 103, "Pairs of rooks", 18, GREEN, True)
    data = groups(BOARD)
    assert data[1, 2] == [(0, 1), (1, 3), (2, 3)]
    for k, direction in enumerate([(1,1), (1,3), (2,3), (1,2)]):
        repeat = direction == (1,2)
        color = ORANGE if repeat else GREEN
        y = 143 + k*51
        if repeat:
            f.rect(435, y-30, 413, 45, WARM, 8)
        else:
            f.line((448, y-27), (833, y-27))
        f.line((451, y-6), (485, y-6), color, 4 if repeat else 3, not repeat)
        f.text(507, y, direction, 21, INK, True)
        pairs = data[direction]
        f.text(651, y, "    ".join("ABCD"[i]+"ABCD"[j] for i,j in pairs), 21, INK, True)
        for i, j in pairs:
            f.line(points[i], points[j], color, 5 if repeat else 3, not repeat)
    for i, (x, y) in enumerate(points):
        f.dot(x, y, 22, "white")
        f.dot(x, y, 19, INK)
        f.text(x, y+7, "ABCD"[i], 20, "white", True, "middle")
    f.text(448, 352, "The three solid lines count only once.", 20, INK)
    f.save("A321531")


def scores():
    table = defaultdict(list)
    for rows in permutations(range(1, 5)):
        table[len(groups(rows))].append(rows)
    assert [len(table[k]) for k in range(1, 5)] == [2, 10, 4, 8]
    f = Figure(405, "All 24 placements on a four by four board",
               "Each dot is a rook. Two boards score one direction, ten score two, "
               "four score three, and eight score four.")
    f.text(28, 40, "Directions", 18, INK, True)
    f.text(158, 40, "Each board has one rook in every row and column", 18, INK, True)
    f.text(823, 40, "Total", 18, INK, True, "middle")
    for k in range(1, 5):
        cy = 97 + (k-1)*84
        if k == 4:
            f.rect(12, cy-41, 856, 82, WARM, 10)
        else:
            f.line((28, cy-42), (852, cy-42))
        col = ORANGE if k == 4 else GREEN
        f.text(73, cy+9, k, 28, col, True, "middle")
        f.text(823, cy+9, len(table[k]), 28, col, True, "middle")
        for i, rows in enumerate(table[k]):
            for x, y in f.grid(159 + i*63, cy-26, 13, rows):
                f.dot(x, y, 4.8, col)
    f.save("A321532")
    return set(table[4])


def symmetries(winners):
    f = Figure(457, "One placement and its eight images, including itself",
               "Top row shows clockwise turns of the original placement. "
               "Bottom row shows the same turns after a left-right reflection. "
               "The orange dot marks the image of the lower-left rook.")
    images = set()
    for flip in range(2):
        f.text(33, 34+flip*221, "Start with the original board" if not flip else
               "First reflect the board from left to right", 21, INK, True)
        pts = [(5-i if flip else i, r) for i, r in enumerate(BOARD, 1)]
        for turns, caption in enumerate(["No turn", "90° clockwise", "180°", "270° clockwise"]):
            rows = tuple(r for _, r in sorted(pts))
            images.add(rows)
            cx, y = 125 + 210*turns, 50 + 221*flip
            for i, (x, yy) in enumerate(f.grid(cx-68, y, 34, rows), 1):
                f.dot(x, yy, 11, ORANGE if i == pts[0][0] else GREEN)
            f.text(cx, y+163, caption, 18, INK, True, "middle")
            pts = [(r, 5-i) for i, r in pts]
        if not flip:
            f.line((33, 230), (847, 230))
    assert images == winners and len(images) == 8
    f.save("A321534")


if __name__ == "__main__":
    directions()
    symmetries(scores())
