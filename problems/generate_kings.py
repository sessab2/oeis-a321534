"""Generate both kings diagrams from checked boards. Python 3, no dependencies."""

from html import escape
from itertools import combinations
from pathlib import Path
from xml.etree import ElementTree

OUTPUT = Path(__file__).resolve().parent / "figures"
INK, GREEN, ORANGE = "#183c4a", "#006558", "#C45B24"
PAPER, GRID, PALE = "#f7faf9", "#b2c6c7", "#e6f0ee"


class Figure:
    def __init__(self, title, description):
        self.parts = [
            '<svg xmlns="http://www.w3.org/2000/svg" width="880" height="500" '
            'viewBox="0 0 880 500" role="img" aria-labelledby="title desc">',
            f'<title id="title">{escape(title)}</title>',
            f'<desc id="desc">{escape(description)}</desc>',
            f'<rect width="880" height="500" rx="18" fill="{PAPER}"/>',
        ]

    def label(self, x, y, content, size=17, color=INK, bold=False):
        weight = 700 if bold else 400
        self.parts.append(
            f'<text x="{x}" y="{y}" text-anchor="middle" fill="{color}" '
            f'font-family="Arial, Helvetica, sans-serif" font-size="{size}" '
            f'font-weight="{weight}">{escape(str(content))}</text>'
        )

    def box(self, x, y, w, h, color, edge="none", stroke=0):
        self.parts.append(
            f'<rect x="{x}" y="{y}" width="{w}" height="{h}" '
            f'fill="{color}" stroke="{edge}" stroke-width="{stroke}"/>'
        )

    def line(self, x, y, u, v, color, stroke):
        self.parts.append(
            f'<path d="M{x} {y}L{u} {v}" fill="none" '
            f'stroke="{color}" stroke-width="{stroke}"/>'
        )

    def king(self, x, y, color):
        # A small crown with a cross, a white seam, and a flared base.
        self.parts.append(f'''<g transform="translate({x} {y})" fill="{color}">
  <path d="M-1.5 -15H1.5V-12H5V-9H1.5V-5H-1.5V-9H-5V-12H-1.5Z"/>
  <path d="M0 -3C-7 -11 -16 -6 -11 1L-7 7H7L11 1C16 -6 7 -11 0 -3Z"/>
  <path d="M-7 8.5H7L11 12V14H-11V12Z"/>
  <path d="M-2 -6H2V-2H-2Z"/>
</g>''')

    def save(self, name):
        svg = "\n".join(self.parts + ["</svg>", ""])
        ElementTree.fromstring(svg)
        OUTPUT.mkdir(exist_ok=True)
        (OUTPUT / name).write_text(svg, encoding="utf-8")


def compatible(a, b):
    return all(abs(x - y) > 1 for x in a for y in b)


def check(board, balanced):
    n = len(board)
    for row in board:
        a, b = row
        assert 1 <= a < b <= n and b - a >= 2
    assert all(compatible(a, b) for a, b in zip(board, board[1:]))
    if balanced:
        assert all(sum(c in row for row in board) == 2 for c in range(1, n+1))


def row_count(n):
    """Independent row-by-row count of placements with two kings in each row."""
    choices = [(a, b) for a, b in combinations(range(1, n+1), 2) if b - a >= 2]
    totals = {row: 1 for row in choices}
    for _ in range(n-1):
        totals = {r: sum(totals[q] for q in choices if compatible(q, r))
                  for r in choices}
    return sum(totals.values())


def draw_board(fig, board, cx, heading, balanced=False, highlight=False):
    check(board, balanced)
    n = len(board)
    step = 40 if n == 8 else 46
    size = n * step
    x, y = cx - size // 2, 106
    fig.label(cx, 40, heading, size=24, bold=True)
    fig.box(x, y, size, size, "white")
    for i in range(n):
        mid = (i + 0.5) * step
        fig.label(x + mid, y - 12, i+1)
        fig.label(x - 20, y + mid + 6, i+1, color=INK if balanced else
                  (GREEN if i % 2 == 0 else ORANGE), bold=not balanced)
        if balanced:
            for j in range(n):
                if (i//2 + j//2) % 2:
                    fig.box(x + step*j, y + step*i, step, step, PALE)
        elif n == 7 and i % 2 == 0:
            fig.box(x + step*i, y, step, size, PALE)
        elif n == 8 and i % 2 == 0:
            is_a = i < 4
            fig.label(x + mid + step/2, y - 38, "A" if is_a else "B", 18,
                      GREEN if is_a else ORANGE, True)
            if i in (0, 4):
                fig.box(x + step*i, y, 2*step, size, PALE)
    if highlight:
        fig.box(x, y + step*4, size, 2*step, "#fff0df")
    for i in range(1, n):
        v = step*i
        bold = n == 8 and i % 2 == 0
        fig.line(x+v, y, x+v, y+size, INK if bold else GRID, 1.7 if bold else 1)
        bold = bold and balanced
        fig.line(x, y+v, x+size, y+v, INK if bold else GRID, 1.7 if bold else 1)
    fig.box(x, y, size, size, "none", INK, 2)
    if highlight:
        fig.box(x, y + 4*step, size, 2*step, "none", ORANGE, 3)
    for r, row in enumerate(board):
        orange = (r in (4,5) and highlight) if balanced else r % 2 == 1
        for c in row:
            fig.king(x + (c-0.5)*step, y + (r+0.5)*step, ORANGE if orange else GREEN)


def balanced_kings():
    board = [(5, 7), (1, 3)]*2 + [(6, 8), (2, 4)]*2
    mirror = [(9-b, 9-a) for a,b in board]
    assert board != mirror
    fig = Figure("The two balanced boards of side eight",
                 "Both boards have two kings in every row and column. "
                 "The highlighted rows on the left use columns 2, 4, 6 and 8.")
    draw_board(fig, board, 232, "One pattern", balanced=True, highlight=True)
    draw_board(fig, mirror, 656, "Its reflection", balanced=True)
    fig.label(232, 467, "Rows 5 and 6 use columns 2, 4, 6 and 8.")
    fig.label(656, 467, "Each outlined block holds one king.")
    fig.save("A387098.svg")


def row_kings():
    seven = [(1,5), (3,7)]*3 + [(1,5)]
    eight = [(1,3), (5,8), (1,3), (6,8), (1,4), (6,8), (1,3), (5,7)]
    assert row_count(7) == 6 and row_count(8) == 1550
    assert all(all((x <= 4) == (r % 2 == 0) for x in row)
               for r,row in enumerate(eight))
    fig = Figure("Two kings per row on boards of side seven and eight",
                 "Green kings occupy odd rows and orange kings occupy even rows. "
                 "At side seven the rows alternate. At side eight the first "
                 "two column pairs serve odd rows and the last two serve even rows.")
    draw_board(fig, seven, 232, "7 × 7 board")
    draw_board(fig, eight, 656, "8 × 8 board")
    fig.label(232, 468, "One of 6 placements", 20, GREEN, True)
    fig.label(656, 468, "One of 1,550 placements", 20, GREEN, True)
    fig.save("A390419.svg")


if __name__ == "__main__":
    balanced_kings()
    row_kings()
