"""Regenerate the four diagrams with Python 3.9+ and no external packages.

Each illustrated board is scored by ordinary ray tracing. The rook check
also verifies every combination of the eight illustrated corner patterns.
"""
from itertools import product
from math import hypot
from pathlib import Path
from xml.etree import ElementTree
from xml.sax.saxutils import escape

OUTPUT = Path(__file__).resolve().parent / "figures"
BG, INK, GREEN, ORANGE = "#f7faf9", "#183c4a", "#006558", "#C45B24"
DARK, LIGHT, EDGE, PEACH = "#d7e9e4", "#ffffff", "#a2bfb9", "#ffe5cf"
AXES = ((1, 0), (0, 1), (-1, 0), (0, -1))
DIAGS = ((1, 1), (1, -1), (-1, 1), (-1, -1))
ALL = AXES + DIAGS

# The artwork is centered on (0,0) in a 40-unit square.
PIECES = {
    "queen": (
        '<path d="M-14-8 L-7-3 0-12 7-3 14-8 10 6 H-10 Z"/>'
        '<circle cx="-14" cy="-10" r="2.6"/><circle cy="-13" r="2.8"/>'
        '<circle cx="14" cy="-10" r="2.6"/>'
        '<rect x="-11" y="7.5" width="22" height="3" rx="1"/>'
        '<rect x="-14" y="12" width="28" height="3" rx="1.5"/>'
    ),
    "bishop": (
        '<circle cy="-14" r="2.65"/>'
        '<path d="M0-11 Q-16 0-6 6 H6 Q12 2 7-5 L1 1 -1-1 5-7 Z"/>'
        '<rect x="-8.5" y="7.5" width="17" height="3" rx="1"/>'
        '<path d="M-12 12 Q0 9 12 12 L14 15 H-14Z"/>'
    ),
    "rook": (
        '<path d="M-13-13 H-7 V-8 H-3 V-13 H3 V-8 H7 V-13 H13 V-3 L9 0 H-9 L-13-3Z"/>'
        '<path d="M-8 1.5 H8 L10 9 H-10Z"/>'
        '<rect x="-13" y="10.5" width="26" height="4" rx="1.5"/>'
    ),
}


def rim(n):
    return {(i, j) for i, j in product(range(n), repeat=2)
            if i in (0, n - 1) or j in (0, n - 1)}


def moves(n, pieces, directions):
    result = set()
    for x, y in pieces:
        for dx, dy in directions:
            i, j = x + dx, y + dy
            while 0 <= i < n and 0 <= j < n and (i, j) not in pieces:
                result.add(((x, y), (i, j)))
                i, j = i + dx, j + dy
    return result


class Diagram:
    def __init__(self, height, title, description):
        self.parts = [
            f'<svg xmlns="http://www.w3.org/2000/svg" width="880" height="{height}" '
            f'viewBox="0 0 880 {height}" role="img" aria-labelledby="title desc">',
            f'<title id="title">{escape(title)}</title>',
            f'<desc id="desc">{escape(description)}</desc>',
            f'<rect width="880" height="{height}" rx="20" fill="{BG}"/>',
        ]

    def text(self, x, y, value, size=19, bold=False, color=INK, anchor="start"):
        self.parts.append(
            f'<text x="{x}" y="{y}" font-family="Arial, Helvetica, sans-serif" '
            f'font-size="{size}" font-weight="{700 if bold else 400}" '
            f'text-anchor="{anchor}" fill="{color}">{escape(value)}</text>')

    def line(self, a, b, color=EDGE, width=1.5):
        self.parts.append(
            f'<line x1="{a[0]}" y1="{a[1]}" x2="{b[0]}" y2="{b[1]}" '
            f'stroke="{color}" stroke-width="{width}" stroke-linecap="round"/>')

    def rect(self, x, y, w, h, fill, edge="none", width=1.5, radius=0):
        self.parts.append(
            f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{fill}" '
            f'stroke="{edge}" stroke-width="{width}" rx="{radius}"/>')

    def disk(self, x, y, r, fill, edge="none", width=1):
        self.parts.append(
            f'<circle cx="{x}" cy="{y}" r="{r}" fill="{fill}" '
            f'stroke="{edge}" stroke-width="{width}"/>')

    def piece(self, x, y, side, kind, color=INK):
        self.parts.append(
            f'<g transform="translate({x} {y}) scale({side/40:.4f})" fill="{color}">'
            + PIECES[kind] + '</g>')

    def board(self, x, y, n, side, kind, pieces, highlights=None, special=None):
        highlights = highlights or {}
        special = special or {}
        for i, j in product(range(n), repeat=2):
            a, b = x + side * i, y + side * j
            self.rect(a, b, side, side, highlights.get((i, j), (LIGHT, DARK)[(i+j) % 2]))
            if (i, j) in pieces:
                self.piece(a + side/2, b + side/2, side * 0.88, kind,
                           special.get((i, j), INK))
        self.rect(x, y, side*n, side*n, "none", EDGE)

    def arrow(self, a, b, color, gap=23):
        x, y = a
        end_x, end_y = b
        length = hypot(x-end_x, y-end_y)
        u, v = (end_x-x)/length, (end_y-y)/length
        p, q = end_x-u*gap, end_y-v*gap
        r, s = p-10*u, q-10*v
        self.line((x + 27*u, y + 27*v), (r, s), color, 3.8)
        self.parts.append(
            f'<path fill="{color}" d="M{p:.2f} {q:.2f} L{r+5*v:.2f} {s-5*u:.2f} '
            f'L{r-5*v:.2f} {s+5*u:.2f}Z"/>')

    def save(self, name):
        text = "\n".join(self.parts + ["</svg>", ""])
        ElementTree.fromstring(text)
        (OUTPUT / name).write_text(text, encoding="utf-8")
        print(name)


def rays(svg, kind, target):
    """Draw only the actual legal moves to the chosen empty square."""
    n, side = 7, 50
    bishop = kind == "bishop"
    legal = moves(n, rim(n), DIAGS if bishop else ALL)
    sources = {a for a, b in legal if b == target}
    assert len(legal) == (100 if bishop else 200)
    assert len(sources) == (4 if bishop else 8)
    if not bishop:
        assert len(moves(7, rim(7) - {(0, 0)}, ALL)) == 198

    def center(p):
        return 57 + p[0]*side, 57 + p[1]*side

    colors = {p: (GREEN if (p[0] == target[0] or p[1] == target[1] or bishop)
                  else ORANGE) for p in sources}
    svg.board(32, 32, n, side, kind, rim(n), special=colors)
    for a in sorted(sources):
        svg.arrow(center(a), center(target), colors[a])
    svg.disk(*center(target), 16, INK)
    svg.text(center(target)[0], center(target)[1]+7, str(len(sources)), 21, True, LIGHT, "middle")


def queen_diagram():
    svg = Diagram(414, "Eight queen moves to one square",
                  "On a seven by seven board, queens occupy the rim. Four straight and "
                  "four diagonal moves reach the center. All 25 empty squares work this way.")
    rays(svg, "queen", (3, 3))
    svg.text(424, 69, "One empty square", 30, True)
    svg.text(424, 106, "Look out from the center.", 20)
    for y, color, label in [(163, GREEN, "4 along rows and columns"),
                            (219, ORANGE, "4 along diagonals")]:
        svg.line((426, y-7), (464, y-7), color, 4)
        svg.text(483, y, label, 21, True, color)
    svg.line((424, 257), (832, 257))
    svg.text(424, 301, "All 25 empty squares work this way.", 20)
    svg.text(424, 356, "25 × 8 = 200 moves", 34, True, GREEN)
    svg.save("queen-moves.svg")


def bishop_diagram():
    svg = Diagram(414, "Bishop moves and an experiment on the edge",
                  "All 25 interior squares admit four bishop moves. Removing the second "
                  "bishop from the left on the top edge changes exactly two diagonals.")
    rays(svg, "bishop", (2, 3))
    svg.rect(84, 34, 46, 46, "none", ORANGE, 3.3, 5)
    before = moves(7, rim(7), DIAGS)
    after = moves(7, rim(7) - {(1, 0)}, DIAGS)
    svg.text(424, 65, "25 × 4 = 100 moves", 30, True, GREEN)
    svg.text(424, 106, "Remove the boxed bishop.", 21)
    for y, length, condition in [
        (151, 2, lambda p: p[0]+p[1] == 1),
        (245, 6, lambda p: p[0]-p[1] == 1),
    ]:
        def count(legal):
            return sum(condition(a) and condition(b) for a, b in legal)
        start, stop = count(before), count(after)
        assert (start, stop) == ((0, 1) if length == 2 else (8, 5))
        svg.text(424, y, f"Diagonal of {length} squares", 18, True)
        for k in range(length):
            a = 424 + 35*k
            svg.rect(a, y+12, 35, 35, PEACH if k == 0 else (DARK if k % 2 else LIGHT))
            if k == length-1:
                svg.piece(a+17.5, y+29.5, 32, "bishop")
        svg.rect(424, y+12, length*35, 35, "none", EDGE, 1)
        unit = "move" if stop == 1 else "moves"
        svg.text(665, y+37, f"{start} → {stop} {unit}", 21, True,
                 GREEN if start < stop else ORANGE)
    svg.line((424, 322), (832, 322))
    svg.text(424, 370, "100 + 1 − 3 = 98 moves", 28, True)
    assert len(after) == 98
    svg.save("bishop-moves.svg")



def corner_choices():
    # Coordinates are measured from the corner. Remove the corresponding
    # side rooks whenever a piece is placed inside the small patch.
    for inside in [set(), {(1, 1)}, {(1, 2)}, {(2, 1)}, {(2, 2)},
                   {(1, 1), (2, 2)}, {(2, 1), (1, 2)}]:
        pattern = set(inside)
        for k in (1, 2):
            if not any(x == k for x, _ in inside):
                pattern.add((k, 0))
            if not any(y == k for _, y in inside):
                pattern.add((0, k))
        if len(inside) < 2:
            yield pattern
        if len(inside) == 2 or inside == {(1, 1)}:
            yield pattern | {(0, 0)}


def verify_choices(options):
    fixed = {(x, y) for x, y in rim(8) if x in (3, 4) or y in (3, 4)}
    boards = set()
    for choices in product(options, repeat=4):
        board = set(fixed)
        for (u, v), choice in zip(product((0, 7), repeat=2), choices):
            board.update((abs(u-i), abs(v-j)) for i, j in choice)
        assert len(moves(8, board, AXES)) == 152
        boards.add(frozenset(board))
    assert len(boards) == 4096


def rook_diagram():
    svg = Diagram(476, "The eight possible rook patterns at a corner",
                  "An eight by eight board with rooks on the rim except at the corners. "
                  "The highlighted three by three patch can be replaced by any of "
                  "the eight illustrated patterns, independently at all four corners.")
    options = list(corner_choices())
    verify_choices(options)
    corners = set(product((0, 7), repeat=2))
    board = rim(8) - corners
    legal = moves(8, board, AXES)
    assert len(legal) == 152 and sum(b in corners for _, b in legal) == 8
    svg.text(32, 48, "One way to score 152", 27, True)
    svg.board(32, 77, 8, 40, "rook", board,
              highlights={p: PEACH for p in corners})
    for x, y in sorted(corners):
        svg.text(52 + x*40, 104 + y*40, "2", 21, True, ORANGE, "middle")
    svg.rect(32, 77, 120, 120, "none", ORANGE, 3.5, 3)
    svg.text(32, 442, "Two moves to each corner", 21, True, ORANGE)
    svg.line((389, 32), (389, 445))
    svg.text(427, 48, "Eight patterns per corner", 26, True)
    svg.text(427, 87, "Each fits in the orange box.", 20)
    for k, pattern in enumerate(options):
        x, y = 427 + (k % 4)*107, 122 + (k // 4)*119
        svg.board(x, y, 3, 30, "rook", pattern)
        if k == 0:
            svg.rect(x, y, 90, 90, "none", ORANGE, 3, 3)
        else:
            svg.line((x, y+90), (x, y), GREEN, 3)
            svg.line((x, y), (x+90, y), GREEN, 3)
    svg.text(427, 377, "Choose once at each of four corners.", 19)
    svg.text(427, 441, "8 × 8 × 8 × 8 = 4,096", 32, True, GREEN)
    svg.save("rook-corners.svg")


def runner_diagram():
    svg = Diagram(535, "A tie for second place at order ten",
                  "Both changes turn 512 queen moves into 507. Removing a corner "
                  "costs one arrival at eight squares. Moving that queen inward "
                  "costs eight arrivals at one square. Both changes gain three at the corner.")
    n, side = 10, 32
    full = moves(n, rim(n), ALL)
    assert len(full) == 512
    destinations = {p for _, p in full}
    svg.line((440, 30), (440, 504))
    for column, label in enumerate(["Remove one queen", "Move it one step inward"]):
        left, top = 60 + column*440, 83
        mid = left + 160
        svg.text(mid, 50, label, 26, True, INK, "middle")
        board = rim(n) - {(0, 0)}
        if column:
            board.add((1, 1))
        result = moves(n, board, ALL)
        assert len(result) == 507
        deltas = {p: sum(b == p for _, b in result) - sum(b == p for _, b in full)
                  for p in destinations | {(0, 0)}}
        changes = {p: v for p, v in deltas.items() if v}
        losses = {(1, 1): -8} if column else {(k, k): -1 for k in range(1, 9)}
        assert changes == {**losses, (0, 0): 3}
        svg.board(left, top, n, side, "queen", board,
                  highlights={**{p: PEACH for p in losses}, (0, 0): "#bcdfd7"},
                  special={(1, 1): ORANGE})
        svg.text(left+16, top+22, "+3", 17, True, GREEN, "middle")
        if not column:
            for x, y in sorted(losses):
                svg.text(left+x*side+16, top+y*side+22, "−1", 17, True, "#a74413", "middle")
        loss = "Lose 8 moves at one square" if column else "Lose 1 move at each of 8 squares"
        svg.text(mid, 450, loss, 20, True, ORANGE, "middle")
        svg.text(mid, 500, "512 − 8 + 3 = 507", 29, True, GREEN, "middle")
    svg.save("queen-runner-up.svg")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable board checks.")
    OUTPUT.mkdir(parents=True, exist_ok=True)
    queen_diagram()
    bishop_diagram()
    rook_diagram()
    runner_diagram()
