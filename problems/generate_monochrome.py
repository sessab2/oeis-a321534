"""Rebuild the one-color queen diagrams and verify their small examples."""
from itertools import product

from generate_moves import DARK, EDGE, GREEN, INK, LIGHT, ORANGE, OUTPUT, PEACH, Diagram


def legal(n, queens, color):
    # Coordinates start at zero in the bottom left. Zero denotes black.
    assert all(0 <= x < n and 0 <= y < n and (x+y) % 2 == color for x, y in queens)
    for family in zip(*[(x, y, x+y, x-y) for x, y in queens]):
        assert len(set(family)) == len(queens)


def board(svg, x, y, n, step, queens):
    # Odd side length, so reversing the vertical coordinate preserves color.
    assert n % 2 == 1
    colors = {(i, j): (DARK, LIGHT)[(i+j) % 2] for i, j in product(range(n), repeat=2)}
    svg.board(x, y, n, step, "queen", {(i, n-1-j) for i, j in queens},
              highlights=colors)


def black_board():
    queens = [(0, 0), (1, 3), (2, 6), (5, 1), (6, 4)]
    legal(7, queens, 0)
    # At side seven the four weights from the paper are integers.
    axes = [20, 6, 0, 0, 0, 6, 20]
    diagonals = [0, 20, 36, 44, 36, 20, 0]

    def weights(x, y):
        return (axes[y], axes[x], diagonals[(x+y)//2], diagonals[(x-y+6)//2])

    assert weights(2, 6) == (20, 0, 36, 20)
    values = [sum(weights(x, y)) for x, y in product(range(7), repeat=2) if (x+y) % 2 == 0]
    assert len(values) == 25 and min(values) == 76
    assert 2*(sum(axes) + sum(diagonals)) == 416 < 6*76

    svg = Diagram(458, "Five queens fit on the black squares of a 7 × 7 board",
                  "The edge labels give row and column weights. The top queen uses "
                  "lines of weights 20, 0, 36 and 20. Six queens would need at least "
                  "456 points, but all lines together weigh 416.")
    left, top, step = 68, 36, 50
    board(svg, left, top, 7, step, queens)
    for i, weight in enumerate(axes):
        svg.text(left-26, top+step*i+32, str(weight), 19, True, GREEN, "middle")
        svg.text(left+step*i+25, top+382, str(weight), 19, True, GREEN, "middle")

    # Trace the four lines through (2,6) all the way to the board edges.
    def xy(point):
        return left+step*point[0], top+step*point[1]

    for p, q, color in [
        ((0, .5), (7, .5), GREEN), ((2.5, 0), (2.5, 7), GREEN),
        ((2, 0), (7, 5), ORANGE), ((0, 3), (3, 0), ORANGE),
    ]:
        svg.line(xy(p), xy(q), color, 3.5)
    svg.disk(left+125, top+25, 23, INK)
    svg.piece(left+125, top+25, 37, "queen", LIGHT)

    svg.text(468, 60, "The top queen’s lines", 27, True)
    for i, (label, value, rise) in enumerate(zip(
            ["Row", "Column", "Falling diagonal", "Rising diagonal"],
            weights(2, 6), [0, None, 1, -1])):
        color = GREEN if i < 2 else ORANGE
        y = 102 + i*43
        dx, dy = (0, 13) if rise is None else (14, 11*rise)
        svg.line((486-dx, y-dy), (486+dx, y+dy), color, 3.5)
        svg.text(524, y+7, label, 20, True, color)
        svg.text(817, y+7, str(value), 22, True, color, "end")
    svg.line((470, 261), (820, 261))
    svg.text(470, 300, "Total weight", 23, True)
    svg.text(817, 300, "76", 27, True, INK, "end")
    svg.text(470, 359, "Six queens need at least 456.", 21)
    svg.text(470, 406, "Only 416 are available.", 24, True, GREEN)
    svg.save("monochrome-black.svg")


def white_board():
    queens = [(0, 1), (1, 4), (3, 0), (4, 3)]
    legal(5, queens, 1)
    choices = [(x, y) for x, y in product(range(5), repeat=2) if x % 2 == 0 and (x+y) % 2]
    assert len(choices) == 6 and {y for _, y in choices} == {1, 3}
    assert 19*5*len(queens) - 15*5**2 == 5

    svg = Diagram(447, "Four queens fit on white squares, but five cannot",
                  "Three odd columns would need three queens. In those columns all "
                  "white squares lie in just two rows, numbered 2 and 4.")
    svg.line((440, 28), (440, 420))
    for k, title in enumerate(["Four queens on white", "Three columns, two rows"]):
        left, top, step = 78 + 435*k, 81, 58
        svg.text(left+145, 49, title, 25, True, INK, "middle")
        board(svg, left, top, 5, step, queens if k == 0 else [])
        for i in range(5):
            row_color = ORANGE if k and i % 2 else INK
            col_color = GREEN if k and i % 2 == 0 else INK
            svg.text(left-25, top+step*(4-i)+36, str(i+1), 21, True, row_color, "middle")
            svg.text(left+step*i+29, top+327, str(i+1), 21, True, col_color, "middle")
        if k:
            for x in (0, 2, 4):
                svg.rect(left+step*x, top, step, 5*step, "none", GREEN, 3, 3)
            for x, y in choices:
                svg.disk(left+step*x+29, top+step*(4-y)+29, 14, PEACH, ORANGE, 3)
    svg.save("monochrome-white.svg")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable board checks.")
    OUTPUT.mkdir(parents=True, exist_ok=True)
    black_board()
    white_board()
