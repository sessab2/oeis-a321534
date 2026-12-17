"""Trace the two fourteen-rook boards in the A278215 article."""
from generate_moves import AXES, Diagram, GREEN, INK, ORANGE, PEACH, moves


def losses(n, pieces):
    def cost(line):
        return min(line) + n - 1 - max(line) if line else 2*n

    return [sum(cost([p[1-axis] for p in pieces if p[axis] == i]) for i in range(n))
            for axis in (1, 0)]


def illustrate():
    # Corner sizes 3,2,2,3 on the left. On the right use four twos
    # and put a second rook in the third column.
    left = {(2, 0), (3, 0), (4, 0), (1, 1), (5, 1), (0, 2), (5, 2)}
    left |= {(5-x, 5-y) for x, y in left}
    right = {(1, 0), (3, 0), (4, 0), (0, 1), (5, 1), (2, 2),
             (0, 3), (5, 3), (0, 4), (5, 4), (1, 5), (2, 5), (3, 5), (4, 5)}
    art = Diagram(420, 'Fourteen friendly rooks on a 6 by 6 board',
                  'Missing moves are empty end squares, counted separately on each line. '
                  'The two boards lose sixteen and fifteen moves respectively.')
    for i, pieces in enumerate((left, right)):
        score = len(moves(6, pieces, AXES))
        h, v = losses(6, pieces)
        assert len(pieces) == 14 and score == 72+i == 4*(36-14)-h-v
        cx = 227 + i*426
        art.text(cx, 39, f'{score} moves', 24, True, GREEN if i else INK, 'middle')
        highlight = {} if not i else {(2, 5): PEACH, (2, 2): PEACH}
        art.board(cx-144, 61, 6, 48, 'rook', pieces, highlight,
                  {p: ORANGE for p in highlight})
        art.text(cx, 384, f'{h} lost along rows  +  {v} along columns', 17, False, INK, 'middle')
    art.save('fixed-rooks.svg')


if __name__ == '__main__':
    illustrate()
