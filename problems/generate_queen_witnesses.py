"""Recheck the eleven large boards from Lean and illustrate the one at side 73."""
from pathlib import Path
import re

from generate_monochrome import legal
from generate_moves import DARK, EDGE, GREEN, INK, LIGHT, ORANGE, OUTPUT, Diagram

SOURCE = Path(__file__).resolve().parents[1] / "chess/lean/MonoQueens/Witnesses.lean"


def boards():
    text = SOURCE.read_text(encoding="utf-8")
    pattern = (r"def board(\d+) : List Cell :=(.*?)"
               r"theorem (black|white)\1 : Exact \1 ([01]) (\d+) :=")
    for side, body, color, parity, count in re.findall(pattern, text, re.S):
        n = int(side)
        assert color == ("black", "white")[int(parity)]
        points = [(int(x), int(y)) for x, y in re.findall(r"\((\d+),\s*(\d+)\)", body)]
        center = [points.pop(0)] if "::" in body else []
        assert not center or center == [(n//2, n//2)]
        assert ("quarter " in body) != ("half " in body)
        copies = [(n-1-x, n-1-y) for x, y in points]
        if "quarter " in body:
            copies += [(y, n-1-x) for x, y in points + copies]
        queens = center + points + copies
        legal(n, queens, int(parity))
        assert len(queens) == int(count) == 15*n//19
        yield n, (center, points, copies)


def illustrate(center, points, copies):
    assert (len(center), len(points), len(copies)) == (1, 14, 42)
    svg = Diagram(482, "57 queens on the black squares of a 73 × 73 board",
                  "Each orange dot produces three green copies by rotation. "
                  "One queen in the center brings the total to 57.")
    top, side = 63, 365
    for index, title in enumerate(("14 starting squares", "57 queens")):
        left = 37.5 + 440*index
        mid = left + side/2
        svg.text(mid, 39, title, 25, True, INK, "middle")
        svg.rect(left, top, side, side, LIGHT, EDGE)
        for i in range(5, side, 5):
            svg.line((left+i, top), (left+i, top+side), DARK, .5)
            svg.line((left, top+i), (left+side, top+i), DARK, .5)
        svg.line((left, top+side/2), (left+side, top+side/2))
        svg.line((mid, top), (mid, top+side))
        for group, fill in [(points, ORANGE), (copies if index else [], GREEN),
                            (center, INK if index else LIGHT)]:
            for x, y in group:
                edge = INK if group is center else LIGHT
                svg.disk(left+5*x+2.5, top+side-5*y-2.5, 4, fill, edge)
        label = "Turn the pattern around the center." if not index else "4 × 14 + 1 = 57"
        svg.text(mid, 462, label, 19, True, GREEN, "middle")
    svg.save("queen-rotations.svg")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable board checks.")
    checked = dict(boards())
    assert len(checked) == 11
    OUTPUT.mkdir(parents=True, exist_ok=True)
    illustrate(*checked[73])
