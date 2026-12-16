"""Regenerate the nine tour illustrations and worked examples using only Python."""
import ast
from collections import Counter
from itertools import product
from pathlib import Path

BASE = Path(__file__).resolve().parent
PATHS = [
    [(0, 0), (1, 2), (3, 1)],
    [(0, 0), (1, 2), (3, 1), (4, 3)],
    [(0, 0), (1, 2), (3, 1), (4, 3), (2, 4)],
    [(0, 0), (1, 2), (2, 4), (4, 3), (3, 1), (5, 0)],
    [(1, 0), (2, 2), (0, 3), (1, 5), (3, 4), (5, 3), (4, 1)],
    [(0, 0), (1, 1), (2, 3)],
    [(0, 0), (0, 1), (1, 2), (3, 3)],
    [(0, 0), (0, 1), (0, 2), (1, 2), (3, 3)],
    [(0, 0), (0, 1), (0, 2), (1, 2), (2, 1), (3, 3)],
]
INK, TEAL, GOLD = "#183c4a", "#006558", "#bd501d"


def illustrate(name, route, n, w, h):
    step = 246/n
    dx, dy = n-w, n-h
    elements = ['<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 880 378" width="880" height="378">',
                f'<title>{name}. Moving a fixed route on a {n} by {n} board</title>',
                '<rect width="880" height="378" rx="14" fill="#f7faf9"/>']

    def label(x, y, msg, size=18, color=INK):
        elements.append(f'<text x="{x:.2f}" y="{y:.2f}" font-size="{size}" fill="{color}" text-anchor="middle" font-family="Arial, sans-serif" font-weight="600">{msg}</text>')

    def circ(x, y, r, color):
        elements.append(f'<circle cx="{x:.2f}" cy="{y:.2f}" r="{r}" fill="{color}"/>')

    for a, title in enumerate(["One route", "Slide it across", "All possible starts"]):
        x0, y0 = 29+288*a, 64
        label(x0+123, 39, title, 21)
        for i,j in product(range(n), repeat=2):
            color = ("#dbe8e6", "#ffffff")[(i+j)%2]
            elements.append(f'<rect x="{x0+step*i:.2f}" y="{y0+step*j:.2f}" width="{step:.2f}" height="{step:.2f}" fill="{color}" stroke="#b7ceca"/>')

        def center(i, j):
            return x0+(i+0.5)*step, y0+(j+0.5)*step

        if a == 2:
            for i, j in product(range(dx), range(dy)):
                circ(*center(i+route[0][0], j+route[0][1]), 8.5, GOLD)
            label(x0+123, 348, f"{dx} × {dy} = {dx*dy} placements", 18, TEAL)
            continue
        x, y = (0, 0) if a == 0 else (dx-1, dy-1)
        elements.append(f'<rect x="{x0+step*x:.2f}" y="{y0+y*step:.2f}" width="{step*(w+1):.2f}" height="{step*(h+1):.2f}" fill="none" stroke="{TEAL}" stroke-width="2.8" stroke-dasharray="6 4"/>')
        coords = [center(u+x, v+y) for u,v in route]
        points = " ".join(f"{u:.2f},{v:.2f}" for u,v in coords)
        elements.append(f'<polyline points="{points}" fill="none" stroke="{TEAL}" stroke-width="4" stroke-linejoin="round"/>')
        for r,(u,v) in enumerate(coords,1):
            circ(u,v,13, GOLD if r==1 else TEAL)
            label(u,v+5.5,r,16,"#ffffff")
        label(x0+123,348,[f"{w+1} columns by {h+1} rows", "Same moves, new start"][a],18,TEAL)
    (BASE/"figures"/(name+".svg")).write_text("\n".join(elements+["</svg>", ""]))


def box_counts(moves, steps):
    """Group move sequences by box size, counting both orientations in one row."""
    groups = Counter()
    for jumps in product(moves, repeat=steps):
        x = y = 0
        seen = {(0, 0)}
        for dx, dy in jumps:
            x, y = x+dx, y+dy
            if (x, y) in seen:
                break
            seen.add((x, y))
        else:
            xs, ys = zip(*seen)
            sizes = max(xs)-min(xs)+1, max(ys)-min(ys)+1
            groups[tuple(sorted(sizes))] += 1
    return groups


def fit(size, n):
    width, height = size
    return max(0, n-width+1) * max(0, n-height+1)


def breakdown(groups, n, total):
    rows = [
        f"<details>\n<summary>See how the {n} × {n} count adds up</summary>\n",
        "List the possible move sequences from a fixed start on an infinite board. "
        "Discard any that revisit a square. Group the rest by the smallest box that contains them. "
        "A box and its rotation share a row because they fit in equally many places.\n",
        "| Box size | Sequences | Starts per sequence | Routes |",
        "| --- | ---: | ---: | ---: |",
    ]
    too_big = 0
    for size, count in sorted(groups.items()):
        starts = fit(size, n)
        if starts:
            rows.append(f"| {size[0]} × {size[1]} | {count:,} | {starts} | {count*starts:,} |")
        else:
            too_big += count
    if too_big:
        rows.append(f"| Too large | {too_big:,} | 0 | 0 |")
    rows.append(f"| **Total** | **{sum(groups.values()):,}** | | **{total:,}** |\n")
    rows.append("</details>")
    return "\n".join(rows)


def small_sides(early):
    first = next((n for n, count in enumerate(early) if count), len(early))
    parts = [f"No route fits below side {first}."]
    if first < len(early):
        parts.append("| Side | " + " | ".join(map(str, range(first, len(early)))) + " |")
        parts.append("| --- |" + " ---: |" * (len(early)-first))
        parts.append("| Routes | " + " | ".join(f"{v:,}" for v in early[first:]) + " |")
        parts[0] += "\n"
    return "\n".join(parts)


def numerator(coeffs):
    """Wrap the polynomial so no line has more than three large terms."""
    terms = []
    for i, v in enumerate(coeffs):
        if v:
            sign = "-" if v < 0 else ("+" if terms else "")
            terms.append(f"{sign}{abs(v)}x^{{{i}}}")
    if len(terms) <= 4:
        return "P(x)=" + "".join(terms)
    lines = ["".join(terms[i:i+3]) for i in range(0, len(terms), 3)]
    return (r"\begin{aligned}" + "\nP(x)&=" + ("\\\\\n&\\quad ").join(lines)
            + "\n" + r"\end{aligned}")


def page(route, summary, prefix, coeffs):
    name, _, _, a, _, _, b, _, _, c, _, _, _, bound = summary.split()
    a, b, c, bound = map(int, (a, b, c, bound))
    left = int(name[1:]) < 187800
    if left:
        piece = "left-handed knight"
        moves = [(1, 2), (-2, 1), (-1, -2), (2, -1)]
        rule = ("For each jump, face up, down, left or right. "
                "Leap two squares forward and one to your left.")
    else:
        piece = "king-knight"
        moves = [(x, y) for x, y in product(range(-2, 3), repeat=2) if x*x+y*y in (1, 2, 5)]
        rule = ("At each move, choose either a king’s one-square step in any direction "
                "or a knight’s jump of two squares along one axis and one along the other.")
    steps = len(route)-1
    assert len(set(route)) == len(route) and bound == 2*steps
    for (u, v), (x, y) in zip(route, route[1:]):
        assert (x-u, y-v) in moves
    w, h = map(max, zip(*route))
    assert tuple(map(min, zip(*route))) == (0, 0)
    n = max(w, h)+3
    dx, dy = n-w, n-h
    early = ast.literal_eval(prefix[prefix.index("["):])
    num = ast.literal_eval(coeffs[coeffs.index("["):])
    assert len(num) == bound+3 and num[-1] < 0
    groups = box_counts(moves, steps)
    assert a == sum(groups.values())
    assert b == sum((u+v-2)*count for (u, v), count in groups.items())
    assert c == sum((u-1)*(v-1)*count for (u, v), count in groups.items())
    values = [sum(fit(size, side)*count for size, count in groups.items())
              for side in range(bound+3)]
    assert early == values[:bound]
    terms = [0, 0, 0] + values
    assert num == [z-3*y+3*x-w0 for w0, x, y, z in zip(terms, terms[1:], terms[2:], terms[3:])]
    total = values[n]
    near = a*(bound-1)**2 - b*(bound-1) + c
    assert near - early[-1] == num[-1]
    illustrate(name, route, n, w, h)
    same = groups[tuple(sorted((w+1, h+1)))]
    rotated = " or its rotation" if w != h else ""
    article = "an" if n == 8 else "a"
    product_text = f"(n-{w})(n-{h})" if w != h else f"(n-{w})^2"
    if name == "A187173":
        assert groups == {(3, 4): 8, (3, 5): 4} and n == 6 and total == 128
        example = ("The first jump has four choices. To avoid returning to the start, "
                   "either repeat the jump or turn in one of two ways. The 8 turning sequences each have 12 starts. "
                   "The 4 straight sequences each have 8 starts. That makes "
                   "**8 × 12 + 4 × 8 = 128 routes**.")
    else:
        example = (f"There are {same:,} move sequences with this box size{rotated}. "
                   f"Together they give {same:,} × {dx*dy} = {same*dx*dy:,} routes. "
                   f"Including all box sizes gives **{total:,} routes**.")
    page_text = f"""# {name} · {steps} moves by a {piece}

How many ways can a {piece} visit **{len(route)} different squares** on {article} {n} × {n} board? The starting square is visit 1. Count each distinct order of visits separately.

{rule}

![The numbered route on a board of side {n}, the same moves from another start, and all {dx*dy} possible starts for this sequence.](figures/{name}.svg)

## Slide the box

The dashed box covers {w+1} columns and {h+1} rows. Its left edge has {dx} possible positions and its top edge has {dy}. That gives **{dx} × {dy} = {dx*dy} starts** for the pictured moves.

{example}

{breakdown(groups, n, total)}

## The answer for any board size

On a board of side $n$, the pictured box has ${product_text}$ possible starts whenever it fits. A box too large for the board contributes zero.

In {steps} moves the piece can span at most {bound} gaps between columns or between rows. From side {bound} onward, every factor in these products is nonnegative. Adding the products for all {a:,} move sequences gives the exact number of routes

$$
a(n)={a}n^2-{b}n+{c}.
$$

{small_sides(early)}

At side {bound-1}, the formula gives {near:,}, which is {early[-1]-near:,} too low. The [general proof](../chess/Tours/README.md) explains why the quadratic starts exactly at side {bound}.

<details>
<summary>Generating function and recurrence</summary>

The coefficient of $x^n$ stores the count for side $n$. The [common proof](../chess/Tours/README.md) shows that multiplying the series by $(1-x)^3$ leaves only a polynomial.

$$
\\sum_{{n\\ge1}}a(n)x^n=\\frac{{P(x)}}{{(1-x)^3}}
$$

$$
{numerator(num)}
$$

Starting at $n={bound+3}$, we can recover each new count from the previous three.

$$
a(n)=3a(n-1)-3a(n-2)+a(n-3).
$$

</details>

[OEIS {name}](https://oeis.org/{name}) · [Two-page proof](../chess/Tours/Tours.pdf) · [Lean verification](../chess/lean/Tours/README.md) · [All nine identities](../chess/lean/Tours/Series.lean)

[Problem index](../README.md) · [Earlier work](../literature/tours.md) · [Research scoreboard](../SCOREBOARD.md)
"""
    (BASE / (name + ".md")).write_text(page_text, encoding="utf-8")


if __name__ == "__main__":
    data = (BASE.parent / "chess/lean/Tours/count-values.txt").read_text().splitlines()
    assert len(data) == 3*len(PATHS)
    for i, route in enumerate(PATHS):
        page(route, *data[3*i:3*i+3])
