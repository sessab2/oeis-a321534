"""Regenerate the nine tour illustrations and worked examples using only Python."""
import ast
from pathlib import Path
from itertools import product
from math import gcd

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


def page(route, summary, prefix, coeffs):
    name, _, _, a, _, _, b, _, _, c, _, _, _, bound = summary.split()
    a,b,c,bound=map(int,(a,b,c,bound))
    left = int(name[1:]) < 187800
    piece = "left-handed knight" if left else "king-knight"
    rule = ("Take a stride of two squares in any compass direction along a row or column, then one square to the left of that stride. The four allowed jumps are rotations of the same move."
            if left else "Each move can be a king’s one-square step in any direction or a knight’s L-shaped jump. There are sixteen choices on an open board.")
    assert len(set(route)) == len(route)
    for (u,v),(x,y) in zip(route,route[1:]):
        i,j = x-u,y-v
        assert (i,j) in [(1,2),(-2,1),(-1,-2),(2,-1)] if left else i*i+j*j in [1,2,5]
    w,h=map(max,zip(*route))
    assert tuple(map(min,zip(*route))) == (0,0)
    n=max(w,h)+3
    dx,dy=n-w,n-h
    early=ast.literal_eval(prefix[prefix.index("["):])
    num=ast.literal_eval(coeffs[coeffs.index("["):])
    assert len(num)==bound+3 and num[-1] < 0
    assert len(route)==bound//2+1
    total = early[n] if n<bound else a*n*n-b*n+c
    near=a*(bound-1)**2-b*(bound-1)+c
    assert near < early[-1]
    illustrate(name,route,n,w,h)
    factor=0
    for value in num:
        factor=gcd(factor,value)
    pos=next(i for i,v in enumerate(num) if v)
    reduced=", ".join(str(v//factor) for v in num[pos:])
    seq=", ".join(str(v) for v in early[1:])
    page_text = f"""# {name} · {len(route)} visits by a {piece}

How many routes visit **{len(route)} different squares** on an $n$ by $n$ board? The starting square counts as the first visit, so the piece moves **{len(route)-1} times**. The order matters.

{rule} You may pass over a square, but you cannot land on it twice.

![A numbered route on a {n} by {n} board, the same route shifted, and all {dx*dy} possible starting positions.](figures/{name}.svg)

## Count one route first

Follow the numbers from the orange starting square. The dashed box needs {w+1} columns and {h+1} rows. On this {n} by {n} board the box can start in {dx} columns and {dy} rows. That gives **{dx*dy} placements** of this particular route. Including every allowed route gives **{total:,}**.

## The count at every board size

There are {a:,} distinct routes when we fix the start and ignore the board edges. Count how many times each fits and add. From $n={bound}$ onward this gives

$$
a(n)={a}n^2-{b}n+{c}.
$$

For sides 1 through {bound-1} the counts are {seq}. At $n={bound-1}$ the polynomial gives {near:,} and the actual count is {early[-1]:,}. That explains why the formula starts exactly where it does.

## The generating function

A generating function packs the counts into one expression. Read $a(n)$ as the coefficient of $x^n$. For this entry the function is

$$
\\frac{{{factor}x^{{{pos}}} P(x)}}{{(1-x)^3}}.
$$

The coefficients of $P$ from the constant term upward are $({reduced})$. The denominator means that from $n={bound+3}$ onward each new count is three times the previous count, minus three times the one before that, plus the one before that.

[OEIS {name}](https://oeis.org/{name}) · [The common proof](../chess/Tours/README.md) · [Lean verification](../chess/lean/Tours/README.md) · [All nine identities](../chess/lean/Tours/Series.lean)

Back to [problem index](../README.md)
"""
    (BASE/(name+".md")).write_text(page_text)


if __name__ == "__main__":
    data=(BASE.parent/"chess"/"lean"/"Tours"/"count-values.txt").read_text().splitlines()
    assert len(data)==3*len(PATHS)
    for i,route in enumerate(PATHS):
        page(route,*data[3*i:3*i+3])
