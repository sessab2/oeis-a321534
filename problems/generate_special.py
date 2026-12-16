"""Draw the two checked examples with Python 3 and the standard library."""
from collections import Counter
from html import escape
from itertools import combinations
from math import gcd
from pathlib import Path
from xml.etree import ElementTree

INK, GREEN, ORANGE = "#183c4a", "#006558", "#C45B24"
OUT = Path(__file__).resolve().parent / "figures"


class Figure:
    def __init__(self, title, desc):
        self.items = [
            '<svg xmlns="http://www.w3.org/2000/svg" width="880" height="540" '
            'viewBox="0 0 880 540" role="img" aria-labelledby="t d">',
            f'<title id="t">{escape(title)}</title><desc id="d">{escape(desc)}</desc>',
            '<rect width="880" height="540" rx="18" fill="#f7faf9"/>',
        ]

    def text(self, x, y, t, size=18, color=INK, bold=False):
        self.items.append(
            f'<text x="{x}" y="{y}" text-anchor="middle" fill="{color}" '
            f'font-family="Arial, Helvetica, sans-serif" font-size="{size}" '
            f'font-weight="{700 if bold else 400}">{escape(str(t))}</text>'
        )

    def box(self, x, y, w, h, fill, stroke="none", width=0):
        self.items.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" '
                          f'fill="{fill}" stroke="{stroke}" stroke-width="{width}"/>')

    def dot(self, x, y, r, fill, stroke="none", width=0):
        self.items.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{fill}" '
                          f'stroke="{stroke}" stroke-width="{width}"/>')

    def line(self, x, y, u, v, color, w=1):
        self.items.append(f'<path d="M{x} {y}L{u} {v}" stroke="{color}" stroke-width="{w}"/>')

    def save(self, name):
        svg = "\n".join(self.items + ["</svg>", ""])
        ElementTree.fromstring(svg)
        OUT.mkdir(exist_ok=True)
        (OUT / name).write_text(svg, encoding="utf-8")


def semi():
    # A diagonal is read top to bottom. Its label is the symbol to insert.
    diags = sorted([[(i, s-i) for i in range(3) if 0 <= s-i < 3] for s in range(5)],
                   key=lambda d: (len(d), d[0]))
    choices = [1, 0, 2, 1, 0]
    pieces, nxt = set(), {1: 1, 2: 2}
    for m, (diag, j) in enumerate(zip(diags, choices), start=3):
        if j:
            pieces.add(diag[j-1])
            pred = [x for x in range(1,m) if x % 2 == m % 2][j-1]
            nxt[m], nxt[pred] = nxt[pred], m
        else:
            nxt[m] = m
    assert nxt == {1:3, 3:5, 5:1, 2:6, 6:2, 4:4, 7:7}
    assert len({i+j for i,j in pieces}) == len(pieces) == 3
    assert sum(len({i+j for i,j in p}) == 3
               for p in combinations([(i,j) for i in range(3) for j in range(3)],3)) == 51
    f = Figure("Three semi-bishops become four cycles",
               "The numbered diagonals hold pieces on 3, 5 and 6. "
               "The resulting cycles are (1 3 5), (2 6), (4) and (7).")
    f.text(238, 44, "Five diagonals", 25, bold=True)
    f.text(665, 44, "Four cycles", 25, bold=True)
    for m,diag in enumerate(diags, start=3):
        for i,j in diag:
            x,y = 58+120*j, 86+120*i
            color = GREEN if m%2 else ORANGE
            f.box(x,y,120,120,("#ffffff","#e1f1ed","#fff0df")[m%3],INK,1.5)
            f.line(x+2,y+118,x+118,y+2,"#aec8c4",3)
            f.text(x+21,y+29,m,22,INK,True)
            if (i,j) in pieces:
                f.items.append(f'''<g transform="translate({x+60} {y+60})" fill="{color}">
  <circle cy="-32" r="6"/>
  <path d="M0 -29Q-34 -3 -12 12H12Q34 -3 0 -29Z"/>
  <path d="M-4 0L11 -19" fill="none" stroke="white" stroke-width="4"/>
  <path d="M-13 15H13L16 21H-16ZM-15 24H15L27 31V34H-27V31Z"/>
</g>''')
    f.text(238,490,"Each number labels one diagonal.",18)
    def arrow(d,tip):
        f.items.append(f'<path d="{d}" stroke="{INK}" stroke-width="2.8" fill="none"/>')
        f.items.append(f'<path d="{tip}Z" fill="{INK}"/>')
    arrow("M579 179L631 125", "M637 119L623 124L631 132")
    arrow("M676 121L729 175", "M735 181L721 176L729 168")
    arrow("M726 201H595", "M588 201L601 195L601 207")
    arrow("M589 285Q655 235 725 285", "M731 289L717 286L723 276")
    arrow("M725 313Q655 363 589 313", "M583 309L597 312L591 322")
    for x in (560,755):
        arrow(f"M{x-20} 429c-76 17 -71 -69 -11 -37", f"M{x-23} 396l-14 -1l5 -11")
    for m,x,y in [(1,560,201),(3,656,101),(5,755,201),(2,560,299),
                  (6,755,299),(4,560,411),(7,755,411)]:
        f.dot(x,y,26,GREEN if m%2 else ORANGE)
        f.text(x,y+8,m,23,"white",True)
    f.text(662,490,"Each arrow gives the next number.",18)
    f.save("A187235.svg")


def labels(n,a,b):
    p = list(range(n))
    p[a],p[b] = p[b],p[a]
    scores = Counter()
    for i,j in combinations(range(n), 2):
        x,y = sorted((j-i,abs(p[j]-p[i])))
        g = gcd(x,y)
        scores[x//g,y//g] += 1
    return scores


def minimum():
    n,a,b = 32,9,21
    groups = labels(n,a,b)
    assert len(groups) == min(len(labels(n,i,j)) for i,j in combinations(range(n),2)) == 14
    assert sum(groups.values()) == 496 and groups[1,1] == 438
    f = Figure("An optimal single swap on a board of side 32",
               "The two orange rooks in rows 10 and 22 exchange columns. "
               "The resulting 496 pairs give 14 distinct directions.")
    f.text(237, 43, "Swap rows 10 and 22",24,bold=True)
    f.text(660, 43, "14 distinct directions",24,bold=True)
    x,y,s = 46,87,12
    f.box(x,y,s*n,s*n,"white")
    for j in (a,b):
        f.box(x,y+s*j,s*n,s,"#ffebd8")
        f.text(x-19,y+s*j+12,j+1,17,ORANGE,True)
        f.text(x+s*j+6,y-9,j+1,17,ORANGE,True)
    for i in range(n+1):
        c = "#96b7b5" if i%4==0 else "#dbe6e5"
        f.line(x,y+s*i,x+s*n,y+s*i,c)
        f.line(x+s*i,y,x+s*i,y+s*n,c)
    f.box(x,y,s*n,s*n,"none",INK,1.7)
    for j in range(n):
        cy = y+s*j+6
        cx = x+s*j+6
        if j not in (a,b):
            f.dot(cx,cy,4.4,GREEN)
        else:
            dest = x+s*(a+b-j)+6
            f.dot(cx,cy,4.6,"white",ORANGE,1.7)
            f.line(cx,cy,dest,cy,ORANGE,2)
            f.dot(dest,cy,6,ORANGE,"white",1)
    for i,(u,v) in enumerate(sorted(groups,key=lambda z: z[0]/z[1],reverse=True)):
        x = 482+192*(i//7)
        y = 111+55*(i%7)
        rise = 32*u/v
        f.line(x,y+rise/2,x+32,y-rise/2,GREEN,3)
        f.dot(x,y+rise/2,3.4,GREEN)
        f.dot(x+32,y-rise/2,3.4,GREEN)
        f.text(x+99,y+7,f"({u}, {v})",20)
    f.text(237,510,"30 rooks stay on the diagonal.",18)
    f.text(660,510,"Each pair of numbers gives the reduced gaps.",17)
    f.save("MinimumDirections.svg")


if __name__ == "__main__":
    semi()
    minimum()
