"""Draw the actual queen certificates in cube coordinates on pointy hexagons."""
from pathlib import Path
from math import sqrt, sin, cos, radians

BASE = Path(__file__).resolve().parent
INK, GREEN, ORANGE = "#183c4a", "#006558", "#c45b24"


def sample(n):
    if n == 4:
        xy = [(0,0), (1,2), (2,-3), (-3,1), (-1,-2), (-2,3), (3,-1)]
        return [(x,y,-x-y) for x,y in xy]
    for line in (BASE.parent / "chess/HexQueens/witnesses.txt").read_text().splitlines():
        size, *ys = map(int, line.split())
        if n == size:
            return [(x,y,-x-y) for x,y in enumerate(ys,1-n)]
    raise ValueError(n)


def rotate(q):
    x,y,z = q
    return -y,-z,-x


def mirror(q):
    x,y,z = q
    return y,x,z


def draw(n, board, cx, cy, scale, marker):
    assert len(board) == 2*n-1
    assert all(x+y+z == 0 and max(abs(x),abs(y),abs(z)) < n for x,y,z in board)
    values = [(x,y,z,x-y,y-z,z-x) for x,y,z in board]
    assert all(len(set(v)) == len(board) for v in zip(*values))

    def loc(x,y):
        return cx+scale*(x+y/2), cy-scale*sqrt(3)*y/2

    out = []
    for fill in ("#ffffff", "#e1edeb", "#f2f7f5"):
        color = ("#ffffff", "#e1edeb", "#f2f7f5").index(fill)
        points = []
        for x in range(1-n, n):
            for y in range(1-n, n):
                if abs(x+y) >= n or (x-y)%3 != color:
                    continue
                u,v=loc(x,y)
                corners = [(u+scale/sqrt(3)*cos(radians(a)),v+scale/sqrt(3)*sin(radians(a)))
                           for a in range(30,360,60)]
                points.append("M"+" ".join(f"{i:.2f},{j:.2f}" for i,j in corners)+"Z")
        out.append(f'<path d="{" ".join(points)}" fill="{fill}" stroke="#a6bfbd" stroke-width="0.75"/>')
    for i,(x,y,_) in enumerate(board):
        u,v=loc(x,y)
        col=ORANGE if i==marker else GREEN
        out.append(f'<circle cx="{u:.2f}" cy="{v:.2f}" r="{scale*.395:.2f}" fill="{col}"/>')
    return out


def label(x,y,s,size=20,color=INK):
    return f'<text x="{x}" y="{y}" fill="{color}" font-family="Arial, sans-serif" font-size="{size}" font-weight="600" text-anchor="middle">{s}</text>'


def svg(name,title,height,blocks):
    xs=[f'<svg xmlns="http://www.w3.org/2000/svg" width="880" height="{height}" viewBox="0 0 880 {height}">',
        f'<title>{title}</title>', f'<rect width="880" height="{height}" rx="14" fill="#f7faf9"/>']
    for block in blocks:
        xs.extend(block)
    (BASE/"figures"/(name+".svg")).write_text("\n".join(xs+["</svg>",""]))


def main():
    svg("A309746", "Seven and twenty-three queens on hexagons", 446, [
        [label(209,40,"Side 4"),label(654,40,"Side 12")],
        draw(4,sample(4),209,225,48,None),
        draw(12,sample(12),654,225,16,None),
        [label(209,416,"7 queens",19,GREEN),label(654,416,"23 queens",19,GREEN)]])
    board=sample(14)
    orbit=set()
    for start in (board,list(map(mirror,board))):
        b=start
        for _ in range(6):
            orbit.add(frozenset(b))
            b=list(map(rotate,b))
    assert len(orbit)==12
    svg("A309669", "Three views of a single side-14 solution", 327,[
        [label(149,38,"Original"),label(440,38,"Turn by 60°"),label(731,38,"Reflect")],
        draw(14,board,149,183,10,0),
        draw(14,list(map(rotate,board)),440,183,10,0),
        draw(14,list(map(mirror,board)),731,183,10,0)])
    # The three small examples on the front page are genuine board positions.
    intro=[]
    for j,(start,title,desc) in enumerate(((28,"Rook directions","4 different directions"),
                                           (320,"Knight tours","3 squares, 2 jumps"),
                                           (612,"Hexagonal queens","7 queens, 6 line tests"))):
        center=start+120
        intro+=[label(center,36,title,21),label(center,256,desc,17,GREEN)]
        if j==2:
            intro+=draw(4,sample(4),center,142,26,None)
            continue
        board_size=4
        points=[(0,3),(1,1),(2,0),(3,2)] if j==0 else [(0,0),(1,2),(3,1)]
        if not j:
            from math import gcd
            ds=set()
            for i,(x,y) in enumerate(points):
                for u,v in points[:i]:
                    a,b=sorted((abs(x-u),abs(y-v)))
                    g=gcd(a,b)
                    ds.add((a//g,b//g))
            assert len(ds)==4
        def locate(p):
            return center-63+42*p[0],79+42*p[1]
        for i in range(4):
            for k in range(4):
                x,y=locate((i,k))
                col="#dceae7" if (i+k)%2 else "#ffffff"
                intro.append(f'<rect x="{x-21}" y="{y-21}" width="42" height="42" fill="{col}" stroke="#b7ceca"/>')
        for i,p in enumerate(points):
            for q in (points[:i] if j==0 else points[max(0,i-1):i]):
                x,y=locate(p)
                u,v=locate(q)
                intro.append(f'<path d="M{x} {y}L{u} {v}" stroke="{GREEN}" stroke-width="{2 if j==0 else 4}"/>')
        for i,p in enumerate(points):
            x,y=locate(p)
            col=ORANGE if i==0 else GREEN
            if j==0:
                intro.append(f'<path d="M-13 13H13V8H10L8 5V-2L12-6V-13H6V-9H3V-13H-3V-9H-6V-13H-12V-6L-8-2V5L-10 8H-13Z" fill="{col}" stroke="white" stroke-width="1.4" transform="translate({x} {y})"/>')
            else:
                intro+=[f'<circle cx="{x}" cy="{y}" r="14" fill="{col}"/>',label(x,y+6,i+1,17,"white")]
    svg("Overview","Rook directions, knight tours and hexagonal queens",279,[intro])


if __name__=="__main__":
    main()
