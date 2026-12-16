"""Draw and independently verify the 15 x 15 example. Python 3.9+."""
from pathlib import Path
from itertools import combinations

def walk(k, w):
    for t in range(k):
        y = 3*t
        for i in range(w+1):
            yield (i+2, y+2+2*(i%2))
        yield (w+3, y)
        yield (w+4, y+2)
        for i in range(w, -1, -1):
            yield (i+2, y+3+2*(i%2))
        yield (0, y+4)
    yield (2, 3*k+2)

def orient(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])

def draw():
    p = list(walk(4, 10))
    assert len(set(p)) == len(p) == 101
    assert all(0 <= x < 15 and 0 <= y < 15 for x,y in p)
    edges = list(zip(p,p[1:]))
    for (x,y),(u,v) in edges:
        assert (x-u)**2+(y-v)**2 == 5
    for (a,b),(c,d) in combinations(edges,2):
        assert orient(a,b,c)*orient(a,b,d) >= 0 or orient(c,d,a)*orient(c,d,b) >= 0
    ink,green,rust = '#183c4a','#006558','#C45B24'
    out = ['<svg xmlns="http://www.w3.org/2000/svg" width="880" height="560" viewBox="0 0 880 560">',
           '<title>One hundred noncrossing knight moves on a 15 by 15 board</title>',
           '<rect width="880" height="560" fill="#f7faf9"/>',
           '<g font-family="Arial, sans-serif" fill="#183c4a">']
    for i in range(15):
        for j in range(15):
            bg = '#e3eeeb' if (i+j)%2 else '#ffffff'
            out.append(f'<rect x="{30+33*i}" y="{32+33*j}" width="33" height="33" fill="{bg}"/>')
    def pt(a):
        return 46.5+33*a[0],510.5-33*a[1]
    for i,(a,b) in enumerate(edges):
        x,y = pt(a)
        u,v = pt(b)
        color = rust if i%25 in (10,11,12,23,24) else green
        out.append(f'<path d="M{x} {y}L{u} {v}" stroke="{color}" stroke-width="3.5"/>')
    for i,a in enumerate(p):
        x,y=pt(a)
        r=9 if i in (0,100) else 3.2
        out.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{ink}"/>')
    def line(s,y,size=19,color=ink,bold=False):
        wt=700 if bold else 400
        out.append(f'<text x="554" y="{y}" font-size="{size}" font-weight="{wt}" fill="{color}">{s}</text>')
    line('15 × 15 board',68,29,ink,True)
    line('Start at the lower dot.',106)
    line('Finish at the upper dot.',132)
    line('Two zigzags',192,23,green,True)
    line('10 jumps right, then 10 left.',222)
    line('The return trip stays one',248)
    line('square above the first.',274)
    line('Two turns',326,23,rust,True)
    line('3 jumps on the right edge,',356)
    line('2 on the left edge.',382)
    line('25 moves per pair',444,23,ink,True)
    line('4 pairs = 100 moves',481,25,ink,True)
    out += ['</g>','</svg>']
    dst=Path(__file__).resolve().parent/'figures'/'A003192.svg'
    dst.parent.mkdir(exist_ok=True)
    dst.write_text('\n'.join(out)+'\n', encoding='utf-8')

if __name__ == '__main__':
    draw()
