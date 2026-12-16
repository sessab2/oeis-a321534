"""Read the arithmetic certificates in NearFull.lean and check every side at once.

Run with Python 3.9+ in chess/lean/HexQueens. An optional argument n >= 61
prints the axial coordinates of an actual placement of side n.
"""
from pathlib import Path
import re
import sys


def lines(x, y):
    """Orient each line number to increase along the step (1,2)."""
    return x, y, x+y, y-x, x+2*y, 2*x+y


def read_certificates():
    text = Path(__file__).with_name("NearFull.lean").read_text(encoding="utf-8")
    blocks = re.findall(r"private def base(\d+) : List Segment :=\s*\[(.*?)\]", text, re.S)
    assert [int(k) for k, _ in blocks] == list(range(61, 121))
    return {int(k): [tuple(map(int, p.split(","))) for p in re.findall(r"⟨([^⟩]+)⟩", block)]
            for k, block in blocks}


def verify(base, segments):
    assert len(segments) == 12
    assert all(b > 0 for x, y, dx, dy, b in segments)
    deficit = 2*base - 1 - sum(b for x, y, dx, dy, b in segments)
    assert 0 <= deficit <= 6
    for axis, step in enumerate(lines(1, 2)):
        earlier = []
        for x, y, dx, dy, b in segments:
            first = lines(x, y)[axis]
            last = first + step*(b-1)
            start_rate = lines(dx, dy)[axis]
            end_rate = start_rate + 10*step
            if axis < 3:
                assert 1-base <= first <= last < base
                assert -60 <= start_rate <= end_rate <= 60
            # Each segment keeps its residue class modulo the step.
            assert start_rate % step == 0
            for lo, hi, u, v in earlier:
                if (first-lo) % step:
                    continue
                assert (last < lo and end_rate <= u) or (hi < first and v <= start_rate)
            earlier.append((first, last, start_rate, end_rate))
    return deficit


def placement(n, certificates):
    assert n >= 61
    t, r = divmod(n-61, 60)
    for x, y, dx, dy, b in certificates[61+r]:
        for i in range(b+10*t):
            yield x+dx*t+i, y+dy*t+2*i


def direct(n, certificates):
    army = list(placement(n, certificates))
    assert 2*n-7 <= len(army) <= 2*n-1
    seen = [set() for _ in range(6)]
    for x, y in army:
        z = -x-y
        assert max(abs(x), abs(y), abs(z)) < n
        for values, v in zip(seen, (x, y, z, x-y, y-z, z-x)):
            assert v not in values
            values.add(v)


def main():
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    certificates = read_certificates()
    gaps = [verify(n, ss) for n, ss in certificates.items()]
    print("Verified 60 certificates, covering every side n >= 61.")
    print("Largest deficit from 2n-1 =", max(gaps))
    for n in range(61, 241):
        direct(n, certificates)
    print("Direct coordinate checks passed for sides 61 through 240.")
    if len(sys.argv) == 2:
        n = int(sys.argv[1])
        if n < 61:
            raise SystemExit("Choose a side of at least 61.")
        for x, y in placement(n, certificates):
            print(x, y)


if __name__ == "__main__":
    main()
