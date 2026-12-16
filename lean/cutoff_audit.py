"""Independent check of the finite integer inequalities in RookFinite.lean.

This uses Python integer arithmetic. It does not elaborate Lean proofs.
"""
from math import gcd
from pathlib import Path

if not __debug__:
    raise SystemExit("Run Python with assertions enabled.")

import re

root = Path(__file__).resolve().parent
bounds = (root / "RookBounds.lean").read_text(encoding="utf-8")
cut_source = bounds.split("def cut (n : Nat) :=", 1)[1].split("theorem", 1)[0]
cut_points = [(int(t), int(r)) for t, r in
              re.findall(r"if n ≤ (\d+) then (\d+)", cut_source)]
last = int(re.search(r"else (\d+)\s*$", cut_source).group(1))
phi = [sum(gcd(a, n) == 1 for a in range(n)) for n in range(4001)]


def cut(n):
    return next((r for t, r in cut_points if n <= t), last)


def diag(B, r):
    return sum(max(0, r - (B + 2 - phi[q] + 4*(B - q + 1)))
               for q in range(B//2 + 1, B + 1))


def half(n):
    return sum(max(0, phi[q] - 2*(n - q) - 4)
               for q in range((n + 1)//2, n))


half_margin = min((half(n) - 3*(n - 1), n) for n in range(54, 4001))
assert half_margin[0] > 0
print("Minimum half-turn margin, with n:", half_margin)
for name, top, threshold in [
    ("middle", 799, lambda B: cut(B + 1) + 2),
    ("high", 4000, lambda B: max(134, (B + 1)//6 + 1)),
]:
    margins = []
    for B in range(top):
        t = threshold(B)
        if B + 1 >= t:
            margins.append((diag(B, t) - (t - 2), B))
    minimum = min(margins)
    assert minimum[0] > 0
    print(f"Minimum {name} diagonal margin, with B:", minimum)
for n in range(800):
    if n >= 150:
        assert cut(n) % 2 == 0 and cut(n) < n
    assert all(cut(B + 1) <= cut(n) for B in range(n))
print("All arithmetic cutoff checks passed")
