# A003192 at side ten

**The longest uncrossed knight path on a 10 × 10 board has 61 moves.** The lower bound is an explicit example checked by Lean. The upper bound uses an exhaustive C++ search. The search is the part of the proof that needs independent computational review. Read the [two-page proof](TenProof.pdf) or its [REVTeX source](TenProof.tex).

![The path on a 10-by-10 board appears beside a second board numbering the same 62 squares in order.](../../problems/figures/Ten.svg)

[Jeff Sponaugle](https://oeis.org/A003192) established the maxima for sides 10–14 on 25 November 2026 by a row-by-row computation. Our search also [counts all ties](../../literature/knight.md) at side ten.

## An example with 61 moves

A path visits each square at most once. Draw each move as a straight segment between square centers. Only consecutive segments may meet, at their shared endpoint. Count the jumps, so the picture with 62 numbered squares gives 61 moves.

The [archived record](../../literature/knight.md) credits Bernard Lemaire in 1976. [G. P. Jelliss](https://mayhematics.com/t/2n.htm) describes Robin Merson’s 1990 route. We found the example above independently using a beam search, which keeps the most promising partial paths at each length. Its coordinates are in [Ten.lean](../lean/Uncrossed/Ten.lean). Lean verifies the example by kernel reduction. The [drawing program](../../problems/generate_ten.py) reads those same coordinates and checks the moves and intersections independently.

## Why 62 moves are impossible

Imagine a longer path. Call a square **internal** if the knight arrives there and then leaves it. A path with at least 62 moves has at least 61 internal squares, plus its two endpoints.

1. One half of the board contains at least 31 internal squares. Reflect the board from top to bottom if needed to make that the top half.
2. One quarter in the top half contains at least 16 internal squares. Reflect from left to right if needed to make that the upper left.

These reflections preserve every move and crossing. They reduce the search to three tests on the number of internal squares.

| Region | Required | Partial choices surviving when the region is finished |
|---|---:|---:|
| Upper left 5 × 5 | 16 | 4,526 |
| Top 5 × 10 | 31 | 3,707 |
| Whole 10 × 10 | 61 | 0 |

### What the search counts

Work with an unordered set of moves. Each square touches at most two chosen moves. It is internal if it touches two, an endpoint if it touches one, and unused if it touches none.

Visit squares in a fixed order, finishing the upper left quarter first, the rest of the top half next, and the bottom half last. At a square, choose which jumps to **later** squares to include. Try every subset that keeps the degree at most two, including the empty set. Any jumps to earlier squares were already decided. When we leave a square its degree is final.

Every possible path has exactly one such sequence of decisions. We can discard a branch as soon as any of these happens.

- Two selected jumps cross, or some square would have degree three.
- Adding a move closes a cycle. No subset of an open path can contain a cycle.
- More than two finished squares have degree one.
- Even making every unfinished square in one of the three regions internal would miss its required count.

Each rejection remains valid no matter which jumps are added later. The first two rows of the table count partial edge sets, which may still be disconnected. The last row shows none reach the required total. Together with the example this proves the stated maximum.

## Is there more than one winning route?

Only one, if we allow reflecting the board, rotating it and walking the path backward.

A 61-move path has 60 internal squares. To find *every* optimum, adjust all three thresholds to **15, 30 and 60**. The reflection argument puts at least one copy of every optimum in this search. Four edge sets survive. Some paths have more than one way to satisfy the regional conditions, so we still need to check whether the four sets are related.

For each set, follow the path from one endpoint to the other. Apply each of the eight board symmetries and, if needed, reverse the order so the endpoint with the lower row number comes first, breaking ties by column. Sort the resulting lists of squares. All four winners have the same first list. The union contains eight distinct lists. This proves there is **one shape, eight undirected paths and sixteen directed paths**.

[Classification output](classify.txt) gives the first list. Each square is written as two digits, row then column, starting at 00. The [illustration checker](../../problems/generate_ten.py) independently forms the eight images from Lean’s coordinates and compares the first list.

## Reproduce the calculation

From the repository root, use Lean 4.24.0, Python 3.9 or newer and a C++17 compiler.

~~~sh
python3 -B chess/verify.py Uncrossed
cd chess/Uncrossed
c++ -std=c++17 -O3 ten.cpp -o ten
./ten
./ten --late
./ten --control
./ten --classify
~~~

[Source](ten.cpp) · [Recorded output](ten.txt) · [Article](../../problems/A003192.md) · [OEIS](https://oeis.org/A003192) · [Problem index](../../README.md)

The board has 288 undirected knight moves. Two moves cross if the endpoints of each lie on strictly opposite sides of the other’s line. A knight segment has no integer point in its interior, since its coordinate differences are one and two. This excludes overlooked contacts or overlapping segments. The search precomputes all crossing pairs using integer determinants.

The default run rejects a cycle as soon as its last edge joins vertices already connected. To check that this shortcut is unnecessary, the second run allows cycles and postpones the connectivity check until the board is complete. It leaves 14 edge sets. None is a single path with two endpoints.

The control run keeps the same two regional requirements and lowers the whole-board requirement to 60 internal squares. It finds two paths of 61 moves. This is a test of the search. Its regional requirements can miss some paths of this length. The longer classification run relaxes both of those requirements and counts every symmetry class.
