# A003192 · The 10 × 10 record

**61 jumps, one winning shape.** [Lean checks the route](../lean/Uncrossed/Ten.lean). An exhaustive [C++ search](ten.cpp) rules out longer paths and counts all ties. The search needs independent computational review.

![The path on a 10-by-10 board appears beside a second board numbering the same 62 squares in order.](../../problems/figures/Ten.svg)

The 62 numbered squares include the start. Each jump joins two centers by a straight line. No square repeats. Only consecutive jumps may meet, at their shared endpoint.

The [archive](../../literature/knight.md) credits Bernard Lemaire in 1976. [G. P. Jelliss](https://mayhematics.com/t/2n.htm) describes Robin Merson’s 1990 route. On 25 November 2026, [Jeff Sponaugle](https://oeis.org/A003192) established the maxima for sides 10–14 by a row-by-row computation. We found the pictured route independently with a beam search, keeping the most promising paths at each length. Lean checks it by kernel reduction. The [drawing program](../../problems/generate_ten.py) separately checks every move and intersection.

## Why 62 jumps are impossible

A path with 62 or more jumps has at least 61 **internal squares**, where the knight both arrives and leaves.

1. At least 31 lie in one half of the board. Flip the board if needed to put that half on top.
2. At least 16 of those lie in one quarter. A left-right flip can put that quarter in the upper left.

Flips preserve jumps and crossings. Every qualifying path therefore has a copy meeting all three thresholds.

| Region | Internal squares needed | Choices left after this region |
| --- | ---: | ---: |
| Upper left 5 × 5 | 16 | 4,526 |
| Top 5 × 10 | 31 | 3,707 |
| Whole 10 × 10 | 61 | 0 |

### How the search works

A square’s **degree** counts the chosen jumps touching it. An internal square has degree two, an endpoint one, an unused square zero.

Process the upper left quarter, the rest of the top half, then the bottom half. At each square try every subset of jumps to **later squares**, including the empty set. Jumps to earlier squares are already settled, so this fixes the square’s degree. Each undirected path determines exactly one sequence of choices.

Stop a branch as soon as any of these failures occurs.

- Two jumps cross or a square has degree three.
- A jump closes a cycle. An open path cannot contain one.
- More than two finished squares have degree one.
- A region falls short even if every remaining square in it becomes internal.

Later choices cannot repair any of these failures. The first two rows of the table allow disconnected pieces. The last row leaves no candidate.

## How many routes tie?

A 61-jump path has 60 internal squares. Lower the thresholds to **15, 30 and 60**. The same reflection argument covers every winning shape. Four sets of jumps survive.

For each survivor, trace the path under all eight rotations and reflections of the board. Start at the endpoint with the smaller row number, breaking ties by column. Sort the eight lists of squares. The first list is the same for all four survivors, and their combined lists contain eight distinct paths. Allowing either starting end gives **one shape, eight undirected paths and 16 directed paths**.

The [output](classify.txt) records each square as two digits, row then column, starting at 00. The [illustration checker](../../problems/generate_ten.py) independently generates all eight images from the Lean coordinates and compares the first list.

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

The board has 288 undirected jumps. Two cross when each jump’s endpoints lie strictly on opposite sides of the other’s line. Since a knight moves one square along one axis and two along the other, no square center lies inside a jump. This rules out missed contacts and overlaps. The program precomputes all crossings with integer determinants.

| Run | What it tests | Result |
| --- | --- | --- |
| Default | Reject cycles immediately | No path reaches 62 jumps |
| `--late` | Allow cycles until the final connectivity check | All 14 survivors are disconnected |
| `--control` | Lower only the full-board threshold to 60 | Two 61-jump paths. The stricter regional tests can miss ties |
| `--classify` | Lower all three thresholds | Four survivors, one shape |

[Recorded output](ten.txt) · [Two-page proof](TenProof.pdf) · [REVTeX source](TenProof.tex) · [Illustrated problem](../../problems/A003192.md) · [Problem index](../../README.md)
