# Chessboard problems from the OEIS

**[Research scoreboard](SCOREBOARD.md)** · [Earlier work](literature/README.md) · [16 papers](chess/ChessProofs.pdf) · [Lean proofs](chess/README.md) · [Run the checks](VERIFICATION.md)

Draw six lines between four rooks. How many different directions can you make? Or guide a knight across a board without ever crossing its trail.

![Four rooks make four directions, a knight visits three squares in two jumps, and seven queens share a hexagon.](problems/figures/Overview.svg)

[Four rooks and six lines](problems/A321531.md) · [Two knight jumps](problems/A187173.md) · [Seven queens on a hexagon](problems/A309746.md)

Explore 21 entries from the [On-Line Encyclopedia of Integer Sequences](https://oeis.org/) and two related puzzles. The [scoreboard](SCOREBOARD.md) separates known results, possible discoveries and open questions.

## Rooks and directions

Put one rook in each row and column. Join each pair with a line. Lines with the same slope after flips or quarter turns count just once.

| Puzzle | Answer |
| --- | --- |
| [A321531 · How many directions can you make?](problems/A321531.md) | Four on a 4 × 4 board. A recurrence gives the maximum at any size. |
| [A321532 · How many boards tie for first?](problems/A321532.md) | Eight on that same board. The recurrence counts all ties. |
| [A321534 · Which winners are copies of one another?](problems/A321534.md) | From side four onward, every winner has eight distinct views. Divide the tie count by eight. |
| [How few directions can you make?](problems/MinimumDirections.md) | A single swap is best near a diagonal. The unrestricted minimum remains open here. |

[How the three sequences fit together](RookDirections.md) · [Counts through side 19](order19/counts4-19.csv)

## How far can a knight go?

**[A003192 · An uncrossed knight path](problems/A003192.md)**

Jeff Sponaugle [established the record](literature/knight.md) of **61 moves** on a 10 × 10 board. How many routes tie? Our [exhaustive search](chess/Uncrossed/README.md) finds just **one shape**. Rotate it, reflect it or trace it backward to get every winner.

As the board grows, the [best routes](chess/lean/Uncrossed/Dense.md) visit a fraction of squares approaching 100%. The exact maximum at every size remains open here.

## How many routes fit?

For these short tours the order of visits matters. Count the starting square and never land on a square twice. The **left-handed knight** faces any of four directions, then jumps two squares forward and one to its left. The **king-knight** can make any king or knight move.

| Visits | Jumps | Left-handed knight | King-knight |
| ---: | ---: | --- | --- |
| 3 | 2 | [A187173](problems/A187173.md) | [A187851](problems/A187851.md) |
| 4 | 3 | [A187174](problems/A187174.md) | [A187852](problems/A187852.md) |
| 5 | 4 | [A187175](problems/A187175.md) | [A187853](problems/A187853.md) |
| 6 | 5 | [A187176](problems/A187176.md) | [A187854](problems/A187854.md) |
| 7 | 6 | [A187177](problems/A187177.md) | — |

[One counting trick](chess/Tours/README.md) proves all nine formulas. For either piece and any $k\ge2$ moves, the count becomes a quadratic in the board size exactly at side $2k$.

## Moves and placements

| Puzzle | Answer |
| --- | --- |
| [A278211 · Where should rooks stand for the most moves?](problems/A278211.md) | From side eight, each corner has eight choices. That gives 4,096 winning boards. |
| [A275815 · What about queens?](problems/A275815.md) | From side six, filling just the border is the unique winner. |
| [A278212 · How do bishops compare?](problems/A278212.md) | At every size their maximum is half the queen maximum, rounded down. |
| [How close can queens get to the record without tying it?](problems/QueenRunnerUp.md) | From side six the gap is the smaller of $n-5$ and 5. |
| [A187235 · What do semi-bishops have to do with permutations?](problems/A187235.md) | A reversible rule turns each placement into cycles of odd or even numbers. |

## Kings and hexagonal queens

| Puzzle | Answer |
| --- | --- |
| [A387098 · Can every row and column hold two kings?](problems/A387098.md) | On an 8 × 8 board there are two ways. The proof works for any number per line. |
| [A390419 · What if only rows matter?](problems/A390419.md) | With two kings per row, the count jumps from 6 to 1,550 when the side grows from seven to eight. |
| [A309746 · Can every row of a hexagon hold a queen?](problems/A309746.md) | Yes for sides 12 through 60 and infinitely many larger sizes. For every side from 12 we can leave at most six rows empty. Filling all rows at every size is open. |
| [A309669 · When do twelve views count as one?](problems/A309669.md) | If the side leaves remainder 2, 3, 6 or 11 on division by 12, every solution has twelve distinct views. |

## Check the mathematics

Lean is a proof assistant that checks logical steps. The [proof index](chess/README.md) and [verification guide](VERIFICATION.md) distinguish general theorems from finite searches, explain where compiler evaluation is used, and list the commands for individual results.

<details>
<summary>Run the checks locally</summary>

From the repository root, use Python 3.9 or newer. The first two commands need only Python. For the proofs use Lean 4.24.0 with the bundled standard library and CaDiCaL. The last command also needs a C++17 compiler.

~~~sh
# Count rook directions on two small boards and check the illustrations
python3 -B any-order/rook_all.py 4 12
python3 -B problems/check_pages.py

# Check the knight proofs in Lean
python3 -B chess/verify.py Tours Uncrossed

# Rebuild all formal proofs and run the short searches, including the 10 × 10 upper bound
python3 -B verify.py --modules --smoke
~~~

</details>

## About the project

This project began with [Peter Kagey’s 2018 conjecture](problems/A321534.md). OpenAI ChatGPT (Codex) developed the arguments, formalizations, programs and illustrations under the project owner’s direction. The [literature review](literature/README.md) credits earlier work. These results are offered for independent review. We make no claim of priority or OEIS approval.

[Questions still under investigation](chess/ReviewNotes.md)
