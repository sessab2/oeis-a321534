# Chessboard problems from the OEIS

What can you learn from a handful of chess pieces? Start with a small board, then follow the argument as the board grows.

![Four rooks make four directions, a knight visits three squares in two jumps, and seven queens share a hexagon.](problems/figures/Overview.svg)

[Four rooks and six lines](problems/A321531.md) · [Two knight jumps](problems/A187173.md) · [Seven queens on a hexagon](problems/A309746.md)

Explore 21 entries from the [On-Line Encyclopedia of Integer Sequences](https://oeis.org/). Each article includes a worked example and links to the mathematics behind it. The two companion questions grew out of the other puzzles.

## Rooks and directions

Place one rook in each row and column. Draw a line between every pair. Lines with the same slope after flipping or turning the board score just once.

| Article | Question | What we know |
| --- | --- | --- |
| [A321531](problems/A321531.md) | How many directions can you make? | An exact recurrence gives the maximum for every board size. |
| [A321532](problems/A321532.md) | How many boards tie for first? | The same recurrence counts every winner. |
| [A321534](problems/A321534.md) | Which winners are copies of one another? | Every winner has eight distinct views from side four onward. |
| [Companion question](problems/MinimumDirections.md) | How few directions can you make without lining up all the rooks? | One swap is best near a diagonal. The unrestricted case is open here. |

[How the three sequences fit together](RookDirections.md) · [Counts through side 19](order19/counts4-19.csv) · [Counting proof](any-order/AnyOrder.pdf) · [Symmetry proof](docs/EightImages.pdf)

## Knight tours

The starting square counts as the first visit. A **left-handed knight** jumps two squares forward and one to its left, choosing any of four directions as forward. A **king-knight** can make any king or knight move. Neither may land on a square twice.

| Squares visited | Moves | Left-handed knight | King-knight | Quadratic formula starts at side |
| ---: | ---: | --- | --- | ---: |
| 3 | 2 | [A187173](problems/A187173.md) | [A187851](problems/A187851.md) | 4 |
| 4 | 3 | [A187174](problems/A187174.md) | [A187852](problems/A187852.md) | 6 |
| 5 | 4 | [A187175](problems/A187175.md) | [A187853](problems/A187853.md) | 8 |
| 6 | 5 | [A187176](problems/A187176.md) | [A187854](problems/A187854.md) | 10 |
| 7 | 6 | [A187177](problems/A187177.md) | — | 12 |

[One counting trick](chess/Tours/README.md) proves all nine formulas and their generating functions. For either piece, a route of $k\ge2$ moves gives a counting formula that becomes quadratic **exactly at side $2k$**.

**[A003192 · How far can a knight go without crossing its trail?](problems/A003192.md)** Follow a 100-move path on a 15 × 15 board. The construction gives a lower bound at every size. Finding the longest possible path is a separate problem.

## Moves and placements

| Article | Question | What we know |
| --- | --- | --- |
| [A278211](problems/A278211.md) | Where should rooks stand to have the most moves? | The maximum is known at every size. From side eight there are 4,096 winning boards in 610 symmetry classes. |
| [A275815](problems/A275815.md) | Which arrangement gives queens the most moves? | Filling the border is the only way to win from side six onward. |
| [A278212](problems/A278212.md) | How do bishops compare with queens? | Their maximum is half the queen maximum, rounded down, at every positive size. |
| [Companion question](problems/QueenRunnerUp.md) | How close can queens get to the record without tying it? | From side six the gap is the smaller of $n-5$ and 5. |
| [A187235](problems/A187235.md) | Why do semi-bishops count rearrangements of numbers? | A reversible rule turns each placement into cycles of odd or even numbers. |

## Kings and hexagonal queens

| Article | Question | What we know |
| --- | --- | --- |
| [A387098](problems/A387098.md) | Can every row and column hold the same number of kings? | With $k$ per line, exactly two boards work at side $4k$. |
| [A390419](problems/A390419.md) | What changes if only the rows matter? | The threshold drops by one. With two per row the count jumps from 6 to 1,550 in one step. |
| [A309746](problems/A309746.md) | Can we fit a queen in every row of a hexagon? | Yes for sides 12 through 60 and infinitely many larger sizes. The full conjecture remains open here. |
| [A309669](problems/A309669.md) | When do twelve views count as one? | A symmetry theorem relates the two hexagon counts in four cases modulo 12. |

## Read the proofs or run the checks

[Collection of twelve short papers](chess/ChessProofs.pdf) · [Lean proof index](chess/README.md) · [Rook verification guide](VERIFICATION.md) · [Open questions](chess/ReviewNotes.md)

Lean is a proof assistant that checks each logical step. Our guides distinguish the general theorems, finite computations, and arguments that currently have only a written proof. Some finite checks rely on Lean's compiler. Each guide lists the dependencies.

From the repository root, use Python 3.9 or newer. The first two commands need only Python. For the proofs use the full Lean 4.24.0 distribution with its standard library and CaDiCaL. The last command also needs a C++17 compiler.

~~~sh
# Count the directions on small boards and check the illustrations
python3 -B any-order/rook_all.py 4 12
python3 -B problems/check_pages.py

# Check just the short tours
python3 -B chess/verify.py Tours

# Rebuild the proofs and run the supporting checks
python3 -B verify.py --modules --smoke
~~~

## About this project

This project began with Peter Kagey’s 2018 conjecture on A321534. OpenAI ChatGPT (Codex) developed the arguments, formalizations, programs and illustrations under the project owner’s direction. The work is available for independent review. We make no claim of priority, external peer review or OEIS approval.
