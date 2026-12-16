# One puzzle, three ways to count

Place one rook in each row and column of a square board. Join every pair with a line. How many different directions can you make?

Sort the two gaps and reduce the ratio. A line two squares across and four down gives $(1,2)$, just like one across and two up. Each direction scores once.

![All 24 ways to place four nonattacking rooks. Two boards score one, ten score two, four score three and eight score four.](problems/figures/A321532.svg)

Look at the highlighted row. The best score is **four**. There are **eight** boards with that score. They are all turns or reflections of **one** board.

| OEIS | Illustrated example | General result |
| --- | --- | --- |
| [A321531](https://oeis.org/A321531) | [What is the best score?](problems/A321531.md) | A recurrence gives the maximum at every positive size. |
| [A321532](https://oeis.org/A321532) | [How many boards tie for first?](problems/A321532.md) | The same recurrence counts all the winners. |
| [A321534](https://oeis.org/A321534) | [How many up to symmetry?](problems/A321534.md) | Divide the number of winners by eight for every $n\ge4$. |

## Find the score and the winners together

Four rooks make six pairs. On each winning board four pairs supply new directions and two repeat old ones. **The fewest repeats win.**

Fill one column at a time. Try all rows, allowing no repeats at first. Adding a rook can never undo a repeat, so stop an attempt as soon as it exceeds the allowance. Raise the allowance one at a time. The first positive count gives the number of winners.

The [two-page proof](any-order/AnyOrder.pdf) gives the recurrence and a second method that counts all scores in a single polynomial. For the picture above, read each row as a term. The exponent gives the score and the coefficient gives the number of boards.

$$
H_4(z)=2z+10z^2+4z^3+8z^4.
$$

[Lean](any-order/AnyOrder.lean) verifies the recurrence and the counts at every score. The polynomial formula has a separate written proof. Both methods can be expensive to evaluate. See the [programs and checks](any-order/README.md) and [REVTeX source](any-order/AnyOrder.tex).

## Why eight?

A square has eight symmetries, but some placements look the same after a turn. The surprise is that a winning placement never does once the board is at least four squares wide.

[See the eight views and try a swap](problems/A321534.md), then read the [three-page proof](docs/EightImages.pdf). The [detailed argument](PROOF.md) follows the estimates used in [Lean](A321534.lean), including the finite checks that rely on the Lean compiler.

## How far have the counts been computed?

At side 19 the three answers are **80 directions, 24 winning boards and 3 symmetry classes**. [Two exhaustive searches](order19/README.md) establish that the list is complete. [Lean checks the 24 examples](order19/Witnesses19.lean). The [table](order19/counts4-19.csv) gives all three counts for sides 4 through 19.

The [earlier computations](literature/directions.md) we found reach side 13 for the maximum and side 12 for the two winner counts.

Does the maximum divided by $n^2$ approach a limit? The [research notes](research/README.md) give bounds. Convergence remains open here.

[Illustrated problem index](README.md) · [Research scoreboard](SCOREBOARD.md) · [Verification](VERIFICATION.md)
