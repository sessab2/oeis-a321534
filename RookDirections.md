# One puzzle, three ways to count

Place one rook in each row and column. Join every pair. To name a direction, sort the two absolute gaps and reduce their ratio. Two across and four down gives $(1,2)$, as does one across and two up.

![All 24 ways to place four nonattacking rooks. Two boards score one, ten score two, four score three and eight score four.](problems/figures/A321532.svg)

The highlighted row gives all three answers. **Eight boards** score **four**. They are rotations and reflections of **one shape**.

| OEIS | Illustrated example | General result |
| --- | --- | --- |
| [A321531](https://oeis.org/A321531) | [What is the best score?](problems/A321531.md) | A recurrence gives the maximum at every positive size. |
| [A321532](https://oeis.org/A321532) | [How many boards tie for first?](problems/A321532.md) | The same recurrence counts all the winners. |
| [A321534](https://oeis.org/A321534) | [How many up to symmetry?](problems/A321534.md) | Divide the number of winners by eight for every $n\ge4$. |

## Find the score and the winners together

**The fewest repeats win.** Four rooks give six pairs. The winners use four directions, so two pairs repeat earlier directions.

Fill each column in turn, trying every unused row. Allow no repeats at first. Stop a branch once it exceeds the allowance, since a repeat can never disappear. Increase the allowance one at a time. The first positive count gives all winners.

The [two-page proof](any-order/AnyOrder.pdf) also counts boards by score in one polynomial. Each row of the picture supplies a term. Read the exponent as the score and the coefficient as the number of boards.

$$
H_4(z)=2z+10z^2+4z^3+8z^4.
$$

[Lean](any-order/AnyOrder.lean) checks the recurrence and score counts. The polynomial identity has a written proof. Both methods can be slow. See the [programs](any-order/README.md) and [REVTeX source](any-order/AnyOrder.tex).

## Why eight?

A board can look the same after a turn. A winner on a board of side four or more never does. [Try a swap](problems/A321534.md) to see how symmetry can cost points.

[Short proof](docs/EightImages.pdf) · [Detailed estimates](PROOF.md) · [Lean proof with compiled finite checks](A321534.lean)

## How far have the counts been computed?

At side 19 the answers are **80 directions, 24 winners and 3 classes**. [Lean checks the examples](order19/Witnesses19.lean). [Two exhaustive searches](order19/README.md) establish completeness.

Our [table](order19/counts4-19.csv) covers sides 4–19. The [earlier computations](literature/directions.md) we found reach 13 for the maximum and 12 for both counts.

Does the maximum divided by $n^2$ converge? The [research notes](research/README.md) give bounds, leaving convergence open.

[Illustrated problem index](README.md) · [Research scoreboard](SCOREBOARD.md) · [Verification](VERIFICATION.md)
