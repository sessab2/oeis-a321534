# How few directions can rooks make?

Place one rook in each row and column. Exclude straight lines, which give just one direction. How few directions can remain?

As in [OEIS A321531](https://oeis.org/A321531), sort the two absolute gaps and reduce their ratio. Gaps of 6 and 2 give $(1,3)$. Peter Kagey [asked about the minimum](https://peterkagey.com/problems/030/).

![A 32 by 32 board with 30 diagonal rooks. The rooks in rows 10 and 22 have exchanged columns. Fourteen reduced directions appear alongside.](figures/MinimumDirections.svg)

## The result near a diagonal

Start with a straight diagonal and swap the columns of two rooks. Call the lowest score among all such swaps $B(n)$.

**For every $n\ge32$, no noncollinear placement with at least $15n/16$ rooks on one long diagonal can beat $B(n)$.** A single swap meets that condition, so the bound is exact.

On this 32 × 32 board, rows 10 and 22 exchange columns. The hollow circles mark the old squares. The 496 pairs give just 14 directions, the fewest of any swap.

## How the proof works

Join each displaced rook to those still on the diagonal. The proof bounds how often these lines repeat a direction, treating equal and unequal displacements separately.

The [combinatorial proof](../chess/Diagonals/NearDiagonal.pdf) uses a [C++ check](../chess/Diagonals/near.cpp) of three arithmetic bounds from 32 through 262,144. The [verification notes](../chess/Diagonals/NearCheck.md) explain how to reproduce it. [Lean covers separate restricted cases](../chess/lean/Diagonal/Swaps.md).

**Open question.** Does one swap always attain the [unrestricted minimum](../chess/Diagonals/README.md), even when the competing boards have few rooks on either diagonal?

[Problem index](../README.md) · [Earlier work](../literature/directions.md) · [Research scoreboard](../SCOREBOARD.md)
