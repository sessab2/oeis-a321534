# How few directions can rooks make?

Place one rook in each row and column of a square board. Exclude placements where every rook lies on one line. How few different directions can the pairs of rooks determine?

Use the scoring rule from [OEIS A321531](https://oeis.org/A321531). Take the two absolute gaps between a pair of rooks, put the smaller first and divide out their common factor. Gaps of 6 and 2 therefore give the label $(1,3)$. Peter Kagey also [asked about the minimum](https://peterkagey.com/problems/030/). We exclude straight lines because they give just one direction.

![A 32 by 32 board with 30 diagonal rooks. The rooks in rows 10 and 22 have exchanged columns. Fourteen reduced directions appear alongside.](figures/MinimumDirections.svg)

## The result near a diagonal

Start with a straight diagonal and swap the columns of two rooks. Call the lowest score among all such swaps $B(n)$.

**For every $n\ge32$, no noncollinear placement with at least $15n/16$ rooks on one long diagonal can beat $B(n)$.** A single swap meets that condition, so the bound is exact.

On the illustrated board, rows 10 and 22 exchange columns. The hollow circles show the vacated squares. Its 496 pairs give just 14 directions, the best score among all 496 possible swaps.

## How the proof works

Each displaced rook sees the rooks still on the diagonal. The proof counts the directions those pairs contribute and bounds how often labels can coincide. It treats equal and unequal displacement lengths separately.

The [combinatorial proof](../chess/Diagonals/NearDiagonal.pdf) uses a [C++ check](../chess/Diagonals/near.cpp) of three arithmetic bounds from 32 through 262,144. The [verification notes](../chess/Diagonals/NearCheck.md) explain how to reproduce it. [Lean covers separate restricted cases](../chess/lean/Diagonal/Swaps.md).

**Open question.** Does one swap always attain the [unrestricted minimum](../chess/Diagonals/README.md), even when the competing boards have few rooks on either diagonal?

[Problem index](../README.md) · [Earlier work](../literature/directions.md) · [Research scoreboard](../SCOREBOARD.md)
