# Open questions and companion counts

See the [scoreboard](../SCOREBOARD.md) for the scope of each proof and the [literature review](../literature/README.md) for prior results. These AI-assisted notes are for review before any proposed OEIS change.

## Two questions from the OEIS

- [A003192](https://oeis.org/A003192) asks for the maximum number of uncrossed knight moves. Jeff Sponaugle established the maxima for sides 10–14 in November 2026. The [10 × 10 search](Uncrossed/README.md) also finds one winning shape. The [bounds](lean/Uncrossed/Dense.md) show that the number of missed squares grows linearly with the side length. An exact formula for every size remains open here.
- [A309746](https://oeis.org/A309746) asks whether every hexagon of side at least 12 admits a full set of nonattacking queens. We have [full placements](HexQueens/README.md) for sides 12 through 60 and [infinitely many more sizes](HexQueens/Growth.md). We can [leave at most six rows empty](lean/HexQueens/NearFull.md) for every side from 12. The full conjecture remains open here.

## Rook moves

[A278211](https://oeis.org/A278211) gives the maximum number of moves for any number of friendly rooks. Chai Wah Wu's construction attains $4(n-2)^2+8$. [The paper](Moves/RookMoves.pdf) proves this is the maximum at every $n\ge7$.

Two companion counts follow from the classification. Count a placement as a subset of board squares, allowing the empty set. That convention gives two optimal subsets at order 1.

| Board size | 1 | 2 | 3 | 4 | 5 | 6 | 7 | Every size from 8 onward |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Optimal subsets | 2 | 2 | 12 | 2 | 31 | 32 | 19568 | 4096 |
| Up to rotations and reflections | 2 | 1 | 5 | 1 | 11 | 9 | 2771 | 610 |

For $n\ge8$, exactly $\binom4j 2^j 6^{4-j}$ optimal subsets contain $4n-12+j$ rooks, $0\le j\le4$. The other piece counts give zero.

The [Lean proofs](lean/RookMoves/README.md) cover the maximum at every order and all the stated counts for $n\ge8$. The smaller tie counts use exhaustive search.

## Balanced kings

For positive $k$, [A387098](https://oeis.org/A387098) has a nonzero count precisely at $n\ge4k$ and at the exceptional $(1,1)$. There are two boards at $4k$. The lower bound on size and the two equality cases are [due to earlier work](../literature/kings.md). Both facts are [verified in Lean](BalancedKings/KingsComplete.lean). For each fixed $k$ the separate [asymptotic argument](BalancedKings/BalancedKings.pdf) gives

$$
T(n,k)\sim \frac{(nk)!}{(k!)^{2n}}\,e^{-(3k-1)^2/2}.
$$

## Three proposed conjectures

1. **Minimum directions.** Place one rook in each row and column. Exclude collinear boards. Use the direction convention of [A321531](https://oeis.org/A321531). Is the least score always attained by interchanging just two rows of the main diagonal? The [restricted theorem](Diagonals/Diagonals.pdf) proves it on the two diagonals for $n\ge4$. The [near-diagonal theorem](Diagonals/NearDiagonal.pdf) with its [finite check](Diagonals/NearCheck.md) rules out any counterexample with at least $15n/16$ rooks on one long diagonal. Full searches agree through 29. The proposed sequence, starting at $n=3$, is

   2, 2, 2, 3, 3, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 10, 10, 11, 11, 12, 12.

2. **More room for kings.** Does $(k!)^{2n}T(n,k)/(nk)!$ increase strictly at every step from $n=4k$ onward? Page 5 of [BalancedKings.pdf](BalancedKings/BalancedKings.pdf) proves this for $k=1$ and eventually for each fixed $k\ge2$. The $k=1$ case has an [earlier proof](https://theoremdb.org/records/R1696/). The open part is the starting point for all $k\ge2$.

3. **Sixfold symmetry.** For the hexagonal queens of [A309746](https://oeis.org/A309746), let $S(n)$ count placements fixed under a 60-degree rotation. Is $S(3t+1)>0$ for every $t\ge8$ with $t\equiv0,1\pmod4$? The [certificates](HexQueens/certificates.txt) cover the permitted cases through $t=43$. The [paper](HexQueens/HexQueens.pdf) proves the congruence restriction and supplies infinitely many examples. This is a more restrictive placement condition than the original question.
