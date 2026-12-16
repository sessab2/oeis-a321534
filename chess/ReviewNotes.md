# Open questions and companion counts

[Research scoreboard](../SCOREBOARD.md) · [Earlier work](../literature/README.md) · AI-assisted notes for review before any OEIS submission

## Two questions from the OEIS

- **How far can a knight go without crossing its path?** [A003192](https://oeis.org/A003192) records the maxima. Jeff Sponaugle settled sides 10–14 in November 2026. Our [10 × 10 search](Uncrossed/README.md) finds one winning shape. The [number of missed squares](lean/Uncrossed/Dense.md) grows linearly with side length. An exact formula remains open here.
- **Can queens fill every hexagon of side $n\ge12$?** For [A309746](https://oeis.org/A309746) we have full placements at [sides 12–60](HexQueens/README.md) and [infinitely many other sizes](HexQueens/Growth.md). We can always [fill all but at most six rows](lean/HexQueens/NearFull.md).

## Three conjectures

1. **Minimum directions.** Place one rook in each row and column, excluding straight lines. For $n\ge3$, can one swap from the main diagonal always attain the fewest [directions](https://oeis.org/A321531)? [Two-diagonal boards](Diagonals/Diagonals.pdf) satisfy the bound for $n\ge4$. The [near-diagonal proof](Diagonals/NearDiagonal.pdf) and [finite check](Diagonals/NearCheck.md) exclude counterexamples with at least $15n/16$ rooks on one long diagonal for $n\ge32$. Full searches agree through 29. Starting at $n=3$, the proposed sequence is

   2, 2, 2, 3, 3, 3, 3, 4, 4, 5, 5, 6, 6, 7, 7, 8, 8, 9, 9, 10, 10, 10, 10, 11, 11, 12, 12.

2. **More room for kings.** Let $T(n,k)$ count [balanced boards](#balanced-kings). Does $(k!)^{2n}T(n,k)/(nk)!$ increase strictly at every step from $n=4k$? [Page 5](BalancedKings/BalancedKings.pdf#page=5) proves this for $k=1$ and eventually for each fixed $k\ge2$. The $k=1$ case has an [earlier proof](https://theoremdb.org/records/R1696/). The question is where strict increase starts for $k\ge2$.

3. **Sixfold symmetry.** Let $S(n)$ count full [hexagonal queen placements](https://oeis.org/A309746) fixed by a 60° turn. Is $S(3t+1)>0$ for every $t\ge8$ with $t\equiv0,1\pmod4$? [Certificates](HexQueens/certificates.txt) cover the permitted cases through $t=43$. The [paper](HexQueens/HexQueens.pdf) proves the congruence restriction and gives infinitely many examples.

## Companion counts for rook moves

For [A278211](https://oeis.org/A278211) choose any number of friendly rooks. Chai Wah Wu’s construction gives $4(n-2)^2+8$ moves. [The proof](Moves/RookMoves.pdf) shows this is best for every $n\ge7$.

Count each subset of occupied squares once. At side 1, both the empty board and the lone rook score zero.

| Board size | 1 | 2 | 3 | 4 | 5 | 6 | 7 | Every size from 8 onward |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| Optimal subsets | 2 | 2 | 12 | 2 | 31 | 32 | 19568 | 4096 |
| Up to rotations and reflections | 2 | 1 | 5 | 1 | 11 | 9 | 2771 | 610 |

For $n\ge8$, winners have $4n-12+j$ rooks with $0\le j\le4$. Exactly $\binom4j 2^j 6^{4-j}$ have that many.

[Lean](lean/RookMoves/README.md) proves the maximum at every size and the counts from side eight. Smaller counts come from exhaustive search.

## Balanced kings

Let $T(n,k)$ count boards with $k\ge1$ nonattacking kings per row and column ([A387098](https://oeis.org/A387098)). Such boards exist exactly when $n\ge4k$ or $(n,k)=(1,1)$. At $4k$ there are two. [Earlier work](../literature/kings.md) gives the size bound and equality count. [Lean](BalancedKings/KingsComplete.lean) verifies both. For fixed $k$, a [separate proof](BalancedKings/BalancedKings.pdf) gives

$$
T(n,k)\sim \frac{(nk)!}{(k!)^{2n}}\,e^{-(3k-1)^2/2}.
$$
