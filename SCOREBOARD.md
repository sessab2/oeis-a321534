# Research scoreboard

[Illustrated problems](README.md) · [Literature and sources](literature/README.md) · [Proofs and checks](chess/README.md) · Reviewed 16 December 2026

Start with [fourteen rooks on a 6 × 6 board](problems/A278215.md), [queens on one color](problems/A352241.md) or [rook symmetry](problems/A321534.md). Each has an illustrated example and a Lean proof covering every size in the statement.

**Candidate** means our [search](literature/README.md) found no earlier proof of that claim. Priority remains uncertain. **Known** includes direct consequences of earlier results. **Open** marks what remains unresolved.

## Rooks and directions

[Sources and earlier counts](literature/directions.md) · [How the sequences fit together](RookDirections.md)

| Question | Result and prior work | Verification |
| --- | --- | --- |
| [A321534 · Eight views](problems/A321534.md) | **Candidate.** Every winner has eight distinct images for $n\ge4$, as Kagey conjectured. A proposed counterexample counted ordinary slopes. | [Lean](VERIFICATION.md) · [Short proof](docs/EightImages.pdf) |
| [A321531 · Maximum](problems/A321531.md) and [A321532 · Winners](problems/A321532.md) | One recurrence computes both for any positive side. It can be expensive. We claim no priority for the method. | [Lean and algorithms](any-order/README.md) |
| [Exact values through 19](order19/counts4-19.csv) | **Candidate.** Maxima for sides 14–19 and both winner counts for 13–19. At 14 the new step is ruling out scores above 43. | [Exhaustive searches](order19/README.md) · [Lean checks examples](order19/Witnesses19.lean) |
| [Minimum directions](problems/MinimumDirections.md) | **Open.** One swap suffices in restricted families. Searches confirm it through side 29. | [Lean, written proofs and search](chess/Diagonals/README.md) |
| [Growth and rarity](research/README.md) | **Candidate.** Bounds on the fraction of winners and the maximum divided by $n^2$. Whether the ratio converges is **open**. | [Written drafts with numerical checks](research/README.md) |

## How many moves?

[Sources for all three pieces](literature/moves.md)

| Question | Result and prior work | Verification |
| --- | --- | --- |
| [A278215 · Fixed rook count](problems/A278215.md) | **Candidate.** A formula and matching placement for every $n$ and $0\le k\le n^2$. All 1,512 values in Sievers’s table agree. | [Lean](chess/lean/RookMoves/Fixed.lean) · [Proof](chess/Moves/FixedRooks.pdf) · [Compute](chess/Moves/fixed_rooks.py) |
| [A278211 · Rooks](problems/A278211.md) | **Candidate.** Wu’s $4(n-2)^2+8$ moves are optimal for $n\ge7$. For $n\ge8$ there are 4,096 winners in 610 classes. | [Lean](chess/lean/RookMoves/README.md) · [Classification](chess/lean/RookMoves/Orbits.md) |
| [A275815 · Queens](problems/A275815.md) and [A278212 · Bishops](problems/A278212.md) | **Known.** math0 proved both maxima and the halving rule. **Candidate.** Only the filled border wins for $n\ge6$. | [Lean](chess/lean/Border/README.md) |
| [Second place for queens](problems/QueenRunnerUp.md) | **Candidate.** The gap is $\min(n-5,5)$ for $n\ge6$. Four boards tie for second except at side 10, where eight tie. | [Lean for the score](chess/lean/Border/RunnerUp.md) · [Proof](chess/Moves/RunnerUp.pdf) and [C++ for the count](chess/Moves/runner_count.cpp) |

## Queens on one square color

| Question | Result and prior work | Verification |
| --- | --- | --- |
| [A352241 · Black](problems/A352241.md) | **Known.** The old prediction fails at 52, 57 and all sides from 159. **Candidate.** It fails for every $n\ge129$. At most $\lfloor15n/19\rfloor$ queens fit for $n\ge2$. | [Lean](chess/lean/MonoQueens/Sharp.lean) · [Earlier bounds](literature/moves.md) |
| [A352426 · White](problems/A352426.md) | **Candidate.** The same bound holds except at side five, where four fit. Both general maxima remain **open**. | [Proof](chess/Moves/MonoQueens.pdf) · [Lean guide](chess/lean/MonoQueens/README.md) |

We also have [eleven exact maxima beyond the OEIS tables](chess/lean/MonoQueens/README.md#exact-values). For example, [57 queens fit on black squares at side 73](problems/A352241.md) and [128 fit on white at side 163](problems/A352426.md). In each case Lean checks the placement and rules out even one more queen.

## Knights

[Sources for uncrossed paths](literature/knight.md) · [Nine earlier Lean proofs](literature/tours.md)

| Question | Result and prior work | Verification |
| --- | --- | --- |
| [A003192 · Uncrossed paths](problems/A003192.md) | **Known.** Sponaugle proved the 10 × 10 maximum of 61 jumps. **Candidate.** One shape accounts for all eight paths, or 16 with direction. | [Lean checks one route](chess/lean/Uncrossed/Ten.lean) · [C++ proves the maximum and counts ties](chess/Uncrossed/README.md) |
| [Unvisited squares](chess/lean/Uncrossed/Dense.md) | **Known.** Coverage tends to 100%. **Candidate.** Every uncrossed path misses at least $2n-4$ squares for $n\ge7$. The general maximum is **open**. | [Lean](chess/lean/Uncrossed/README.md) |
| [Short tours](chess/Tours/README.md) | **Known.** Generating functions for all nine entries. **Candidate.** For either piece and $k\ge2$ jumps, the quadratic fits from $2k$ onward and fails at $2k-1$. | [Lean](chess/lean/Tours/Sharp.lean) · [Last coefficient formulas by hand](chess/Tours/Tours.pdf) |

| Piece | 2 jumps | 3 jumps | 4 jumps | 5 jumps | 6 jumps |
| --- | --- | --- | --- | --- | --- |
| Left-handed knight | [A187173](problems/A187173.md) | [A187174](problems/A187174.md) | [A187175](problems/A187175.md) | [A187176](problems/A187176.md) | [A187177](problems/A187177.md) |
| King-knight | [A187851](problems/A187851.md) | [A187852](problems/A187852.md) | [A187853](problems/A187853.md) | [A187854](problems/A187854.md) | — |

## Kings, semi-bishops and hexagonal queens

Both king problems prescribe $k\ge1$ kings per row. A single king fits on the one-square board.

[Sources for kings and semi-bishops](literature/kings.md) · [Sources for hexagons](literature/hexagons.md)

| Question | Result and prior work | Verification |
| --- | --- | --- |
| [A387098 · Equal row and column counts](problems/A387098.md) | **Known.** For $n>1$ the minimum is $4k$, with two boards at equality. Priority for larger boards is unclear. **Candidate.** First correction and eventual increase of the normalized count for fixed $k\ge2$. | [Lean for existence and equality](chess/BalancedKings/README.md) · [Growth by hand](chess/BalancedKings/BalancedKings.pdf) |
| [A390419 · Equal row counts](problems/A390419.md) | **Known.** Matrix method and spacing argument at $4k-1$. Counts increase strictly from there. **Candidate.** Tree formula and asymptotic at $4k$. | [Exact counts](chess/lean/RowKings/README.md) · [Lean growth proof](chess/lean/RowKings/Support.md) · [Written estimate](chess/RowKings/RowKingsAsymptotic.pdf) |
| [A187235 · Semi-bishops](problems/A187235.md) | **Known.** Two Stirling number formulas imply the identity. Our bijection works for every piece count. | [Lean bijection](chess/lean/SemiBishops/README.md) |
| [A309746 · Fill the hexagon](problems/A309746.md) | **Known.** Full boards for sides 12–20. Our examples cover 12–60 and infinitely many more. **Candidate.** At most six empty rows for every $n\ge12$. Filling every row remains **open**. | [Lean constructions](chess/lean/HexQueens/README.md) · [Six-row proof](chess/lean/HexQueens/NearFull.md) |
| [A309669 · Symmetry](problems/A309669.md) | **Candidate.** A309746 equals twelve times A309669 for sides congruent to 2, 3, 6 or 11 modulo 12. | [Lean](chess/lean/HexQueens/README.md) · [Sixfold cases by hand](chess/HexQueens/HexQueens.pdf) |

[Three conjectures to investigate](chess/ReviewNotes.md) · [Verification and compiler assumptions](VERIFICATION.md)
