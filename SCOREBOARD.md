# Research scoreboard

[Illustrated problems](README.md) · [Literature and sources](literature/README.md) · [Proofs and checks](chess/README.md) · Reviewed 16 December 2026

**Start with the two rook problems.** When rooks maximize directions, every winner has eight distinct views from side four onward. When rooks maximize moves, there are exactly 4,096 winners from side eight onward. These are our strongest candidates for new theorems, alongside the gap to second place for queens. Lean checks all three.

We track individual claims across 21 OEIS entries and two companion puzzles. **Candidate** means we found no earlier proof of that precise statement in the sources searched. It does not establish priority. **Known** includes results that follow directly from earlier work. See [how we assessed novelty](literature/README.md).

## Rooks and directions

[Sources and earlier counts](literature/directions.md) · [How the sequences fit together](RookDirections.md)

| Question | What was known and what this project adds | Evidence here |
| --- | --- | --- |
| [A321534 · Eight views](problems/A321534.md) | **Candidate proof** of Kagey’s 2018 conjecture. Every winner has eight distinct images for $n\ge4$. An earlier counterexample used a different definition of direction. | [Lean](VERIFICATION.md) · [Short proof](docs/EightImages.pdf) |
| [A321531 · Maximum](problems/A321531.md) and [A321532 · Winners](problems/A321532.md) | **General method.** An exact recurrence computes both for any positive side. Running it can be expensive. We assign no priority to the method. | [Lean and algorithms](any-order/README.md) |
| [Exact values through 19](order19/counts4-19.csv) | **Candidate extensions.** Maxima at 14–19, winner and symmetry counts at 13–19. At side 14 an example scoring 43 was known. The extra step rules out 44 or more. | [Exhaustive searches](order19/README.md) · Lean checks the examples at 19 |
| [Minimum directions](problems/MinimumDirections.md) | **Partial.** A single swap suffices in several restricted families. Exhaustive searches confirm the minimum through side 29. The general claim is open. | [Lean, written proofs and search](chess/Diagonals/README.md) |
| [Growth and rarity](research/README.md) | **Candidate estimates.** Bounds on the maximum divided by $n^2$ and the fraction of boards that win. Convergence of the first ratio is open here. | [Written drafts with numerical checks](research/README.md) |

## How many moves?

[Sources for all three pieces](literature/moves.md)

| Question | What was known and what this project adds | Evidence here |
| --- | --- | --- |
| [A278211 · Rooks](problems/A278211.md) | **Candidate proof.** Chai Wah Wu’s construction reaches $4(n-2)^2+8$. We prove it is best for every $n\ge7$. From side eight there are **4,096 winners in 610 symmetry classes**. | [Lean](chess/lean/RookMoves/README.md) · [Classification](chess/lean/RookMoves/Orbits.md) |
| [A275815 · Queens](problems/A275815.md) and [A278212 · Bishops](problems/A278212.md) | **Known** maxima and halving rule, with prior Lean proofs from math0. **Candidate extension.** For either piece, only the filled border wins at every $n\ge6$. | [Lean](chess/lean/Border/README.md) |
| [Second place for queens](problems/QueenRunnerUp.md) | **Candidate theorem.** The next score is exactly $\min(n-5,5)$ moves below the best for $n\ge6$. On an ordinary board the two scores are 288 and 285. | [Lean](chess/lean/Border/RunnerUp.md) |

## Knights

[Sources for uncrossed paths](literature/knight.md) · [Nine earlier Lean proofs](literature/tours.md)

| Question | What was known and what this project adds | Evidence here |
| --- | --- | --- |
| [A003192 · Uncrossed paths](problems/A003192.md) | **Known.** Jeff Sponaugle established the 10 × 10 maximum of 61 jumps. **Candidate count.** All winners have one shape, giving eight undirected or 16 directed paths. | [Lean checks one route](chess/lean/Uncrossed/Ten.lean) · [C++ proves the maximum and counts ties](chess/Uncrossed/README.md) |
| [Unvisited squares](chess/lean/Uncrossed/Dense.md) | **Known** limiting coverage of 100%. **Candidate bound.** Every uncrossed knight path misses at least $2n-4$ squares for $n\ge7$. The exact maximum in general remains open here. | [Lean](chess/lean/Uncrossed/README.md) |
| [Short tours](chess/Tours/README.md) | **Known** generating functions for the nine sequences below. **Candidate extension.** For either piece and $k\ge2$ jumps, the count follows a quadratic from side $2k$ onward and misses it at $2k-1$. | [Lean](chess/lean/Tours/Sharp.lean) · [Last coefficient formulas by hand](chess/Tours/Tours.pdf) |

| Piece | 2 jumps | 3 jumps | 4 jumps | 5 jumps | 6 jumps |
| --- | --- | --- | --- | --- | --- |
| Left-handed knight | [A187173](problems/A187173.md) | [A187174](problems/A187174.md) | [A187175](problems/A187175.md) | [A187176](problems/A187176.md) | [A187177](problems/A187177.md) |
| King-knight | [A187851](problems/A187851.md) | [A187852](problems/A187852.md) | [A187853](problems/A187853.md) | [A187854](problems/A187854.md) | — |

## Kings, semi-bishops and hexagonal queens

For both king problems, $k$ is the number of kings per row and $k\ge1$.

[Sources for kings and semi-bishops](literature/kings.md) · [Sources for hexagons](literature/hexagons.md)

| Question | What was known and what this project adds | Evidence here |
| --- | --- | --- |
| [A387098 · Equal row and column counts](problems/A387098.md) | **Known** minimum of $4k$ for boards with at least two rows, with two solutions at equality. **Uncertain** priority for constructions at every larger size. The first correction to the growth estimate and eventual increase of the normalized count for fixed $k\ge2$ are candidates. | [Lean for existence and equality](chess/BalancedKings/README.md) · [Growth by hand](chess/BalancedKings/BalancedKings.pdf) |
| [A390419 · Equal row counts](problems/A390419.md) | **Known** matrix method. The count at $4k-1$ follows from an earlier spacing argument. The count increases strictly from that side onward. **Candidate extensions** at $4k$ include a tree formula and a growth estimate. | [Exact counts](chess/lean/RowKings/README.md) · [Lean growth proof](chess/lean/RowKings/Support.md) · [Written estimate](chess/RowKings/RowKingsAsymptotic.pdf) |
| [A187235 · Semi-bishops](problems/A187235.md) | **Known consequence** of two Stirling number formulas. A reversible construction here works for every piece count. | [Lean bijection](chess/lean/SemiBishops/README.md) |
| [A309746 · Fill the hexagon](problems/A309746.md) | **Partial.** Full placements were reported for sides 12–20. We extend the examples through 60 and give infinite families. **Candidate bound.** At most six rows need stay empty for every $n\ge12$. Whether every such board can be filled remains open. | [Lean constructions](chess/lean/HexQueens/README.md) · [Six-row proof](chess/lean/HexQueens/NearFull.md) |
| [A309669 · Symmetry](problems/A309669.md) | **Candidate theorem.** The count in A309746 is twelve times the count up to symmetry for sides congruent to 2, 3, 6 or 11 modulo 12. | [Lean](chess/lean/HexQueens/README.md) · [Sixfold cases by hand](chess/HexQueens/HexQueens.pdf) |

[Three conjectures to investigate](chess/ReviewNotes.md) · [Verification and compiler assumptions](VERIFICATION.md)
