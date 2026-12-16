# Seven queens at a time

![A hexagon with four cells along an edge holds seven queens. A second hexagon with twelve along an edge holds twenty-three. Each dot marks one queen.](../../problems/figures/A309746.svg)

[Seven queens at a time](../../problems/A309746.md) · [Twelve views of one solution](../../problems/A309669.md) · [Earlier work](../../literature/hexagons.md) · [All problems](../../README.md)

The two-page [paper](HexQueens.pdf) treats [A309746](https://oeis.org/A309746) and [A309669](https://oeis.org/A309669). It proves a construction on infinitely many boards and an exact symmetry formula in four residue classes. These arguments leave the original conjecture for arbitrary side lengths unresolved.

## Within six queens for every side from 12

![At side 61 the construction puts 117 queens on 121 rows. At side 121 it puts 237 queens on 241 rows.](../../problems/figures/NearFull.svg)

The [one-page proof](NearFull.pdf) builds twelve strings of queens. Every time the side grows by 60, each string gains ten queens. The number of empty rows stays fixed. The [Lean proof and checker](../lean/HexQueens/NearFull.md) verify the argument for all sizes. [REVTeX source](NearFull.tex).

For completely filled boards the [growth rules](Growth.md) give two choices at every step and an optional last expansion. The large patterns have a written proof and a [Python check](check_growth.py). A separate [Lean proof](../lean/HexQueens/Independent.lean) lets us flip each seven-queen pattern independently.

## Every side from 12 through 60

[The data](witnesses.txt) give one placement at each side. A line starts with $n$ and lists the $2n-1$ values of $y$ in increasing order of $x=1-n,\ldots,n-1$. Set $z=-x-y$. The search used the six line labels as constraints. Some solutions pair opposite cells outside a small central set, and others use rotational symmetry. Search completeness is immaterial to an existence certificate.

Run `python3 -B check_witnesses.py` to test all six axes using explicit moves and check that the coordinates match the [Lean statements](../lean/HexQueens/Placements.lean). The [formal checker](../lean/HexQueens/HexWitness.lean) turns a successful computation into a positive count in the full board model. Run `python3 -B chess/verify.py HexQueens` from the repository root to rebuild these proofs. These witnesses establish existence only.

## Independent checks

Run `python3 -B check_hex.py` from this directory with Python 3.9 or newer. Use the standard library and leave assertions enabled. Compare with [checks.txt](checks.txt).

* A direct search using the twelve axial move directions compares the two OEIS counts through side 8, then applies the seven-cell pattern to every resulting placement.
* The code constructs 512 different safe placements at side 25 in 256 symmetry classes. It also checks one explicit placement at each of the first six positive powers of seven.
* An exhaustive search enumerates the partitions described on page 2 for t = 0, 1, 4, 5, 8 and 9. Each branch chooses the smallest unused number a. This must be the least entry in the triple containing it. Choosing the second entry b then forces the largest entry a+b. This counts each partition exactly once.
* For every admissible t from 8 through 43, [certificates.txt](certificates.txt) supplies a partition. Each row starts with t. Each pair a,b encodes the triple a,b,a+b. The verifier checks the partition, distinctness of the differences and legality of the constructed board. The remaining t in this range fail the proven parity condition.

Here S(n) counts **only** placements fixed by rotation through 60 degrees. For example S(25) = 1280 is a lower bound on the full entry A309746(25). Each such placement has two reflected images including itself, giving at least 640 classes at side 25.

## The proposed conjecture

For nonnegative t, there is a placement of 6t+1 queens fixed by rotation through 60 degrees on a hexagon of side 3t+1 exactly when t is 0 or 1, or t is at least 8 and congruent to 0 or 1 modulo 4. Necessity is proved. Sufficiency beyond the examples and infinite families requires further work.

## Sources and scope

Václav Kotešovec introduced both sequences in 2019. See the entries above and the [direction table](https://k15z.github.io/hexchess-zero/docs/engine/move-generation). A related classical partition problem is Th. Skolem, “On certain distributions of the integers in pairs with given differences,” Math. Scand. 5 (1957), 57–68. Skolem pairs of difference i yield triples i, t+a, t+b when b−a=i. Our additional constraints on the three differences impose the bishop moves.

These are AI-assisted written proofs for independent review. The finite checks are separate. No claim is made about priority or external acceptance. Rebuild the paper with two passes of pdfLaTeX on [HexQueens.tex](HexQueens.tex) with REVTeX 4.2 and TikZ installed.
