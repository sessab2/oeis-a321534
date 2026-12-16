# Counting the optimal rook placements up to symmetry

[RookOrbits.lean](RookOrbits.lean) imports [RookCounts.lean](RookCounts.lean), which imports [RooksComplete.lean](RooksComplete.lean). Lean 4.24.0 with its bundled standard library suffices. From the folder containing all three sources, run

```sh
lean -DwarningAsError=true -o RooksComplete.olean RooksComplete.lean
LEAN_PATH=. lean -DwarningAsError=true -o RookCounts.olean RookCounts.lean
LEAN_PATH=. lean -DwarningAsError=true RookOrbits.lean
```

[The audit](orbit-check.txt) lists the dependencies of the final two theorems. All finite enumerations in the orbit proof use kernel reduction.

## What the theorems say

For every board size $n\ge8$, `RookMoves.Orbits.exactly_610` constructs 610 distinct maximizing boards. Every maximizing board is related to one of them by a square symmetry. No two different representatives are related by a square symmetry.

For these same sizes, `RookMoves.Orbits.piece_counts` verifies the five coefficients of the distribution by number of rooks. There are 1,296, 1,728, 864, 192 and 16 maximizing placements with $4n-12$ through $4n-8$ rooks, respectively. The theorem also rules out all other rook counts. Equivalently, the generating polynomial is $z^{4n-12}(6+2z)^4$.

The proof confirms the action of each symmetry on actual board squares. On the four corner codes, exchanging axes swaps patterns 3 and 4 in zero-based numbering. For each orbit the proof keeps its smallest base-eight code. The separate finite checks at small board sizes are outside the range of these two theorems.
