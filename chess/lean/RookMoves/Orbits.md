# Counting the optimal rook placements up to symmetry

[RookOrbits.lean](RookOrbits.lean) imports [RookCounts.lean](RookCounts.lean), which imports [RooksComplete.lean](RooksComplete.lean). Lean 4.24.0 with its bundled standard library suffices. From the folder containing all three sources, run

```sh
lean -DwarningAsError=true -o RooksComplete.olean RooksComplete.lean
LEAN_PATH=. lean -DwarningAsError=true -o RookCounts.olean RookCounts.lean
LEAN_PATH=. lean -DwarningAsError=true RookOrbits.lean
```

[The audit](orbit-check.txt) lists the dependencies of the final two theorems. All finite enumerations in the orbit proof use kernel reduction.

## What the theorems say

For $n\ge8$, `RookMoves.Orbits.exactly_610` proves that the 4,096 winners form **610 symmetry classes**. Lean checks each symmetry on board squares. Exchanging axes swaps corner patterns 3 and 4 (numbered from zero). Each class keeps its smallest base-eight code.

The theorem `RookMoves.Orbits.piece_counts` gives the full distribution $z^{4n-12}(6+2z)^4$. The coefficient of $z^k$ counts winners with $k$ rooks.

| Rooks | $4n-12$ | $4n-11$ | $4n-10$ | $4n-9$ | $4n-8$ |
|---|---:|---:|---:|---:|---:|
| Winners | 1,296 | 1,728 | 864 | 192 | 16 |
