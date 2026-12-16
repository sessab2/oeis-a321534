# Rook moves in Lean

[RooksComplete.lean](RooksComplete.lean) proves the sharp formula for the same-color rook problem in [OEIS A278211](https://oeis.org/A278211). For every board size n ≥ 7, the maximal number of legal moves is 4(n−2)² + 8. The placement with exactly the noncorner border squares occupied realizes this score. The theorem `exactly_4096` gives a bijection between four octal digits and the maximizing placements for every n ≥ 8.

## Check the proof

Run Lean 4.24.0 from this directory. The standard library is sufficient.

```sh
lean -DwarningAsError=true RooksComplete.lean
python3 -B verify.py
```

The first command checks the maximum for n ≥ 7 and the count of placements for n ≥ 8. The second rebuilds every source, including the small orders, symmetry classes and counts by number of pieces. It uses Python 3.9+ and Lean on PATH or the LEAN environment variable. Compare the printed dependencies to [complete-check.txt](complete-check.txt). The theorem depends only on propext, Classical.choice and Quot.sound. The proof uses no compiler-evaluated finite certificates.

## Review guide

* A board is a Boolean function on two coordinates of type `Fin n`, with true denoting a rook. All subsets are allowed.
* A legal move along a line travels from an occupied square to a vacant one without passing through a rook. `reach_iff` and `source_unique` show that the incoming count at each destination in a given direction is exactly zero or one. Reversing a line gives the other direction. Transposing the board accounts for columns.
* `N` denotes the number of interior rows, equal to n − 2. `mid` sums over indices 1 through N. `horizontal_congr` shows that extending the board outside its square does not affect the score.
* `potential` tracks how much a vacant endpoint can cost until the first rook occurs. `internal` and `side` give the weighted line inequalities. `cost_le` bounds the four charges to each interior rook. `grid_bound` adds the lines and cancels the weights.
* `border_score` checks the actual construction. `oeis_A278211` combines its score with the upper bound on every board.
* `grid_exact` characterizes equality in the inequalities by a set of local row and column tests.
* `corners_exact` reorganizes those tests into the forced middle strips and four separate corners. The theorem `eight` checks all possible 3 by 3 binary patches using Lean’s kernel. It proves that exactly the eight depicted patterns pass the test.
* `build_optimal`, `build_complete` and `build_unique` show that each choice of four patterns yields an optimal board, that every optimal board arises, and that the choice can be recovered. `exactly_4096` expresses both injectivity and the unrestricted image characterization on the original `Board n` type.

## Other Lean results

* [RookSmall.lean](RookSmall.lean) proves `RookMoves.Small.all_orders`. For n from 2 through 6, give line i a potential v(i). A rook at (i,j) adds v(j) − v(i) to twice its row score and the opposite correction to twice its column score. These cancel over the board. Checking adjusted line bounds takes at most 64 binary patterns per line. Lean checks a matching witness for every order. Use `Small.legalMoves` to score the empty board or the one-square board, for which the score is zero. The base function `score` assumes at least two squares per line.
* [RookCounts.lean](RookCounts.lean) proves that every optimal placement at order n ≥ 8 uses 4n − 12 rooks plus one for each corner of type 0 or 2.
* [RookOrbits.lean](RookOrbits.lean) verifies the counts by number of rooks and the classification up to symmetry. See [Orbits.md](Orbits.md) for the exact statements.

The small-order theorem certifies the **maximum**. Counts of tied placements and classes below order 8 use the separate exhaustive searches. AI-assisted formalization for independent review.
