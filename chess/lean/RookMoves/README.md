# Rook moves in Lean

For a prescribed number of rooks, see [A278215 and its all-size proof](Fixed.md). The results below let the number of rooks vary.

For $n\ge7$, rooks of one color can make at most **$4(n-2)^2+8$ moves** ([A278211](https://oeis.org/A278211)). Fill the border except the corners to attain the bound. For $n\ge8$, each corner allows eight independent choices. [RooksComplete.lean](RooksComplete.lean) proves that these give all $4096$ optimal placements.

## Check the proof

Run here with Lean 4.24.0 and its bundled standard library.

```sh
lean -DwarningAsError=true RooksComplete.lean
python3 -B verify.py
```

The first command checks the maximum and classification. The second checks all modules. It needs Python 3.9+ and Lean on `PATH` or specified by `LEAN`. The [main audit](complete-check.txt) lists only `propext`, `Classical.choice` and `Quot.sound`.

## From moves to corner patterns

1. **Count by destination.** A board is any Boolean function on two `Fin n` coordinates. Only the nearest rook along a ray can reach an empty square (`reach_iff`, `source_unique`). Reversing a line and transposing the board cover all four directions.
2. **Bound the score.** Write $N=n-2$. The sum `mid` runs from $1$ to $N$. The function `potential` tracks the cost of a vacant endpoint up to the first rook. The line bounds `internal` and `side` charge interior rooks. The lemma `cost_le` bounds the four charges per rook, and `grid_bound` cancels the weights. The construction `border_score` attains the bound (`oeis_A278211`).
3. **Find all ties.** The row and column tests in `grid_exact` force the middle strips and leave four independent corners (`corners_exact`). Lean checks all $2^9$ possible $3\times3$ patches in `eight`. Exactly eight pass.
4. **Count once.** The lemmas `build_optimal`, `build_complete` and `build_unique` prove that each choice wins, every winner arises and each winner recovers its choices. Thus `exactly_4096` gives a bijection with four octal digits.

## Other Lean results

* [RookSmall.lean](RookSmall.lean) proves `RookMoves.Small.all_orders`. For $2\le n\le6$, add $v(j)-v(i)$ to twice the row score for each rook at $(i,j)$ and subtract it from twice the column score. The corrections cancel. Lean checks at most 64 patterns per line and a matching board for each size. Use `Small.legalMoves` for $n=0,1$, where the score is zero. The base `score` assumes $n\ge2$.
* [RookCounts.lean](RookCounts.lean) proves that for $n\ge8$, each winner uses $4n-12$ rooks plus one for each corner of type 0 or 2.
* [RookOrbits.lean](RookOrbits.lean) verifies the counts by number of rooks and the classification up to symmetry. See [Orbits.md](Orbits.md) for the exact statements.

The small-order theorem certifies the **maximum**. Counts of tied placements and classes below order 8 use the separate exhaustive searches. AI-assisted formalization for independent review.
