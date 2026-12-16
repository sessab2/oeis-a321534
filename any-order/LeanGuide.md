# A verified recurrence for both rook sequences

[The Lean proof](AnyOrder.lean) works at every natural number $n$. The OEIS sequences start at 1. The empty board at order 0 has score 0 and is counted once.

Page 1 of [AnyOrder.pdf](AnyOrder.pdf) allows at most $r$ repeats. Lean calls the resulting count from the empty board `countRepeats n r`. This is equivalent to requiring at least $\binom{n}{2}-r$ directions. The Lean file proves both versions and their equivalence.

A prefix $p$ fixes one row in each of the first $k$ columns. Write $s(p)$ for the number of direction classes already present. At threshold $t$, discard the prefix only if

$$
s(p)+\binom{n}{2}-\binom{k}{2}<t.
$$

This leaves ties in the search. Every pair of rooks inside the prefix has already been counted. Each other pair can supply at most one new direction. At a surviving internal node, try each unused row in the next column and add the child counts. At a leaf, count one if the score reaches the threshold and zero otherwise.

Let $C_n(t)$ denote the count from the empty prefix. Start at $t=\binom{n}{2}$ and decrease $t$ until $C_n(t)>0$. Then $(t,C_n(t))$ gives [A321531](https://oeis.org/A321531) and [A321532](https://oeis.org/A321532). The proof establishes correctness for all $n$ while the search can still take substantial time.

## Check the proof

Use Lean 4.24.0. Only the standard library is required.

```sh
lean -DwarningAsError=true AnyOrder.lean
```

The proof depends on the standard principles `propext`, `Classical.choice` and `Quot.sound`. The axiom listings are recorded in [build.txt](build.txt). The theorem uses neither admitted steps nor native evaluation.

| Theorem in RookRecurrence | Conclusion |
| --- | --- |
| `pairs_formula` | The recursive pair count satisfies $2P(n)=n(n-1)$. |
| `prefix_bound` | Every suffix respects the inequality used for pruning. |
| `tally_eq` | The recursion counts exactly the qualifying completions. |
| `arrange_nodup` | Each permutation occurs once. |
| `atLeast_pos` | The threshold count is positive exactly up to the maximum. |
| `count_ties` | The count at the maximum is the number of optimal boards. |
| `solve_correct` | The algorithm gives both values for every board size. |
| `repeats_append` | Extending a prefix cannot remove repeats. |
| `countRepeats_spec` | The recurrence counts every board within the repeat allowance. |
| `exists_first`, `first_success` | A first successful allowance exists and is the minimum repeat count. |
| `repeat_solution` | This first allowance gives both entries. |
| `repeat_bin` | Successive differences recover every exact score count. |

The reference definitions at the start of the file come from the symmetry project's `RookSmall.lean` and `RookWinners.lean`. The reference maximum and count use the full list of boards. The verified algorithm at the end uses the threshold recurrence above. The Lean theorem covers this algorithm alone. Additional optimizations in other implementations require separate justification.

## Optional evaluation

For a numerical example, append the following lines to a copy of the proof.

```lean
#eval (List.range 9).map RookRecurrence.solve
#eval (List.range 16).map (RookRecurrence.atLeast 6)
```

The first line evaluates the recurrence at orders 0 through 8. The second gives all threshold counts for order 6.

```text
[(0, 1), (0, 1), (1, 2), (2, 4), (4, 8), (6, 16), (8, 168), (11, 88), (14, 592)]
[720, 720, 718, 718, 686, 640, 532, 440, 168, 0, 0, 0, 0, 0, 0, 0]
```
