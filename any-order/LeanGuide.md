# A verified recurrence for both rook sequences

[AnyOrder.lean](AnyOrder.lean) proves the recurrence for every $n$. The OEIS sequences start at 1. At $n=0$, the empty board scores 0 and counts once.

## When can we stop searching a branch?

Suppose the first $k$ columns already show $s$ directions. The $\binom{k}{2}$ pairs inside that prefix are settled. Each remaining pair can add at most one direction. To count boards scoring at least $t$, discard the prefix only when

$$
s+\binom{n}{2}-\binom{k}{2}<t.
$$

**Keep equality.** A board reaching exactly $t$ counts too. For each surviving prefix, try every unused row in the next column and sum the child counts. At a full board, count one if the score reaches $t$ and zero otherwise.

Starting from an empty board, let $C_n(t)$ be this count. Lower $t$ from $\binom{n}{2}$ until $C_n(t)>0$. Then $t$ is the maximum ([A321531](https://oeis.org/A321531)) and $C_n(t)$ counts the winners ([A321532](https://oeis.org/A321532)).

Equivalently, allow $r$ repeated directions as on page 1 of [AnyOrder.pdf](AnyOrder.pdf). Each repeat costs one distinct direction, so `countRepeats n r` equals $C_n(\binom{n}{2}-r)$ for $0\le r\le\binom{n}{2}$.

## Check the proof

Use Lean 4.24.0. Only the standard library is required.

```sh
lean -DwarningAsError=true AnyOrder.lean
```

The proof depends on the standard principles `propext`, `Classical.choice` and `Quot.sound`. The axiom listings are recorded in [build.txt](build.txt). The theorem uses neither admitted steps nor native evaluation.

| Theorems in `RookRecurrence` | What they establish |
| --- | --- |
| `pairs_formula`, `prefix_bound` | The pair count and the cutoff above |
| `tally_eq`, `arrange_nodup` | Each qualifying completion counts once |
| `atLeast_pos`, `count_ties`, `solve_correct` | The highest successful threshold gives both entries |
| `repeats_append`, `countRepeats_spec` | Repeats never decrease, and the recurrence counts every board within budget |
| `exists_first`, `first_success`, `repeat_solution` | The smallest successful repeat budget exists and gives both entries |
| `repeat_bin` | Successive differences give exact score counts |

Lean compares the recurrence with full enumeration using definitions from `RookSmall.lean` and `RookWinners.lean`. [Search optimizations](AllOrders.md) have a separate written proof.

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
