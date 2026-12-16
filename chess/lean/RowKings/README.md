# Nonattacking kings with equal row counts

[RowKings.lean](RowKings.lean) formalizes the two exact formulas for [OEIS A390419](https://oeis.org/A390419), introduced by Hamidreza Maleki Tirabadi. There is no prescribed column count. The formula proofs work for every positive integer $k$.

| Lean theorem in RowKings | Statement |
|---|---|
| `below_minimum` | $U(n,k)=0$ if $2\le n<4k-1$. |
| `narrow_formula` | $U(4k-1,k)=\binom{2k}{k}$, where `binom` uses Pascal's recurrence. |
| `wide_formula` | $U(4k,k)=\sum_w \mathbf{1}^{T}(P_wP_w^{T})^{2k-1}P_w\mathbf{1}$. |
| `fast_formula` | The same count is given by the tabulated vector algorithm `fast k`. |

The [support proof](Support.md) also establishes the exact existence threshold and strict growth at every subsequent order.

## How to review the model

The reference count `U n k` enumerates all arrays with $k$ kings in every row and keeps those with at most one occupied square in every block of two adjacent rows and two adjacent columns. This includes the boundary blocks by padding the board with zeros. Coordinates begin at zero. Theorem `boards_mem` proves agreement with the predicate `Legal`. Theorem `U_count` also proves that each board occurs just once.

Two consecutive rows fill the available column pairs exactly at either width. At width $4k-1$ this forces all kings to occupy even-numbered columns in zero-based coordinates. At width $4k$ the choices of left and right squares in consecutive rows must share one cut. The code of a board then consists of a balanced binary word $w$ and a walk. Theorems `forward` and `backward` prove legality and both round trips.

The word $w$ labels column pairs occupied in even rows by 1 and those in odd rows by 0. An entry $P_w(i,j)$ is 1 when some prefix has $i$ ones and $j$ zeros, and 0 otherwise. The function `mul` multiplies a row vector by a matrix with indices $0,\dots,k$. The vector `paired k w m` multiplies the all-ones row by $P_w$ and then by its transpose, repeated $m$ times. The function `weight` performs the last multiplication and sums the coordinates. Theorem `walk_weight` identifies that scalar with the exact number of walks for the given word.

## Reproduction

Use Lean 4.24.0 with the bundled standard library. From this directory run the following in a POSIX shell.

```sh
build=$(mktemp -d)
lean -DwarningAsError=true -o "$build/RowKings.olean" RowKings.lean > "$build/audit.txt"
diff audit.txt "$build/audit.txt"
LEAN_PATH="$build" lean -DwarningAsError=true Examples.lean > "$build/examples.txt"
diff examples.txt "$build/examples.txt"
```

The proof alone requires only the first Lean invocation. [audit.txt](audit.txt) lists the declarations and their axiom dependencies. The principal formulas use only `propext`, `Classical.choice` and `Quot.sound`. The numerical evaluations in [Examples.lean](Examples.lean) illustrate the proven formulas. For example, at $k=2$ the six words give 341, 169, 265, 265, 169 and 341 boards, for a total of 1550.

The asymptotic arguments and the separate C++ and Python implementations have no Lean certificate in this file. This AI-assisted formalization is offered for independent review.
