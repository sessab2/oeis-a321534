# Nonattacking kings with equal row counts

[RowKings.lean](RowKings.lean) formalizes the two exact formulas for [OEIS A390419](https://oeis.org/A390419), introduced by Hamidreza Maleki Tirabadi. For $k>0$, $U(n,k)$ counts $n\times n$ boards with $k$ kings in each row and no column quota.

| Lean theorem in RowKings | Statement |
|---|---|
| `below_minimum` | $U(n,k)=0$ if $2\le n<4k-1$. |
| `narrow_formula` | $U(4k-1,k)=\binom{2k}{k}$, where `binom` uses Pascal's recurrence. |
| `wide_formula` | $U(4k,k)=\sum_w \mathbf{1}^{T}(P_wP_w^{T})^{2k-1}P_w\mathbf{1}$. |
| `fast_formula` | The same count is given by the tabulated vector algorithm `fast k`. |

The [support proof](Support.md) also establishes the exact existence threshold and strict growth at every subsequent order.

## How to review the model

**Boards.** `U n k` counts boards with $k$ kings per row and at most one king in each $2\times2$ block. Zero padding covers the edges. `boards_mem` identifies these boards with `Legal`, and `U_count` shows that each counts once.

**Encoding.** Number rows and columns from zero. Pair the columns from the left. At either width, two adjacent rows contain $2k$ kings. Each of the $2k$ pairs can hold at most one, so each holds one. If a pair uses its right square and the next pair its left, the kings touch. Thus the left choices form a prefix. At width $4k-1$, the last pair has only a left square, forcing all kings into even columns.

At width $4k$, a pair used in one row must be empty in the next and used again in the third. Label pairs used by even rows with 1 and the rest with 0. This gives a word $w$ with $k$ of each bit. The cut between left and right choices gives a prefix. `forward` and `backward` prove that the encoding and decoding are inverses.

**Counting walks.** If a prefix has $i$ ones and $j$ zeros, then $i$ kings in the even row and $j$ in the odd row use the left square of their pair. Draw an edge from $i$ on the even side to $j$ on the odd side. Consecutive edges agree at the shared row, forming a walk. Set $P_w(i,j)=1$ for an edge and 0 otherwise.

Starting with an all-ones row vector, `paired k w m` applies `mul` with $P_w$ and then $P_w^T$ for $m$ rounds. `weight` multiplies once more by $P_w$ and sums the entries. `walk_weight` proves this counts exactly the walks for $w$.

## Reproduction

Run these commands here with Lean 4.24.0 and a POSIX shell.

```sh
build=$(mktemp -d)
lean -DwarningAsError=true -o "$build/RowKings.olean" RowKings.lean > "$build/audit.txt"
diff audit.txt "$build/audit.txt"
LEAN_PATH="$build" lean -DwarningAsError=true Examples.lean > "$build/examples.txt"
diff examples.txt "$build/examples.txt"
```

The first Lean command checks the proof. [audit.txt](audit.txt) reports only `propext`, `Classical.choice` and `Quot.sound` for the main formulas. At $k=2$, [Examples.lean](Examples.lean) gives $341+169+265+265+169+341=1550$ boards across six words.

The asymptotic arguments and C++ and Python programs fall outside this AI-assisted formalization.
