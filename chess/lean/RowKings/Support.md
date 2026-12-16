# Existence and growth for all row-restricted boards

The optional module [Support.lean](Support.lean) adds two theorems for A390419. Here $U(n,k)$ counts placements with exactly $k$ kings per row and no prescribed column counts.

* `RowKings.exists_iff` proves that for positive $n,k$, the count is positive precisely when $n\ge 4k-1$ or $(n,k)=(1,1)$.
* `RowKings.strict_increase` proves $U(n+1,k)>U(n,k)$ for all $k\ge1$ and $n\ge4k-1$.

**Existence.** [RowKings.lean](RowKings.lean) gives the lower bound from two adjacent rows. For $n\ge4k-1$, use the rightmost $4k-1$ columns, numbered from zero within the strip. Alternate these rows down the board.

| Row | Occupied columns | Example for $k=2$ |
|---|---|---|
| First | $2,6,\dots,4k-2$ | 2 and 6 |
| Second | $0,4,\dots,4k-4$ | 0 and 4 |

**Strict growth.** Add an empty column on the right and copy the penultimate row to the bottom. The last two rows still fit together because they simply switch order. Deleting the added row and column recovers the original board, so distinct boards stay distinct. The construction above uses the last column, giving at least one more board.

## Reproduction

Use Lean 4.24.0 in this directory. The first Lean command builds the [main proof](README.md).

```sh
build=$(mktemp -d)
lean -DwarningAsError=true -o "$build/RowKings.olean" RowKings.lean
LEAN_PATH="$build" lean -DwarningAsError=true Support.lean > "$build/support-audit.txt"
diff support-audit.txt "$build/support-audit.txt"
```

The only reported dependencies are the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
