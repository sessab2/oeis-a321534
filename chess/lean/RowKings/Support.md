# Existence and growth for all row-restricted boards

The optional module [Support.lean](Support.lean) adds two theorems for A390419. Here $U(n,k)$ counts placements with exactly $k$ kings per row and no prescribed column counts.

* `RowKings.exists_iff` proves that for positive $n,k$, the count is positive precisely when $n\ge 4k-1$ or $(n,k)=(1,1)$.
* `RowKings.strict_increase` proves $U(n+1,k)>U(n,k)$ for all $k\ge1$ and $n\ge4k-1$.

The lower bound comes from the two neighboring rows in [RowKings.lean](RowKings.lean). For existence, align a strip of $4k-1$ columns to the right edge. Using coordinates within the strip starting from zero, on the first row choose columns $2,6,10,\dots,4k-2$. On the next row choose $0,4,8,\dots,4k-4$. Repeat the two rows alternately. This works at every larger order and occupies the last column.

For strict increase, extend any smaller solution by adding a blank right column and copying the penultimate row to the new bottom row. The last two rows exchange their order and therefore remain compatible. Deleting the appended row and column recovers the smaller solution. The staggered construction on the larger board has a king in the last column, so this injection misses at least one solution.

Run the following with Lean 4.24.0 in this directory. The second command recompiles the dependency from the [main instructions](README.md).

```sh
build=$(mktemp -d)
lean -DwarningAsError=true -o "$build/RowKings.olean" RowKings.lean
LEAN_PATH="$build" lean -DwarningAsError=true Support.lean > "$build/support-audit.txt"
diff support-audit.txt "$build/support-audit.txt"
```

The only reported dependencies are the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
