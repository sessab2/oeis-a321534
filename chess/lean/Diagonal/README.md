# How few directions can a board on the two diagonals determine?

[Diagonals.lean](Diagonals.lean) finds the minimum score on the two diagonals and every board attaining it. We count directions as in [A321531](https://oeis.org/A321531). For unbounded orders the proof assumes [Ramanujan’s two-prime theorem](https://arxiv.org/abs/0907.5232). The [three-rook theorem](Swaps.md) needs no prime hypothesis. The [unrestricted minimum](../../Diagonals/README.md) remains open.

## Statement and scope

At order $n\ge4$ consider nonattacking placements with a rook in each column, all on the two long diagonals. Exclude the two straight placements. Let $m=\lfloor n/2\rfloor$. For an odd board put $R=\{1,\ldots,m\}$, and for an even board put $R=\{1,3,\ldots,2m-1\}$. The exact least score in this family is

$$
m-\max_{r\in R}\#\{a\in R:a<r,\ a\mid r^2,\ r^2/a\in R\}.
$$

Every board attaining the minimum switches one pair of opposite columns from one diagonal to the other. At order 9 a minimizing permutation is $(0,1,6,3,4,5,2,7,8)$, whose directions reduce to $(1,1),(1,3),(1,5)$.

`Diagonal.PhysicalMinimum n` packages the score formula and classification. The prime hypothesis asks for two distinct primes in $(N/2,N]$ for every integer $N\ge11$. Here $N=\max R$.

| Declaration in `Diagonal` | Scope |
|---|---|
| `physical_minimum` | Every $n\ge4$ assuming Ramanujan’s theorem |
| `physical_from_primes` | A single $N\ge11$ given two witnesses, using only `propext`, `Classical.choice` and `Quot.sound` |
| `physical_certified` | Unconditional for $n\ge4$ with $N\le1{,}243{,}881$, covering all orders through 1,243,882 and odd orders through 2,487,763 |
| `small` | Direct enumeration of colorings below order 22 |
| `certified_interval` | Nineteen prime pairs cover $11\le N\le1{,}243{,}881$. Each pair $p<q$ covers $q\le N<2p$. |

The two finite checks use `native_decide`, so `physical_minimum` and `physical_certified` also trust Lean’s compiler. See the [axiom audit](build.txt).

## Why a single swap wins

1. **Color the radii.** Opposite columns at each radius must choose the same diagonal to avoid sharing a row (`board_valid`, `board_complete`). Join radii of different colors by an edge and label it with their reduced ratio. Count distinct labels and add one for the diagonal (`geometric_score`).
2. **Compare with a star.** Pick a prime $p>N/2$ and a radius $x$ of the other color. Isolating $x$ would give all edges from $x$, a star. To match its labels against the original board, keep edges between different colors and replace every same-color edge $xy$ by $py$. Every edge at $p$ has a globally unique label, so distinct labels stay distinct.
3. **Find a spare label.** Suppose both colors occur at least twice. If the second prime $q$ has the color of $p$, take $qy$ for another $y$ of the color of $x$. Otherwise choose $x=q$ and take an edge between different colors avoiding both primes. Either way the original board has strictly more labels than the star (`strict_star`).
4. **Count the star.** At radius $r$, two other radii give the same direction exactly when $a<r<b$ and $ab=r^2$. Counting these pairs gives the formula (`collision`, `divisor_test`, `star_formula`).

## Reproduce

Use Lean 4.24.0 and its standard library in this directory.

```sh
lean -DwarningAsError=true -o Diagonals.olean Diagonals.lean
LEAN_PATH=. lean -DwarningAsError=true Examples.lean
```

The first command checks the proof. The second tests each single-radius board through order 29 against the predicted minima. See [examples.txt](examples.txt).

AI-assisted formalization for independent review. No priority or OEIS submission is claimed.
