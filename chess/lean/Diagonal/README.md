# How few directions can a board on the two diagonals determine?

[Diagonals.lean](Diagonals.lean) proves the restricted minimum and characterizes every board attaining it. The mathematical input for unbounded orders is [Ramanujan’s two-prime theorem](https://arxiv.org/abs/0907.5232), stated explicitly as a Lean hypothesis. This proposed minimum problem uses the same notion of direction as Peter Kagey’s [A321531](https://oeis.org/A321531). That OEIS entry asks for a maximum.

See also [the theorem for at most three moved rooks](Swaps.md). Its minimum holds unconditionally for every order of at least 4, including swaps that leave the long diagonals.

## Statement and scope

At order $n\ge4$ consider nonattacking placements with a rook in each column, all on the two long diagonals. Exclude the two straight placements. Let $m=\lfloor n/2\rfloor$. For an odd board put $R=\{1,\ldots,m\}$, and for an even board put $R=\{1,3,\ldots,2m-1\}$. The exact least score in this family is

$$
m-\max_{r\in R}\#\{a\in R:a<r,\ a\mid r^2,\ r^2/a\in R\}.
$$

Every board attaining the minimum switches one pair of opposite columns from one diagonal to the other. At order 9 a minimizing permutation is $(0,1,6,3,4,5,2,7,8)$, whose directions reduce to $(1,1),(1,3),(1,5)$.

The proposed formula for boards without the diagonal restriction remains a conjecture. The Lean proof here covers only the restricted problem.

| Declaration in namespace Diagonal | Scope and dependencies |
|---|---|
| physical_minimum | The full geometric theorem for every order $n\ge4$, assuming Ramanujan’s bound. The hypothesis says that for every integer $N\ge11$ there are two distinct primes in $(N/2,N]$. We have not formalized this classical theorem itself. |
| physical_from_primes | For $N=\max R\ge11$, the same result follows from just two prime witnesses at that particular $N$. This theorem uses only the standard principles propext, Classical.choice and Quot.sound. |
| physical_certified | Without any number-theory hypothesis, the full result for $4\le n$ and $N\le1243881$. This covers every order through 1,243,882 and every odd order through 2,487,763. |
| small | A direct proof by enumeration of all colorings for each order below 22. |
| certified_interval | Nineteen explicitly checked prime pairs cover every integer $11\le N\le1243881$. A pair $p<q$ covers the entire interval $q\le N<2p$. The certificate avoids exhaustive searches over large boards. |

The last two finite checks use native_decide and consequently trust the Lean compiler. The first and third geometric theorems use these checks as needed. [build.txt](build.txt) records the audit. No project-specific axioms or admitted proofs are used.

## Proof outline

1. A board is a function on natural numbers restricted to the first $n$ columns. DiagonalBoard requires every rook to be on a long diagonal and the rows to be distinct. The two columns at a common positive radius have to choose the same diagonal. Theorems board_valid and board_complete give the two directions of the encoding.
2. Color each radius by its diagonal. A pair of distinct colors contributes a reduced fraction of radii, and two fractions coincide exactly when their geometric directions coincide. Theorem geometric_score proves that counting distinct crossing labels and adding one for the diagonal gives the board’s actual direction count.
3. Each large prime supplies a vertex whose incident labels occur nowhere else. To compare a cut with the star at $x$, pick such a prime $p$ opposite $x$. Keep crossing edges from $x$. For each other vertex $y$ of the same color as $x$, replace the edge $xy$ by $py$. Distinct labels remain distinct, since every replacement is globally unique. A second prime $q$ gives a spare label if both colors appear at least twice. When $p,q$ have the same color, use $qy$ with $y$ of the color of $x$ and $y\ne x$. When they differ, take $x=q$ and use a crossing edge avoiding both primes. This is strict_star.
4. Isolating one radius therefore minimizes the score. Its only collisions occur at pairs $a<r<b$ with $ab=r^2$. Theorems collision, divisor_test and star_formula prove the displayed formula.

## Reproduce

Use Lean 4.24.0 with its standard library in this directory. The first command suffices for the proof. The second executes the separate examples.

```sh
lean -DwarningAsError=true -o Diagonals.olean Diagonals.lean
LEAN_PATH=. lean -DwarningAsError=true Examples.lean
```

[examples.txt](examples.txt) records the predicted minima and the check of each single-radius board through order 29. Those computations provide a separate consistency test.

AI-assisted formalization for independent review. No priority or OEIS submission is claimed.
