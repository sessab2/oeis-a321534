# How few directions can noncollinear rooks determine?

![A 32 by 32 board with 30 diagonal rooks. The rooks in rows 10 and 22 have exchanged columns. Fourteen reduced directions appear alongside.](../../problems/figures/MinimumDirections.svg)

[Try one swap](../../problems/MinimumDirections.md) · [Earlier work](../../literature/directions.md) · [All problems](../../README.md)

To count directions, sort each pair’s absolute coordinate gaps, reduce the ratio and count distinct results. Peter Kagey’s [A321531](https://oeis.org/A321531) and [A321532](https://oeis.org/A321532) ask about the **most** directions. How **few** can we get if the rooks cannot all lie on one line? Call this minimum $L(n)$. It starts at $L(3)=2$.

**Conjecture.** For every $n\ge4$, swapping two rooks on a straight diagonal can attain $L(n)$. Write $D(n)$ for the minimum when all rooks lie on the two long diagonals, using both. [Diagonals.pdf](Diagonals.pdf) gives a divisor formula for $D(n)$ and shows the conjecture is equivalent to

$$
L(n)=\min\{D(n),D(n+1)\}.
$$

Exhaustive searches confirm the formula through order 29.

## What we can prove

* **Two diagonals.** Every minimum in this family comes from swapping two symmetrically placed rows. The [Lean proof](../lean/Diagonal/README.md) assumes Ramanujan’s two-prime theorem for unbounded orders and checks a finite prime certificate separately.
* **At most three rooks moved.** The [swap theorem](../lean/Diagonal/Swaps.md) proves the displayed score is best in this family for every $n\ge4$. This gives an unrestricted upper bound.
* **At least $15n/16$ rooks on one diagonal.** [NearDiagonal.pdf](NearDiagonal.pdf) proves the same minimum in this family for $n\ge32$, the first possible order. The proof includes a [finite check](NearCheck.md) in [C++17](near.cpp) through order 262,144.

## Independent checks

With Python 3.9 or later, run

```sh
python3 -B check.py
python3 -B check.py --full
```

The [short check](checks.txt) tests the finite proof cases, the single-swap formula through order 50 and every permutation through order 9 using rational arithmetic. `--full` adds a comparison with [results.csv](results.csv) using GCC or Clang with C++17. Allow several minutes. The `minimizers` column includes reflected placements. Columns `n2` through `n7` count boards at each score.

Build [Diagonals.tex](Diagonals.tex) and [NearDiagonal.tex](NearDiagonal.tex) with two pdfLaTeX passes, REVTeX 4.2 and TikZ.

## Why order 29 settles scores 2 through 7

A board scoring $s\ge2$ is noncollinear. For $n\ge4$, [Ungar’s theorem](https://doi.org/10.1016/0097-3165(82)90045-0) gives at least $2\lfloor n/2\rfloor$ slopes. Each rook direction accounts for at most four slopes ($x,-x,1/x,-1/x$), so $n\le4s+1$. For $s\le7$ this gives $n\le29$.

[low_scores.cpp](low_scores.cpp) independently counts placements at orders 2 through 29, stopping a branch only at its eighth direction. Order 1 scores zero. Thus [low_scores.csv](low_scores.csv) settles all six counts for every order. For example, 4, 10 and 6 boards score 2 at orders 3, 4 and 5 respectively. No others do.

```sh
c++ -std=c++17 -O3 low_scores.cpp -o low_scores
./low_scores > reproduced.csv
diff low_scores.csv reproduced.csv
```

AI-assisted research draft for independent review. No priority claim is made.
