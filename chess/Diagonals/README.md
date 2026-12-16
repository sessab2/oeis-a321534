# How few directions can noncollinear rooks determine?

![A 32 by 32 board with 30 diagonal rooks. The rooks in rows 10 and 22 have exchanged columns. Fourteen reduced directions appear alongside.](../../problems/figures/MinimumDirections.svg)

[Try one swap](../../problems/MinimumDirections.md) · [Earlier work](../../literature/directions.md) · [All problems](../../README.md)

[Diagonals.pdf](Diagonals.pdf) gives a theorem and a conjecture inspired by Peter Kagey's [A321531](https://oeis.org/A321531) and [A321532](https://oeis.org/A321532). The original questions ask about a maximum. Here the quantity L(n) is the smallest score of a noncollinear placement. It starts at n = 3, with L(3) = 2. We use n ≥ 4 in the paper because the two-diagonal restriction first permits noncollinear boards there.

* **Proved for every n ≥ 4.** If every rook lies on one of the two long diagonals, every minimum is obtained by exchanging two symmetrically placed rows of a straight diagonal. The paper gives a divisor formula D(n) for that minimum.
* **Conjecture for unrestricted boards.** Some single interchange of the rows of a straight diagonal attains the minimum. Equivalently, L(n) = min(D(n), D(n+1)). The proof of this equivalence is on page 2. Exhaustive searches support the conjecture for 4 ≤ n ≤ 29.

## How close to one diagonal?

[NearDiagonal.pdf](NearDiagonal.pdf) proves the proposed minimum when at least $15n/16$ rooks lie on the same long diagonal and $n\ge32$. This is every order where such a noncollinear board exists. The written proof uses the [finite supplement](NearCheck.md) and [C++17 check](near.cpp) below order 262,144. Its [source](NearDiagonal.tex) builds with REVTeX 4.2.

For every $n\ge4$ the [three-column theorem](../lean/Diagonal/Swaps.md) proves the minimum among nonidentity boards obtained by moving at most three columns. It also supplies a witness for the unrestricted upper bound. The [two-diagonal formalization](../lean/Diagonal/README.md) takes Ramanujan’s two-prime bound as a hypothesis at unbounded orders. Lean verifies a finite prime certificate separately.

## Independent checks

Python 3.9 or newer suffices for the short check. It enumerates the finite cases in the proof, checks the single-swap formula through order 50 and scores every permutation through order 9 using rational numbers. Compare the output with [checks.txt](checks.txt).

```sh
python3 -B check.py
```

The full check requires GCC or Clang with C++17. It compares the enumeration with [results.csv](results.csv) and may take several minutes.

```sh
python3 -B check.py --full
```

The column named minimizers counts all configurations of minimum noncollinear score, including reflected placements. The columns n2 through n7 count placements at the indicated scores. Rebuilding the paper takes two passes of pdfLaTeX on [Diagonals.tex](Diagonals.tex), with REVTeX 4.2 and TikZ.

## A finite result about all board sizes

For any fixed score s ≥ 2, a placement with this score is noncollinear. [Ungar's theorem](https://doi.org/10.1016/0097-3165(82)90045-0) gives at least 2 floor(n/2) ordinary slopes for n ≥ 4 noncollinear points. Each direction in the rook problem accounts for at most four slopes, namely x, −x, 1/x and −1/x. Thus n ≤ 4s+1. In particular no board of order 30 or more can have a score between 2 and 7 inclusive.

The independent [low_scores.cpp](low_scores.cpp) checks scores through 7 for every order from 2 through 29. It tracks multiplicities of directions and uses no reflection pruning. Its only cutoff is the appearance of an eighth direction. Consequently [low_scores.csv](low_scores.csv) completely determines each of these six score counts at every order. Order 1 has score zero. For example the score-2 count is 4, 10, 6 at orders 3, 4, 5 and zero elsewhere.

```sh
c++ -std=c++17 -O3 low_scores.cpp -o low_scores
./low_scores > reproduced.csv
diff low_scores.csv reproduced.csv
```

AI-assisted research draft for independent review. No priority claim is made.
