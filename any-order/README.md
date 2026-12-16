# Rook directions at every order

[Illustrated problem](../RookDirections.md) · [Proof](AnyOrder.pdf) · [Lean guide](LeanGuide.md) · [Scoreboard](../SCOREBOARD.md)

Place one rook in each row and column. To find a pair’s direction, sort the absolute coordinate gaps and reduce the ratio. For example, $(2,1)$ and $(4,2)$ both give $(1,2)$.

For every positive $n$, the [recurrence on page 1](AnyOrder.pdf) gives the maximum number of directions ([A321531](https://oeis.org/A321531)) and the number of placements attaining it ([A321532](https://oeis.org/A321532)). Page 2 gives a signed sum for the number of boards at each score.

## Calculate an answer

From this directory, run [rook_all.py](rook_all.py) with Python 3.9 or later. It needs only the standard library.

```sh
python3 rook_all.py 4 5 10 12
```

At order 12, **24 boards attain the maximum of 33 directions**. The search accepts any positive order and uses no lookup table. Its cost grows quickly.

For the full score distribution at small orders, try either method below.

```sh
python3 edge_sum.py 4 5
python3 coefficient.py --histogram 4 5 6
```

[edge_sum.py](edge_sum.py) evaluates the signed sum. [coefficient.py](coefficient.py) uses [interpolation](Interpolation.md) to pack the counts into the digits of one integer in base $n!+1$. Each array needs $n^n$ entries, over 16 million at order 8.

## What was verified

[Lean](AnyOrder.lean) proves that both forms of the recurrence give the same maximum and tie count as listing every permutation. The proof works for all $n$ independently of the symmetry theorem. [build.txt](build.txt) lists its axiom dependencies. [Examples.lean](Examples.lean) gives numerical tests.

The following results have separate written proofs and computational checks.

| Claim | Check |
|---|---|
| [Signed sum](AnyOrder.pdf) counts boards at each score | [Compare with every permutation](test_formula.py) through order 5 |
| [Interpolation](Interpolation.md) gives the same counts | [Check all coefficients](polynomial-test.txt) through order 7 |
| [Search bounds and symmetry reductions](AllOrders.md) preserve the maximum and tie count | [Test](solver-test.txt) through order 14, including direct enumeration through 9 |
| [Adding two rows and columns](../research/Extensions.md) increases the maximum strictly. One suffices at prime powers. | [Small boards](notes-test.txt) |

## Reproduce the checks

```sh
python3 -B verify.py
python3 -B verify.py --lean --notes --long
```

Use the flags independently. `--notes` checks the research examples. `--long` runs slower finite tests. `--lean` compares axiom dependencies and examples with the recorded output and checks repeat counts against the polynomial at orders 4 and 6. Put Lean 4.24.0 on `PATH` or set `LEAN` to its executable.

For the proof alone, run `lean -DwarningAsError=true AnyOrder.lean`. Build [AnyOrder.tex](AnyOrder.tex) with two passes of pdfLaTeX, REVTeX 4.2 and TikZ.

## What remains open in this work

Does the normalized maximum $M_n/n^2$ converge? The [research notes](../research/) give bounds, leaving both convergence and the limiting value open.

```math
0.181171418 < \liminf_{n\to\infty} M_n/n^2
\le \limsup_{n\to\infty} M_n/n^2 < 0.223614701.
```

* [Large gaps](../research/HighGap.md) and [boundary parity](../research/StripBound.md) give the upper estimate. A [finite version](../research/FiniteStrip.md) applies at any order where its hypotheses hold.
* [Shifted Lempel arrays](../research/Golomb.md) give the lower estimate. See [which shifts work best](../research/LempelTranslations.md) and [bounds for boards with few repeated cyclic differences](../research/CyclicLimit.md).
* The [uniform random mean](../research/Random.md) and the construction give the [asymptotic running-time bound](AllOrders.md). Finite correctness is independent of this bound.
* [Recorded checks](notes-test.txt) cover arithmetic and examples. The analytic steps require mathematical review.

Peter Kagey posed the OEIS questions. This AI-assisted work is for independent review. It carries no claim of priority or external acceptance.
