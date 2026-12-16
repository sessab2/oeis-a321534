# Rook directions at every order

Start with [AnyOrder.pdf](AnyOrder.pdf). Page 1 counts repeats and gives an exact recurrence for [A321531](https://oeis.org/A321531) and [A321532](https://oeis.org/A321532). Page 2 proves a finite sum for the full score distribution by cancellation. Both proofs hold for every positive integer $n$. [AnyOrder.tex](AnyOrder.tex) builds with two passes of pdfLaTeX with REVTeX 4.2 and TikZ.

## Calculate an answer

From the directory containing this README, use Python 3.9 or newer with the standard library. For example,

```sh
python3 rook_all.py 4 5 10 12
```

At order 12 the answer is 33 directions and 24 optimal placements. The program accepts any positive order and uses no table of known values. The running time grows rapidly. For the complete distribution at small sizes, try

```sh
python3 edge_sum.py 4 5
python3 coefficient.py --histogram 4 5 6
```

The first command evaluates the signed sum on page 2. The second uses [interpolation](Interpolation.md), with one variable per column. It computes a single integer whose digits in base $n!+1$ count boards at every possible score. Its arrays have $n^n$ entries. Even order 8 would require over 16 million slots per array. Use the first program when only the maximum and count are needed.

## What was verified

| Claim | Basis | How to inspect it |
|---|---|---|
| The repeat and score threshold recurrences return both values for every positive integer $n$ | Lean 4.24.0, using only the standard axioms listed in [build.txt](build.txt) | [AnyOrder.lean](AnyOrder.lean) and [LeanGuide.md](LeanGuide.md) |
| Each coefficient of the signed sum counts boards at that score | Proof on page 2 and comparison with all permutations through order 5 | [edge_sum.py](edge_sum.py) and [test_formula.py](test_formula.py) |
| Interpolation gives the same score counts | [Proof](Interpolation.md) and independent comparison of all coefficients through order 7 | [coefficient.py](coefficient.py), [test_formula.py](test_formula.py) and [results](polynomial-test.txt) |
| The optimized search can skip some orientations and use stronger bounds | Written proofs and tests through order 14, including direct enumeration through 9 | [AllOrders.md](AllOrders.md), [rook_all.py](rook_all.py) and [results](solver-test.txt) |
| Two extra rows and columns strictly increase the maximum, and one suffices at prime powers | Elementary proofs, also checked on small boards | [Extensions.md](../research/Extensions.md) and [checks](notes-test.txt) |

The Lean theorem covers the basic recurrence. It compares the result with the original definitions using all permutations, including the distinct count of winners. It does not rely on a numerical cutoff or on the earlier symmetry theorem. The optimized Python implementation, both polynomial formulas, growth results and asymptotic arguments have separate written justifications. The example evaluations in [Examples.lean](Examples.lean) are tests of the proven recurrence.

## Reproduce the checks

```sh
python3 -B verify.py
python3 -B verify.py --lean --notes --long
```

The flags work independently. Use `--lean` with Lean 4.24.0 on PATH or set LEAN to its executable. It compares the proof's axiom dependencies and examples with the recorded output, and checks repeat counts at orders 4 and 6 against the polynomial. The Lean toolchain file specifies the version for elan. No third-party libraries are required. Use `--long` for the slower finite tests and `--notes` for the supplementary checks. The formal proof by itself needs just

```sh
lean -DwarningAsError=true AnyOrder.lean
```

## What remains open in this work

The formulas are finite at each order. Their cost prevents a quick evaluation at arbitrary large orders. We do not establish convergence of the normalized maximum or determine its limiting value. The accompanying research drafts narrow the estimates to

```math
0.181171418 < \liminf_{n\to\infty} M_n/n^2
\le \limsup_{n\to\infty} M_n/n^2 < 0.223614701.
```

* [Large gaps](../research/HighGap.md) and [boundary parity](../research/StripBound.md) give the upper estimate. A [finite version](../research/FiniteStrip.md) applies at any order where its hypotheses hold.
* [Shifted Lempel arrays](../research/Golomb.md) give the lower estimate. [Translations](../research/LempelTranslations.md) studies which shifts work best within that particular family. [Cyclic differences](../research/CyclicLimit.md) limits the scores of boards with few repeated cyclic differences.
* The [uniform random mean](../research/Random.md) and the construction give the asymptotic running-time estimate in [AllOrders.md](AllOrders.md). That estimate is separate from finite correctness.
* [The recorded checks](notes-test.txt) cover the arithmetic and examples. The analytic steps require mathematical review.

Peter Kagey posed the OEIS questions. This AI-assisted work is for independent review. It carries no claim of priority or external acceptance.
