# How many directions can rooks determine?

The [illustrated notes](RookDirections.pdf) show the three winning shapes at order 19 on page 1 and explain the search on page 21. See the [LaTeX source](RookDirections.tex) and [search code and winners](../order19/).

Let $M(n)$ be the maximum number of directions and $B(n)$ the number of winners. Does $M(n)/n^2$ converge? The question remains open. The [boundary parity argument](StripBound.md) sharpens the PDF’s upper bound to give

```math
0.181171418 < \liminf_{n\to\infty}\frac{M(n)}{n^2}
\le \limsup_{n\to\infty}\frac{M(n)}{n^2}< 0.223614701.
```

One family of boards gives the lower bound. Counting row and column pairs that can realize large gaps gives the upper bound. Winners are rare too. For all sufficiently large $n$, $B(n)/n!\le e^{-n/3800}$.

These drafts await independent review. The programs check finite calculations. The limiting arguments have neither a Lean formalization nor external peer review.

## Reading guide

| Topic | Argument | Computation |
| --- | --- | --- |
| Convergence and copying smaller boards | [Limits](Limits.md) and pp. 2–3 of the PDF | [Small orders](finite_bounds.py) |
| Large gaps and parity | [Optimizing the bound](HighGap.md) and [the parity improvement](parity_stronger.md) | [Upper estimate](check_upper.py) and [parity](check_parity_stronger.py) |
| Boundary strips | [Asymptotic estimate](StripBound.md) and [finite estimate](FiniteStrip.md) | [Arithmetic](check_strip.py) |
| Extending a board | [Adjacent orders](Extensions.md) | [Examples](check_extensions.py) |
| Translations and cyclic differences | [Translations](LempelTranslations.md) and [cyclic bounds](CyclicLimit.md) | [Translation checks](check_translations.py) and [cyclic checks](check_cyclic.py) |
| Explicit boards | [Shifted Lempel arrays](Golomb.md) | [Rational integration](golomb_constant.py) and [examples](examples.py) |
| Mean and frequency of optima | [Uniform random placements](Random.md) and [rarity](Rarity.md) | [Mean bounds](uniform_check.py) |
| Counting completions | [Partial placements](Projection.md) | [Exact comparison](projected_counts.py) |

Supplementary notes treat [fluctuations](RookFluctuations.md) and two alternative constructions in [Welch.md](Welch.md) and [Welch_lower_bound.md](Welch_lower_bound.md). Each note defines its own notation.

## Reproduction

Run from the repository root with Python 3.9 or later. The second command also scores boards through order 4000. Both use only the standard library.

```sh
python3 research/check.py
python3 research/check.py --large
```

To rebuild the PDF, run pdfLaTeX twice on `RookDirections.tex` from this directory. All figures are drawn in the source.
