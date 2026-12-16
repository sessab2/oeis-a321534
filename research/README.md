# How many directions can rooks determine?

Start with [the illustrated notes](RookDirections.pdf) or the [LaTeX source](RookDirections.tex). Page 1 shows the three optimal boards at order 19 up to symmetry. Page 21 gives the search argument. The [search implementations and representatives](../order19/) are separate from the asymptotic analysis.

Write $M(n)$ for the maximum number of directions and $B(n)$ for the number of placements attaining it. These notes leave convergence of $M(n)/n^2$ open. The [boundary parity argument](StripBound.md) improves the upper estimate in the PDF. The current bounds in these drafts are

```math
0.181171418 < \liminf_{n\to\infty}\frac{M(n)}{n^2}
\le \limsup_{n\to\infty}\frac{M(n)}{n^2}< 0.223614701.
```

The lower bound comes from a specific family of boards. The upper bound comes from counting the pairs of rows and columns that can witness directions with a large gap. The notes also show that the fraction of placements attaining the maximum is at most $e^{-n/3800}$ for all sufficiently large $n$.

These are research drafts for independent review. The programs verify finite calculations. The limiting arguments are written proofs and have not been formalized in Lean or externally refereed.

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

From the repository root, run the first command for a short check. The second also scores the larger examples through order 4000. Both use only Python 3.9 or newer and its standard library.

```sh
python3 research/check.py
python3 research/check.py --large
```

To rebuild the PDF, run pdfLaTeX twice on `RookDirections.tex` from this directory. All figures are drawn in the source.
