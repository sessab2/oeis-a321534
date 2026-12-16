# Balanced kings

![The two legal eight by eight boards, reflected left to right. The highlighted rows on the left use columns 2, 4, 6 and 8.](../../problems/figures/A387098.svg)

[Why only two boards work](../../problems/A387098.md) · [All problems](../../README.md)

Put $k$ kings in each row and column. No two may touch, even diagonally. On a board of side $4k$, every $2\times2$ block in a tiling must hold one king. The only two solutions are mirror images. At $k=2$, dropping the column rule gives [1,550 boards](../RowKings/README.md).

[The one-page proof](Kings.pdf) explains why the two patterns are forced. [BalancedKings.pdf](BalancedKings.pdf) constructs larger boards and estimates how fast their count grows.

The minimum size and both patterns were proved in [*Parks*, Theorem 3](https://arxiv.org/pdf/2411.02251#page=7). The [literature review](../../literature/kings.md) treats the larger boards and growth estimates separately.

## Which claims have been checked?

| Claim | Proof |
|---|---|
| Positive integers $n,k$ admit a balanced nonattacking placement exactly when $n\ge 4k$ or $(n,k)=(1,1)$ | [KingsComplete.lean](KingsComplete.lean), theorems `Kings.existence_iff` and `Kings.singleton` |
| Exactly two placements exist for every $n=4k$ with $k>0$ | Same source, `Kings.exactly_two`, with two explicit boards |
| Counts of the two constructed families on larger boards | Pages 1–2 of BalancedKings.pdf |
| Asymptotic expansion for fixed $k$ including the first correction | Pages 3–4, written proof |
| Strict increase of the success probability for $k=1$ and eventually for each fixed $k\ge2$ | Page 5, written proof |
| Strict increase beginning at $n=4k$ for every $k\ge2$ | **Conjecture**. Exact comparisons cover $n=8$ through $16$ at $k=2$, $12$ through $15$ at $k=3$, and $16$ through $17$ at $k=4$. |

We count mirror images separately. To measure success, match labeled row slots to labeled column slots uniformly at random. Repeated squares count as failures.

## Reproduction

Use Lean 4.24.0 and Python 3.9+ with their standard libraries. Run these commands here.

```sh
lean -DwarningAsError=true KingsComplete.lean
python3 -B verify.py
python3 -B check_constructions.py 10 2
```

Lean checks the two formal claims. `verify.py` also checks axiom lists, examples, constructions and arithmetic. Set `LEAN` to the executable path if needed. The last command prints a sample board with zero-based coordinates.

[check_growth.py](check_growth.py) uses tabulated counts for $k\ge2$ and verifies only finite comparisons. The limiting arguments are in the paper.

Rebuild either paper by running pdfLaTeX twice on its matching .tex source with REVTeX 4.2 and TikZ installed.

## Attribution

Hamidreza Maleki Tirabadi introduced [A387098](https://oeis.org/A387098), [A389766](https://oeis.org/A389766) and [A389770](https://oeis.org/A389770). The one-king column is [A002464](https://oeis.org/A002464). See also [Cal Poly research conference abstract 43](https://conference.csm.calpoly.edu/index.php/start/mobile/poster/all/all) on the same generalization. These AI-assisted drafts are offered for independent review. No priority or OEIS acceptance is claimed.
