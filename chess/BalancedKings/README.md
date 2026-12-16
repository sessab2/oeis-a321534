# Balanced kings

![The two legal eight by eight boards, reflected left to right. The highlighted rows on the left use columns 2, 4, 6 and 8.](../../problems/figures/A387098.svg)

[Why only two boards work](../../problems/A387098.md) · [All problems](../../README.md)

Read [BalancedKings.pdf](BalancedKings.pdf) for the existence criterion and the growth of the count. [Kings.pdf](Kings.pdf) gives a short illustrated proof of uniqueness up to a reflection at the threshold. Both papers have self-contained REVTeX sources. Run pdfLaTeX twice on the corresponding .tex file with REVTeX 4.2 and TikZ installed.

## Which claims have been checked?

| Claim | Proof |
|---|---|
| Positive integers $n,k$ admit a balanced nonattacking placement exactly when $n\ge 4k$ or $(n,k)=(1,1)$ | [KingsComplete.lean](KingsComplete.lean), theorems `Kings.existence_iff` and `Kings.singleton` |
| Exactly two placements exist for every $n=4k$ with $k>0$ | Same source, `Kings.exactly_two`, with two explicit boards |
| Counts of the two constructed families on larger boards | Pages 1–2 of BalancedKings.pdf |
| Asymptotic expansion for fixed $k$ including the first correction | Pages 3–4, written proof |
| Strict increase of the success probability for $k=1$ and eventually for each fixed $k\ge2$ | Page 5, written proof |
| Strict increase beginning at $n=4k$ for every $k\ge2$ | **Conjecture**. The exact comparisons of known values cover $n=8$ through $16$ at $k=2$, $12$ through $15$ at $k=3$, and $16$ through $17$ at $k=4$. |

The success probability uses a uniformly random matching of labeled row and column slots. It allows repeated squares in the sample space and rejects them. The two solutions at equality count as distinct sets of squares. All mathematical arguments use exact counts.

## Reproduction

From this directory run the following with Lean 4.24.0 and Python 3.9 or newer. Only their standard libraries are needed.

```sh
lean -DwarningAsError=true KingsComplete.lean
python3 -B verify.py
python3 -B check_constructions.py 10 2
```

The first command suffices for the formal results. The second also compares axiom lists, checks examples in Lean and Python, tests the constructions and verifies finite arithmetic. Set LEAN to the Lean executable if needed. The third prints a legal board with two kings per row and column. Coordinates start at zero.

[check_growth.py](check_growth.py) takes tabulated counts for $k\ge2$ as numerical inputs. Its finite arithmetic checks do not establish the limiting arguments.

## Attribution

Hamidreza Maleki Tirabadi introduced [A387098](https://oeis.org/A387098), [A389766](https://oeis.org/A389766) and [A389770](https://oeis.org/A389770). The one-king column is [A002464](https://oeis.org/A002464). See also [Cal Poly research conference abstract 43](https://conference.csm.calpoly.edu/index.php/start/mobile/poster/all/all) on the same generalization. These AI-assisted drafts are offered for independent review. No priority or OEIS acceptance is claimed.
