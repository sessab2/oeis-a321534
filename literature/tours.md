# Short knight tours

[Scoreboard](../SCOREBOARD.md) · [All six reviews](README.md) · [Problem index](../README.md) · 16 December 2026

**All nine fixed-length identities have earlier public Lean proofs.** The strongest candidate for a contribution here is the exact board size at which the formula starts working for **every** length of at least two jumps, together with a formula for the last coefficient of the generating function.

[Illustrated proof](../chess/Tours/README.md) · [Lean verification](../chess/lean/Tours/README.md)

## What was already known

R. H. Hardin recorded the counts and empirical quadratics in March 2011. His tables count visits, so three visits mean two moves. Colin Barker proposed the generating functions in April 2018 and also gave recurrences for the king-knight. The entries below link to OEIS and to earlier Lean submissions in [Open Math Agents](https://github.com/lefttosolve2/open-math-agents) from 28–29 November 2026.

| Moves | Left-handed knight · [Hardin’s table](https://oeis.org/A187172) | King-knight · [Hardin’s table](https://oeis.org/A187850) |
| ---: | --- | --- |
| 2 | [A187173](https://oeis.org/A187173) · [Lean](https://github.com/lefttosolve2/open-math-agents/pull/34809) | [A187851](https://oeis.org/A187851) · [Lean](https://github.com/lefttosolve2/open-math-agents/pull/23753) |
| 3 | [A187174](https://oeis.org/A187174) · [Lean](https://github.com/lefttosolve2/open-math-agents/pull/23615) | [A187852](https://oeis.org/A187852) · [Lean](https://github.com/lefttosolve2/open-math-agents/pull/23935) |
| 4 | [A187175](https://oeis.org/A187175) · [Lean](https://github.com/lefttosolve2/open-math-agents/pull/38610) | [A187853](https://oeis.org/A187853) · [Lean](https://github.com/lefttosolve2/open-math-agents/pull/24730) |
| 5 | [A187176](https://oeis.org/A187176) · [Lean](https://github.com/lefttosolve2/open-math-agents/pull/38611) | [A187854](https://oeis.org/A187854) · [Lean](https://github.com/lefttosolve2/open-math-agents/pull/72895) |
| 6 | [A187177](https://oeis.org/A187177) · [Lean](https://github.com/lefttosolve2/open-math-agents/pull/38615) | — |

The counting method has precedents too. [Iwan Jensen (2013, p. 3)](https://arxiv.org/pdf/1309.6709#page=3) groups ordinary self-avoiding walks by the rectangles they span. The submissions for A187174 and A187854 already count the positions of each knight path’s box on the board.

## What the general proof adds

A path of $k$ moves spans at most $2k$ gaps in either direction. This immediately gives a quadratic count for board sides $n\ge 2k$. The extra step is to prove that the quadratic **always fails one side earlier** for both pieces when $k\ge 2$. Every box that causes an error at $2k-1$ contributes an error in the same direction. Taking third differences then gives a numerator of degree exactly $2k+2$ with a negative final coefficient. [Sharp.lean](../chess/lean/Tours/Sharp.lean) proves these claims.

The [paper](../chess/Tours/Tours.pdf) evaluates that coefficient by hand. For the left-handed knight the last coefficient is $-4(k-1)$. For the king-knight, a path that advances two squares on every move can still zigzag sideways. Its sideways motion is an ordinary walk with steps $\pm1$. By symmetry the sum of all ranges is twice the sum of all maxima, so the paper’s $S_k$ equals twice [A189391](https://oeis.org/A189391) at $k$. [Steven Finch (2018, p. 6)](https://arxiv.org/pdf/1802.04615#page=6) gives the walk calculation. Substituting R. J. Mathar’s 2021 identity from that entry gives the final coefficient $4(\mathrm{A152548}(k)-2k\cdot 2^k)$ using [A152548](https://oeis.org/A152548).

We found no earlier statement of the exact cutoff or these coefficient formulas for both pieces at arbitrary length. Both follow from established methods, and the search cannot establish priority.
