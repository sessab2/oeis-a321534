# Kings and semi-bishops

[Scoreboard](../SCOREBOARD.md) · [All six reviews](README.md) · [Problem index](../README.md) · 16 December 2026

The strongest candidates here concern the **tree formula and growth estimates** for kings. An earlier proof of the minimum board size for balanced kings turns up under a different name. Its authors were studying a puzzle about planting trees.

## Kings in every row and column

Let $T(n,k)$ count boards with $k$ kings in each row and column, as in [A387098](https://oeis.org/A387098). In both king problems, $k$ is positive and a single king on a one-square board is exceptional.

**Minimum size and exactly two boards at equality are known.** The [2010 IMO shortlist, C3](https://afenu.github.io/Shortlist.pdf#page=7) treated $k=25$. Minevich, Cunningham, Karan and Gyllinsky proved the general case in [*Parks*, Theorem 3, pp. 7–8](https://arxiv.org/pdf/2411.02251#page=7) (2024), before the 2025 OEIS entry. Set their row and column quotas equal to $k$. The proof uses only the quotas and the rule against touching. It gives $n\ge4k$ and $T(4k,k)=2$.

**Larger boards are a separate question.** The [constructions](../chess/BalancedKings/BalancedKings.pdf) cover every $n>4k$ and give lower bounds by counting two families. [Lean](../chess/BalancedKings/KingsComplete.lean) covers existence and the equality count. Stricker, Rutenberg, Nadhani and Retsek’s [Cal Poly poster 43](https://conference.csm.calpoly.edu/index.php/start/mobile/poster/all/all) also studies existence. The indexed abstract leaves the precise range unclear. We could not retrieve the full poster, so priority for the extension remains uncertain.

**The leading asymptotic follows from an older theorem.** Put $N=nk$, $d=3k-1$ and $P_{n,k}=(k!)^{2n}T(n,k)/N!$. Match $k$ labeled slots per row to $k$ per column at random. On each side join slots in the same or neighboring lines. A match is legal exactly when the two graphs share no edge after matching. Each has maximum degree at most $d$ and $s=Nd/2-k^2$ edges. For fixed $k$, $(d^2/s)^2\to0$ and $s^2/\binom N2\to d^2/2$. Thus [Bender and Canfield, Theorem 1](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v6i1r36/pdf/#page=2) (1999) gives $P_{n,k}\to e^{-d^2/2}$.

For $k=1$, [TheoremDB R1696](https://theoremdb.org/records/R1696/) (August 2026) already proves strict increase from $n=4$. For fixed $k\ge2$, we found no match for the [first correction and eventual strict increase](../chess/BalancedKings/BalancedKings.pdf#page=4). Increase at **every** step from $4k$ remains conjectural.

## Kings in every row, with columns unrestricted

[A390419](https://oeis.org/A390419) already gives the range, a matrix formula and [counts through row 36](https://oeis.org/A390419/b390419.txt). The proof of *Parks* Theorem 3 shows why $4k-1$ columns are necessary. At equality, adjacent rows split the odd columns. Choosing the first row determines the rest, giving $\binom{2k}{k}$ boards. A short argument gives [strict growth](../chess/lean/RowKings/Support.md). Add an empty column and copy the penultimate row. This misses every board using the last column, including an alternating arrangement aligned to the right edge.

At $4k$ columns, [Brown, Lemmas 1–2](https://arxiv.org/pdf/2111.10331#page=4) (2021 preprint) already encodes pairs of rows by nested sets. Equal row counts force these sets to coincide. We found no earlier version of the [tree walk formula](../chess/RowKings/RowKings.pdf) or the [asymptotic equivalent](../chess/RowKings/RowKingsAsymptotic.pdf) for this restriction. The [Lean proof](../chess/lean/RowKings/README.md) covers the exact counts. The asymptotic has a written proof.

## Semi-bishops and cycles

**The identity follows from known formulas.** Peter Luschny's 2015 conjecture in [A187235](https://oeis.org/A187235) matches Václav Kotešovec's 2011 Stirling sum there with his 2015 formula in [A246117](https://oeis.org/A246117). In fact, for every piece count $k$, choosing the occupied diagonals gives the coefficient of $x^{2n+1-k}$ in

$$
(x+n)\prod_{j=0}^{n-1}(x+j)^2.
$$

This is exactly the cycle polynomial for parity-preserving permutations on $2n+1$ symbols. See also [Cai and Readdy, Proposition 7.6](https://arxiv.org/pdf/1506.03249#page=17) for the equivalent rook recurrence. The [one-page proof](../chess/Moves/Semibishops.pdf) and [Lean formalization](../chess/lean/SemiBishops/README.md) show how to convert each board into a permutation and back.
