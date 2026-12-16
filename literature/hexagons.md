# How close can we get to a full hexagon?

[Scoreboard](../SCOREBOARD.md) · [All six reviews](README.md) · [Problem index](../README.md) · 16 December 2026

A hexagon of side $n$ has $2n-1$ rows. The [construction](../chess/HexQueens/NearFull.pdf) leaves **at most six rows empty** for every $n\ge12$. The [Lean proof](../chess/lean/HexQueens/NearFull.md) covers all those sizes. Whether we can always fill every row remains open here.

## What was known

In [*Kvant*, November 1985](https://www.kvant.digital/issues/1985/11/gik-zadachi_na_geksagonalnoy_doske-809c7e92/), E. Ya. Gik asked how many queens could coexist on the standard Polish hexagonal chessboard. Václav Kotešovec's 2019 [A309746](https://oeis.org/A309746) counts full placements on boards of any side. [A309669](https://oeis.org/A309669) counts them up to rotation and reflection. Call these counts $A(n)$ and $B(n)$.

Both entries list counts through side 15. Kotešovec also reported full placements for sides 12–20. Our [verified examples](../chess/lean/HexQueens/Placements.lean) cover 12–60. **Sides 21–60 extend that published range of examples.** Counting all solutions is a separate problem.

## Which results have precedents?

| Result here | Closest precedent and assessment |
|---|---|
| [Twelve images](../problems/A309669.md) per placement for $n\equiv2,3,6,11\pmod{12}$, hence $A(n)=12B(n)$ | [Bennett and Potts (1967), Tables 3–4](https://doi.org/10.1017/S144678870000505X) classify symmetries on the same hexagon for pieces with just three attack axes. [Taganap and Almuete (2023)](https://nntdm.net/papers/nntdm-29/NNTDM-29-4-774-788.pdf) exclude reflections on a diamond (§4) and give the six attack tests on a board with wraparound (Theorem 5.4). Neither gives these four side classes for Gliński's board. |
| [Seven queens in place of one](../problems/A309746.md), with independent mirror choices giving $A(7n-3)\ge 2^{2n-1}A(n)$ | Block constructions have a long history. [Bača et al., Theorem 1.3 and Corollary 2.2](https://arxiv.org/pdf/1703.09942) discuss Pólya's construction and variable blocks on square boards. The hexagon adds a boundary constraint and extra attack directions. The resulting infinite family, multiplicity and rotation bounds are [proved in Lean](../chess/lean/HexQueens/README.md). |
| [Two growth rules](../chess/HexQueens/Growth.md) starting from $m=79$ queens | Choosing $343m$ or $343m+24$ at each step gives $2^k$ different sizes after $k$ steps. An optional final step gives $49m+4$. We found no matching construction. These are written proofs with Python checks. |

## A sharper test for sixfold symmetry

At side $3t+1$, [Skolem's pairing problem (1957)](https://doi.org/10.7146/math.scand.a-10490) supplies a precedent for partitioning $1,\ldots,3t$ into triples $\{a,b,a+b\}$ with $a<b$. The [extra test](../chess/HexQueens/HexQueens.pdf) comes from the bishop moves. All $3t$ values of $b-a$, $2a+b$ and $a+2b$ across the triples must be distinct.

Each passing partition gives exactly $2^t$ placements fixed by a 60° turn. At side 25 the [exhaustive check](../chess/HexQueens/checks.txt) finds five partitions, giving $5\cdot256=1{,}280$ such placements. At side 28 there are $2{,}048$. These are counts for the symmetric subset. The [general existence conjecture](../chess/HexQueens/README.md) for this subset has been checked through $t=43$.

We found no earlier statement of the six-row bound or the full partition test. We checked OEIS cross-references and preprints and searched in several languages for hexagonal queens, rooks and zero-sum arrays. Earlier work under other terminology may still exist.
