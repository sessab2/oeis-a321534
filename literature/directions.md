# Rook directions and earlier work

[Scoreboard](../SCOREBOARD.md) · [All six reviews](README.md) · [Problem index](../README.md) · 16 December 2026

**The clearest candidate for a new result is the proof of Peter Kagey’s 2018 conjecture in [A321534](https://oeis.org/A321534).** For $n\ge4$, every winning board has eight distinct images under rotations and reflections. Dividing the number of winners by eight therefore counts their symmetry classes. We found no earlier proof covering every such board size. See the [short proof](../docs/EightImages.pdf) and [Lean formalization](../A321534.lean).

[Left to Solve](https://lefttosolve.com/p/oeis-a321534) now flags a mismatch in the formal statement. The apparent [Lean counterexample](https://github.com/lefttosolve2/open-math-agents/pull/59233) used ordinary slopes. The [public review](https://github.com/lefttosolve2/open-math-agents/issues/121456) explains why that matters. Moves $(1,2)$, $(2,1)$ and $(1,-2)$ have three slopes but give one OEIS direction. Already at $n=4$ the two rules give 12 and 8 winning boards respectively.

## Which counts were already public?

| Question | OEIS table | Other public evidence | First unmatched result here |
| --- | --- | --- | --- |
| [A321531](https://oeis.org/A321531) · Best score | Through 13 | [William Blair](https://github.com/williamjblair/verified-combinatorics/tree/076cb35b37ff7d91efe8fc7ff1826d5d898d1ea1/rook-directions-A321531) supplied orders 11–13 and a lower bound of 43 at 14 in June 2026 | 14 · **43** |
| [A321532](https://oeis.org/A321532) · Winners | Through 9 | [ssepic, 1 December 2026](https://github.com/lefttosolve2/open-math-agents/issues/121456) reported 144, 24, 24 at orders 10–12 | 13 · **48** |
| [A321534](https://oeis.org/A321534) · Classes | Through 10 | The same enumeration gave 3 classes each at 11 and 12 | 13 · **6** |

The last column marks where our [table](../order19/counts4-19.csv) first goes beyond the exact values we located. At 14 the extra step is ruling out 44 or more. At 19 [two searches](../order19/README.md) using the same upper bound establish the maximum of 80 and all 24 winners. Lean checks the 24 examples. Completeness relies on the searches. The [Lean proof of the recurrence](../any-order/AnyOrder.lean) justifies an exact search at any order. Evaluating it can still be expensive. We treat the [recurrence and polynomial formulas](../any-order/README.md) as ways to compute the counts. Recursion, inclusion–exclusion and interpolation are standard techniques.

## How few directions?

Kagey asked about the minimum in [Problem 30, related question 1](https://peterkagey.com/problems/030/) of his [2020 collection](https://www.gathering4gardner.org/g4g14gift/G4G14-PeterKagey-OpenishProblems.pdf#page=31). A straight diagonal scores one. Our [variant](../chess/Diagonals/README.md) excludes straight lines and asks whether one swap from a diagonal always attains the minimum.

Exhaustive checks support the conjecture through order 29. The general case remains open. We found no earlier match for the [two-diagonal classification](../chess/lean/Diagonal/README.md), the [three-column theorem](../chess/lean/Diagonal/Swaps.md) or the [near-diagonal bound](../chess/Diagonals/NearDiagonal.pdf). The written proof for two diagonals invokes [Ramanujan’s prime bound](https://arxiv.org/abs/0907.5232). Its Lean version takes the prime bound as a hypothesis for large orders. The near-diagonal result covers $n\ge32$ with at least $15n/16$ rooks on one main diagonal and uses a [finite computation](../chess/Diagonals/NearCheck.md). [Ungar’s theorem](https://doi.org/10.1016/0097-3165(82)90045-0) on ordinary slopes supplies the cutoff for the separate counts of scores 2–7.

## Growth and rarity

[Golomb’s Costas arrays](https://doi.org/10.1016/0097-3165(84)90015-3) distinguish full displacements such as $(1,2)$ and $(2,4)$. [Warnke, Correll and Swanson](https://mathweb.ucsd.edu/~lwarnke/CostasArrayExponentialDecay.pdf) proved exponential rarity for those arrays. The OEIS score merges these two displacements. We found no matching [growth bounds](../research/README.md) or [rarity estimate for winners](../research/Rarity.md) under this rule. Both are research drafts. Convergence of the maximum divided by $n^2$ remains open here.

Searches covered sequence IDs, exact counts, rook and permutation directions, slopes and Costas arrays across OEIS, arXiv, GitHub, MathOverflow, Math Stack Exchange and author pages. These comparisons cannot establish priority.
