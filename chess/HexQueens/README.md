# Seven queens at a time

![On hexagons of sides 4 and 12, seven and twenty-three queens respectively occupy every row.](../../problems/figures/A309746.svg)

[Seven queens at a time](../../problems/A309746.md) · [Twelve views of one solution](../../problems/A309669.md) · [Earlier work](../../literature/hexagons.md) · [All problems](../../README.md)

Can we put one queen in every row without any two attacking? [A309746](https://oeis.org/A309746) counts these placements. [A309669](https://oeis.org/A309669) counts them up to rotations and reflections. The [two-page proof](HexQueens.pdf) builds full placements on infinitely many boards and relates the two counts in four residue classes. Existence for **every** side $n\ge12$ remains open here.

## Within six rows for every side from 12

![At side 61 the construction puts 117 queens on 121 rows. At side 121 it puts 237 queens on 241 rows.](../../problems/figures/NearFull.svg)

The [one-page proof](NearFull.pdf) arranges queens in twelve strings. Increasing the side by 60 adds 120 rows. Each string gains ten queens, so the number of empty rows stays fixed. See the [Lean proof and checker](../lean/HexQueens/NearFull.md) and [REVTeX source](NearFull.tex).

## Full placements

[Witnesses](witnesses.txt) cover sides 12 through 60. Each line gives $n$ followed by the $2n-1$ values of $y$ in increasing order of $x=1-n,\ldots,n-1$. Recover $z=-x-y$. The [Lean checker](../lean/HexQueens/HexWitness.lean) proves that each [verified list](../lean/HexQueens/Placements.lean) gives a legal placement. One example settles existence for that size.

For larger boards, [Lean proves](../lean/HexQueens/Independent.lean) that each queen can independently become a seven-queen pattern or its mirror. Two further [growth rules](Growth.md) and an optional final step have a written proof and a [Python check](check_growth.py).

## How many placements survive a 60° turn?

Write $S(n)$ for the count fixed by this turn. Expand either of the two side-4 solutions to side 25. Its 48 queens around the center form eight groups of six under rotation. Across both starting boards, reflecting any subset of these groups gives $2\cdot2^8=512$ distinct placements in 256 symmetry classes. Counting all the partitions on page 2 of the paper gives **$S(25)=1280$**. Reflections pair them into 640 classes. Thus A309746(25) is at least 1280 and A309669(25) is at least 640.

**Conjecture.** For integers $t\ge0$, $S(3t+1)>0$ exactly when $t$ is 0 or 1, or $t\ge8$ with $t\equiv0,1\pmod4$. We have necessity, examples and infinite families. General sufficiency remains open here.

## Independent checks

From this directory, use Python 3.9 or newer with assertions enabled.

* Run `python3 -B check_witnesses.py` to test explicit moves in all six directions of attack and compare the coordinates with Lean.
* Run `python3 -B check_hex.py` and compare with [checks.txt](checks.txt). It checks both OEIS counts through side 8 by direct search, expands every solution and tests the side-25 construction. It also checks one placement of $7^k$ queens for each $k$ from 1 to 6.
* The same script counts partitions for $t=0,1,4,5,8,9$. The smallest unused number $a$ must start its triple. Choosing $b$ forces $a+b$, so each partition appears once. For each admissible $t$ from 8 to 43, [certificates.txt](certificates.txt) gives $t$ followed by pairs $a,b$ encoding triples $a,b,a+b$. The checker verifies the partition, its differences and the resulting board.

From the repository root, run `python3 -B chess/verify.py HexQueens` to rebuild the [Lean proofs](../lean/HexQueens/README.md).

## Sources

Václav Kotešovec introduced both sequences in 2019. See also the [move directions](https://k15z.github.io/hexchess-zero/docs/engine/move-generation) and Th. Skolem, “On certain distributions of the integers in pairs with given differences,” *Math. Scand.* 5 (1957), 57–68. Skolem pairs with $b-a=i$ give triples $(i,t+a,t+b)$. The bishop moves impose additional restrictions on their differences.

These AI-assisted proofs are for independent review. We claim no priority or external acceptance. To rebuild the paper, run pdfLaTeX twice on [HexQueens.tex](HexQueens.tex) with REVTeX 4.2 and TikZ installed.
