# Who proved the maximum, and who counted the winners?

[Scoreboard](../SCOREBOARD.md) · [All six reviews](README.md) · [Problem index](../README.md) · 16 December 2026

Queens can make **288** moves on an 8 × 8 board. Can two arrangements tie for first? How close is second place?

## Earlier work

[Jeff Coakley’s *Queenfest 13*](https://coakleychess.com/puzzlingside/archives/Puzzling_Side_087_Queenfest_IV_Breaking_Free.pdf#page=13) traces the pattern to Nenad Petrović in 1946. Petrović used bishops at the corners. With the edges full, replacing them with queens leaves the score unchanged. Coakley describes the all-queen pattern as unique on this board.

Stephen Ainley gave the all-queen arrangement in [*New Scientist*, 31 July 1980](https://enigmaticcode.wordpress.com/2013/03/10/enigma-69-maximum-queen-moves/). Jim Randell's 2013 comment there already suggests the general formula. [A275815](https://oeis.org/A275815) credits Alec Jones with the conjecture on 16 November 2016. Jeffrey Shen [sketched an argument for large boards](https://math.stackexchange.com/questions/2060592/) that December.

Peter Kagey posed the bishop identity in [A278212](https://oeis.org/A278212) on 24 November 2016. His [Problem 17](https://peterkagey.com/problems/017/) groups all three pieces together in the [2020 collection](https://www.gathering4gardner.org/g4g14gift/G4G14-PeterKagey-OpenishProblems.pdf#page=18).

**Earlier Lean proofs cover the queen and bishop maxima.** Foundation-0/math0 records the [bishop result](https://github.com/Foundation-0/math0/blob/main/results/oeis-a278212/README.md) on 24 October 2026 and the [queen result](https://github.com/Foundation-0/math0/blob/main/results/oeis-a275815/README.md) on 29 October. Together these give $Q_n=8(n-2)^2$ and $B_n=4(n-2)^2$ for $n\ge6$, and $B_n=\lfloor Q_n/2\rfloor$ for every positive $n$. The later [Left to Solve proof](https://github.com/lefttosolve2/open-math-agents/pull/132853) [credits math0](https://github.com/lefttosolve2/open-math-agents/issues/302735).

The math0 [paper](https://github.com/Foundation-0/math0/blob/main/results/oeis-a278212/paper.tex) also establishes the queen bound from side seven. The separate [short proof](https://github.com/Foundation-0/math0/blob/main/results/oeis-a275815/short-proof.md) bounds the queen score for $n\ge8$. It stops before determining when equality holds.

## Where we found no earlier full proof

- **[Rooks](../problems/A278211.md).** On 20 November 2016, Chai Wah Wu gave a construction scoring $4(n-2)^2+8$. Christian Sievers extended [A278211](https://oeis.org/A278211) through side 50 on 31 October 2023. [Our proof](../chess/lean/RookMoves/README.md) shows Wu’s score is optimal for every $n\ge7$.
- **[All winning rook placements](../chess/lean/RookMoves/Orbits.md).** From side eight, each corner independently allows eight patterns. This gives 4,096 placements, or 610 after rotations and reflections. The proof also counts winners by number of rooks. [Counts below side eight](../chess/Moves/rook_search.txt) come from exhaustive search.
- **[Uniqueness](../chess/Moves/Border.pdf).** From side six, only the filled border maximizes the moves of either queens or bishops.
- **[Second place for queens](../problems/QueenRunnerUp.md).** For $n\ge6$ the gap to the next distinct score is $\min(n-5,5)$. Four placements tie for second, except at side 10 where both constructions work and eight tie. The [count](../chess/Moves/RunnerUp.pdf) uses a written proof with C++ checks.

We searched by sequence, formula, count and problem description. The tables for [bishops](https://oeis.org/A278213), [queens](https://oeis.org/A278214) and [rooks](https://oeis.org/A278215) give scores for fixed piece counts. They leave the number of winners undetermined. Sievers’s rook table reaches side 16.

## Specifying the number of rooks

Peter Kagey’s [A278215](https://oeis.org/A278215) asks for the best score with **exactly** $k$ friendly rooks. [Christian Sievers’s table](https://oeis.org/A278215/b278215.txt) gives every count on boards through side 16. The [formula](../chess/Moves/FixedRooks.pdf) reproduces all 1,512 entries. [Lean](../chess/lean/RookMoves/Fixed.md) proves the upper bound and constructs a winner for each pair $(n,k)$. Our search by sequence number, fixed rook count, mobility and maximum moves found no earlier general formula. Priority is uncertain.

## Queens confined to one color

[George Baloglou’s question](https://math.stackexchange.com/questions/4397136/black-queens-on-n-times-n-board) asks about the color of the squares. All queens must avoid one another. The related entries are [A352241](https://oeis.org/A352241) for black squares and [A352426](https://oeis.org/A352426) for white squares.

- Andy Huchala reported that the five-part prediction for black squares failed at sides 52 and 57. In November 2026 [physbuzz](https://github.com/lefttosolve2/open-math-agents/pull/10074) formalized these cases and proved $m^2+3nm\le3n^2+1$, ruling out the prediction at all sides from 159 onward.
- [Alexander Richard Towell](https://queelius.github.io/research/oeis-contributions/) used weights on rows, columns and diagonals to prove the black-square maximum of 49 at side 63. The method of assigning weights to lines has clear precedents.
- Our [family of weights](../chess/Moves/MonoQueens.pdf) proves $19nm\le15n^2+5$ at every size for both colors. An exact sum at side 133 helps rule out the old prediction for every $n\ge129$. We found no matching all-size bound in searches by sequence, ratio or same-color queen terminology.

The entries reviewed on 16 December 2026 gave black-square counts through side 60 and at 63, and white-square counts [through side 92](https://oeis.org/A352426/b352426.txt). Our [eleven exact counts](../chess/lean/MonoQueens/README.md#exact-values) are isolated results beyond those tables. The gaps between them remain. A search of public sources cannot establish priority.
