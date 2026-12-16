# Who proved the maximum, and who counted the winners?

[Scoreboard](../SCOREBOARD.md) · [All six reviews](README.md) · [Problem index](../README.md) · 16 December 2026

On an eight-by-eight board, queens can make **288** moves. Could another arrangement tie that score? If it falls short, how close can it get? Each question needs its own proof.

## Earlier work

The eight-by-eight example has a long history. [Jeff Coakley's *Queenfest 13*](https://coakleychess.com/puzzlingside/archives/Puzzling_Side_087_Queenfest_IV_Breaking_Free.pdf#page=13) traces it to Nenad Petrović in 1946. Petrović used bishops in the four corners. Replacing them with queens leaves the score unchanged because the edges are full. Coakley describes the all-queen pattern as unique on that board.

Stephen Ainley gave the all-queen arrangement in [*New Scientist*, 31 July 1980](https://enigmaticcode.wordpress.com/2013/03/10/enigma-69-maximum-queen-moves/). Jim Randell's 2013 comment there already suggests the general formula. [A275815](https://oeis.org/A275815) credits Alec Jones with the conjecture on 16 November 2016. Jeffrey Shen [sketched an argument for large boards](https://math.stackexchange.com/questions/2060592/) that December.

Peter Kagey posed the bishop identity in [A278212](https://oeis.org/A278212) on 24 November 2016. His [Problem 17](https://peterkagey.com/problems/017/) groups all three pieces together in the [2020 collection](https://www.gathering4gardner.org/g4g14gift/G4G14-PeterKagey-OpenishProblems.pdf#page=18).

**Earlier Lean proofs cover the queen and bishop maxima.** Foundation-0/math0 records the [bishop result](https://github.com/Foundation-0/math0/blob/main/results/oeis-a278212/README.md) on 24 October 2026 and the [queen result](https://github.com/Foundation-0/math0/blob/main/results/oeis-a275815/README.md) on 29 October. Together these give $Q_n=8(n-2)^2$ and $B_n=4(n-2)^2$ for $n\ge6$, and $B_n=\lfloor Q_n/2\rfloor$ for every positive $n$. The later [Left to Solve proof](https://github.com/lefttosolve2/open-math-agents/pull/132853) [credits math0](https://github.com/lefttosolve2/open-math-agents/issues/302735).

The math0 [paper](https://github.com/Foundation-0/math0/blob/main/results/oeis-a278212/paper.tex) also establishes the queen bound from side seven. The separate [short proof](https://github.com/Foundation-0/math0/blob/main/results/oeis-a275815/short-proof.md) bounds the queen score for $n\ge8$. It stops before determining when equality holds.

## Results for which we found no earlier full proof

- **[Rooks](../problems/A278211.md).** Chai Wah Wu gave the construction scoring $4(n-2)^2+8$ on 20 November 2016. Christian Sievers extended [A278211](https://oeis.org/A278211) through side 50 on 31 October 2023. The question is whether any placement can beat Wu's score. [The proof here](../chess/lean/RookMoves/README.md) rules this out for every $n\ge7$.
- **[All winning rook placements](../chess/lean/RookMoves/Orbits.md).** From side eight, each corner independently allows eight patterns. This gives 4,096 placements, or 610 after rotations and reflections. The proof also counts winners by number of rooks. [Counts below side eight](../chess/Moves/rook_search.txt) come from exhaustive search.
- **[Uniqueness](../chess/Moves/Border.pdf).** From side six, only the filled border maximizes the moves of either queens or bishops.
- **[Second place for queens](../problems/QueenRunnerUp.md).** For $n\ge6$ the gap to the next distinct score is $\min(n-5,5)$. On the eight-by-eight board that means **285** moves.

These are candidates for further review. We searched by sequence number, formula, placement count and problem description. The tables for [bishops](https://oeis.org/A278213), [queens](https://oeis.org/A278214) and [rooks](https://oeis.org/A278215) fix the number of pieces and record scores. Sievers's rook table reaches side 16. Counting placements that achieve a score is a separate question.
