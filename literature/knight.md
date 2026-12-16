# A003192 · How many ways can a knight set the record?

[Scoreboard](../SCOREBOARD.md) · [All six reviews](README.md) · [Problem index](../README.md) · 16 December 2026

On a 10 × 10 board, **the maximum of 61 moves was known**. Our [exhaustive search](../chess/Uncrossed/README.md) finds just one winning shape. We found no earlier count for this board.

## Three questions about the same picture

| Question | Evidence |
| --- | --- |
| Can a knight make 61 moves without crossing its path? | Yes. [Alex Chernov’s archived record](https://web.archive.org/web/20210416192043/http://ukt.alex-black.ru/index.php?m=10&n=10&closed=0) credits Bernard Lemaire in 1976. [Robin Merson’s letter of 9 November 1990, page 4](https://mayhematics.com/t/t2/2n_merson1990.pdf#page=4) shows a route. |
| Could it make 62? | No. [OEIS A003192](https://oeis.org/A003192) credits Jeff Sponaugle on 25 November 2026 with establishing the maxima for sides 10 through 14 by a row-by-row computation. His method uses a midpoint ordering idea from Derek Kisman. Our C++ search independently confirms side 10. |
| How many routes tie? | Sponaugle gives [one example per size](https://oeis.org/A003192/a003192.txt). Our [classification](../chess/Uncrossed/classify.txt) finds **one shape**. Rotations and reflections give eight different paths on a fixed board. Starting at either end gives 16 directed paths. |

## Are these the same route?

Yes. Chernov’s archive lists one route for this size. Its digits encode the eight possible jumps in circular order. Starting at $(2,5)$, let digit 1 mean one row up and two columns right, then number the remaining jumps counterclockwise with row zero at the top. The first two digits, 4 and 7, take the knight to $(1,3)$ and then $(3,4)$. All 61 jumps match Sponaugle’s list.

Reverse Sponaugle’s list and map $(r,c)$ to $(9-c,r)$. Its last three squares $(5,7),(6,9),(4,8)$ become the first three pairs **14 06 25** in ours. All 62 agree. Matching the example still leaves the question of ties.

[Lean checks the 61 moves](../chess/lean/Uncrossed/Ten.lean). Ruling out longer paths and counting every winner both depend on the C++ enumeration.

## How much of a large board can a knight visit?

[Donald Knuth’s 1969 letter, page 155](https://oeis.org/A003192/a003192.pdf#page=2) already implies coverage approaching 100%. For large $s$ divisible by four, his closed route has $s^2-8s+12$ moves. Removing the closing jump preserves every visit. Inside an $n\times n$ board we can take $s\ge n-3$, so the missed fraction tends to zero.

[G. P. Jelliss](https://mayhematics.com/t/2n.htm) describes diagonal zigzags, Merson’s extensions and longer routes. On a 16 × 16 board, for example, our simple construction gives 109 moves, Knuth’s opened cycle gives 139 and Alexander Fischer reached 183 in 2006.

Our [Lean-checked bounds](../chess/lean/Uncrossed/Dense.md) show why the number of misses grows linearly. For $n\ge7$, our construction misses $11n-30$ squares and **every** path must miss at least $2n-4$. The second bound comes from fitting visits along the four edges. Merson counted losses near the edges of his constructions. We found no exact match for the argument that applies to all paths.

[Besa, Johnson, Mamano and Osegueda, Lemma 12, pp. 11–12](https://doi.org/10.4230/LIPIcs.FUN.2021.4) imply a weaker linear bound. They study crossings in full tours. For three consecutive edge squares with a jump in and out of each, there are 216 patterns. Their pattern graph has no cycle without crossings. Any 217 consecutive disjoint triples would repeat a pattern. Each block of 651 edge squares therefore contains an endpoint or a miss. Two endpoints leave at least $\lfloor n/651\rfloor-2$ misses on one edge.

## Scope of the search

We searched for uncrossed, non-crossing and non-intersecting knight paths, optimum counts and general bounds, including French, German and Russian queries. [Kisman’s tables reported by Tanya Khovanova in 2023](https://blog.tanyakhovanova.com/2023/07/the-power-of-a-computational-proof-uncrossed-knights-tours-continued/) reach width 10 for closed tours and width 9 for open paths. [Jelliss’s symmetry tables](https://mayhematics.com/t/2nb.htm) restrict which paths qualify. Neither counts all optimal open paths at side 10. Other historical records could still contain a count, so priority for the classification remains uncertain.
