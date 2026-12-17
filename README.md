# Chessboard problems from the OEIS

**[Research scoreboard](SCOREBOARD.md)** · [Earlier work](literature/README.md) · [18 papers](chess/ChessProofs.pdf) · [Lean proofs](chess/README.md) · [Run the checks](VERIFICATION.md)

Four rooks make six pairs. How many different directions can those pairs point?

![Four rooks make four directions, a knight visits three squares in two jumps, and seven queens share a hexagon.](problems/figures/Overview.svg)

[Count the directions](problems/A321531.md) · [Trace two knight jumps](problems/A187173.md) · [Fit seven queens on a hexagon](problems/A309746.md)

## Rooks and directions

Place one rook in each row and column. Stretching a line, reflecting it or turning it 90° leaves its direction unchanged in this puzzle. On a 4 × 4 board, **four directions, eight winners and one shape** answer three different questions.

| Question | Answer for a board of side $n$ |
| --- | --- |
| [A321531 · Best score](problems/A321531.md) | A recurrence finds the fewest repeated directions. Subtract that number from the number of pairs. |
| [A321532 · How many winners?](problems/A321532.md) | The same recurrence counts every tie. |
| [A321534 · How many shapes?](problems/A321534.md) | For $n\ge4$, each winner has eight distinct views. Divide the tie count by eight. |
| [Fewest directions off a straight line](problems/MinimumDirections.md) | One swap suffices near a diagonal. The unrestricted case remains open. |

[How the counts fit together](RookDirections.md) · [Results through side 19](order19/counts4-19.csv)

## Knight paths

**[A003192 · How far can a knight go without crossing its trail?](problems/A003192.md)**

Jeff Sponaugle [proved the 10 × 10 record](literature/knight.md) of **61 jumps**. Our [exhaustive search](chess/Uncrossed/README.md) finds just one winning shape. Rotate it, reflect it or trace it backward to get all 16 routes. On [larger boards](chess/lean/Uncrossed/Dense.md) the fraction of squares visited approaches 100%.

### How many short tours fit?

Count the start as a visit. Order matters, and no square repeats. For a **left-handed knight**, face any edge and jump two squares forward and one left. A **king-knight** has all the moves of a king and an ordinary knight.

| Visits | Jumps | Left-handed knight | King-knight |
| ---: | ---: | --- | --- |
| 3 | 2 | [A187173](problems/A187173.md) | [A187851](problems/A187851.md) |
| 4 | 3 | [A187174](problems/A187174.md) | [A187852](problems/A187852.md) |
| 5 | 4 | [A187175](problems/A187175.md) | [A187853](problems/A187853.md) |
| 6 | 5 | [A187176](problems/A187176.md) | [A187854](problems/A187854.md) |
| 7 | 6 | [A187177](problems/A187177.md) | — |

[Sliding a box around the board](chess/Tours/README.md) proves all nine formulas. For $k\ge2$ jumps, the count becomes quadratic in $n$ exactly at $n=2k$.

## Most moves in one position

Count each start and destination separately. Only the first question fixes the number of pieces.

| Piece | Result |
| --- | --- |
| [A278215 · Exactly $k$ rooks](problems/A278215.md) | A formula for every board size and piece count. Fourteen rooks on a 6 × 6 board can make 73 moves. |
| [A278211 · Rooks](problems/A278211.md) | For $n\ge8$, eight choices per corner give $8^4=4{,}096$ winners. |
| [A275815 · Queens](problems/A275815.md) | For $n\ge6$, only the filled border wins. |
| [A278212 · Bishops](problems/A278212.md) | Halve the queen maximum and round down, at every size. |
| [Queens in second place](problems/QueenRunnerUp.md) | For $n\ge6$, the gap is $\min(n-5,5)$ moves. |

## Pieces that never attack

| Question | Result |
| --- | --- |
| [A187235 · How do semi-bishops encode permutations?](problems/A187235.md) | Each occupied diagonal inserts a number into a cycle of the same parity. |
| [A352241 · Queens on black squares](problems/A352241.md) | At most $\lfloor15n/19\rfloor$ fit for $n\ge2$. Five fit on a 7 × 7 board. |
| [A352426 · Queens on white squares](problems/A352426.md) | The same bound holds except on the 5 × 5 board, where four fit. |
| [A387098 · Two kings in every row and column?](problems/A387098.md) | Exactly two arrangements fit on an 8 × 8 board. |
| [A390419 · Two kings per row only?](problems/A390419.md) | Six arrangements fit on a 7 × 7 board and 1,550 on an 8 × 8. |
| [A309746 · A queen in every row of a hexagon?](problems/A309746.md) | Yes for sides 12–60 and infinitely many more. For every $n\ge12$ we can fill all but at most six rows. The full conjecture remains open. |
| [A309669 · Twelve views of one hexagon?](problems/A309669.md) | All twelve differ when $n$ leaves remainder 2, 3, 6 or 11 on division by 12. |

## Check the proofs

[Lean](chess/README.md) checks the formal arguments. The [verification guide](VERIFICATION.md) identifies the results that also rely on compiled calculations or exhaustive search.

<details>
<summary>Run the checks locally</summary>

Run from the repository root with Python 3.9 or newer. The last two commands use Lean 4.24.0 with its bundled CaDiCaL. The last also needs a C++17 compiler.

~~~sh
# Try two board sizes and check the illustrated articles
python3 -B any-order/rook_all.py 4 12
python3 -B problems/check_pages.py

# Check the knight proofs
python3 -B chess/verify.py Tours Uncrossed

# Rebuild all proofs and run the short searches
python3 -B verify.py --modules --smoke
~~~

</details>

## About

[Peter Kagey’s 2018 conjecture](problems/A321534.md) grew into a collection covering 24 [OEIS](https://oeis.org/) entries and two companion puzzles. Under the owner’s direction, OpenAI ChatGPT (Codex) developed the arguments, Lean proofs, programs and figures. We welcome independent review and claim neither priority nor OEIS approval.

[Research scoreboard](SCOREBOARD.md) · [Sources](literature/README.md) · [Open questions](chess/ReviewNotes.md)
