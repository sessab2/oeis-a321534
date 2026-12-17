# Maximizing moves with rooks, bishops and queens

![A seven-by-seven board with queens filling its border. Four straight and four diagonal arrows lead to the center.](../../problems/figures/queen-moves.svg)

[Queens](../../problems/A275815.md) · [Second place](../../problems/QueenRunnerUp.md) · [Bishops](../../problems/A278212.md) · [Rooks](../../problems/A278211.md) · [Semi-bishops](../../problems/A187235.md) · [All problems](../../README.md)

Count moves by destination. On this board, each of the 25 empty squares can receive a queen from eight directions. That gives **25 × 8 = 200 moves**. Occupied squares receive none.

## Results on an $n\times n$ board

| Problem | Result | Paper | Lean guide |
| --- | --- | --- | --- |
| [Queens](https://oeis.org/A275815) and [bishops](https://oeis.org/A278212) | For $n\ge6$, only the filled border wins. For all $n\ge1$, the bishop maximum is half the queen maximum rounded down. | [Border](Border.pdf) | [Maxima](../lean/Border/README.md) |
| Second place for queens | For $n\ge6$, the next distinct score falls short by $\min(n-5,5)$ moves. Four boards tie for second except at side 10, where eight tie. | [Runner-up](RunnerUp.pdf) | [Gap](../lean/Border/RunnerUp.md) |
| [Exactly $k$ rooks](../../problems/A278215.md) | A closed formula and a matching board for every count. | [Fixed count](FixedRooks.pdf) | [All cases](../lean/RookMoves/Fixed.md) |
| [Black](../../problems/A352241.md) or [white](../../problems/A352426.md) squares | At most $\lfloor15n/19\rfloor$ nonattacking queens, except on black at side 1 and white at side 5. | [Line weights](MonoQueens.pdf) | [Both colors](../lean/MonoQueens/README.md) |
| [Rooks](https://oeis.org/A278211) | For $n\ge7$, filling the border except the corners wins. For $n\ge8$, eight choices at each corner give all $8^4=4096$ winners. | [Rooks](RookMoves.pdf) | [Placements](../lean/RookMoves/README.md) |
| [Semi-bishops](https://oeis.org/A187235) | This problem counts nonattacking placements. Each corresponds to a unique parity-preserving permutation with a prescribed number of cycles. | [Semi-bishops](Semibishops.pdf) | [Bijection](../lean/SemiBishops/README.md) |

Rooks may share rows and columns here. The [rook directions problem](../../RookDirections.md) requires one per row and column.

math0 previously proved the [queen and bishop maxima](../../literature/moves.md) in Lean. Here we also characterize equality. The [semi-bishop identity](../../literature/kings.md) follows from earlier Stirling number formulas.

## Independent computations

Run from this directory with a C++17 compiler and Python 3.9+ (standard library only).

```sh
c++ -std=c++17 -O3 rook_search.cpp -o rook_search
./rook_search
python3 -B count_rooks.py
python3 -B check_rooks.py
python3 -B fixed_rooks.py
c++ -std=c++17 -O3 SmallBoards.cpp -o small
./small
python3 -B check_chess.py
python3 -B gap.py
c++ -std=c++17 -O3 runner_count.cpp -o runner_count
./runner_count
```

| Program | Output | Coverage |
|---|---|---|
| rook_search.cpp | [rook_search.txt](rook_search.txt) | All subsets through order 7, pruning by exact independent line maxima. Columns give order, best score, winning subsets and symmetry classes. |
| count_rooks.py | [rook_counts.txt](rook_counts.txt) | Separate enumeration by the equality conditions at orders 7 and 8. For each compatible interior, test possible row and column endpoints, then match the four shared corner bits. |
| [fixed_rooks.py](fixed_rooks.py) | Printed checks | Tries all placements through side 4 and traces moves on constructed boards through side 22 and at selected larger sizes. |
| check_rooks.py | [rooks.txt](rooks.txt) | Scores every constructed optimum at orders 8, 9, 10 and 14, checks the number of classes and the polynomial by rook count. |
| SmallBoards.cpp | [small.txt](small.txt) | Exhaustive enumeration of the bishop and queen maxima through order 6. |
| check_chess.py | [checks.txt](checks.txt) | Finite line estimates, queen weights and a check of the semi-bishop bijection by direct permutation counts. |
| gap.py | [gap.txt](gap.txt) | Finite estimates for the second-highest queen score and further checks on the weights. |
| [runner_count.cpp](runner_count.cpp) | Printed checks | Counts first and second places at sides 2–6 and checks the remaining loss bounds for sides 7–11 in the [proof](RunnerUp.pdf). |

To rebuild a paper, run pdfLaTeX twice on its `.tex` file with REVTeX 4.2 and TikZ installed.
