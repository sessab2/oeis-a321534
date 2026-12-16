# Maximizing moves with rooks, bishops and queens

![A seven-by-seven board with queens filling its border. Four straight and four diagonal arrows lead to the center.](../../problems/figures/queen-moves.svg)

[Queens](../../problems/A275815.md) · [Second place](../../problems/QueenRunnerUp.md) · [Bishops](../../problems/A278212.md) · [Rooks](../../problems/A278211.md) · [Semi-bishops](../../problems/A187235.md) · [All problems](../../README.md)

How many moves are available in a single position? Count by destination. The queen board above has **25 empty squares and eight ways to reach each one**. An occupied square accepts no moves.

## What the proofs cover

| Problem | Result | Paper |
| --- | --- | --- |
| [Queens](https://oeis.org/A275815) and [bishops](https://oeis.org/A278212) | From side six, the filled border is the unique optimum for either piece. At every positive size, bishops get half the queen maximum rounded down. | [Border proof](Border.pdf) |
| Second-highest queen score | From side six, the gap below the maximum is $\min(n-5,5)$. | [Runner-up proof](RunnerUp.pdf) |
| [Rooks](https://oeis.org/A278211) | Leaving the corners empty on an otherwise filled border works from side seven. From side eight, four independent corner choices produce all 4,096 winners. | [Rook proof](RookMoves.pdf) |
| [Semi-bishops](https://oeis.org/A187235) | A different counting question. Each nonattacking placement determines a unique permutation, and the construction works in reverse. | [One-page proof](Semibishops.pdf) |

The rooks here may share rows and columns. The [rook directions problem](../../RookDirections.md) requires exactly one rook in each row and column.

Earlier Lean proofs by math0 establish the [queen and bishop maxima](../../literature/moves.md). The proofs here also determine when equality holds. The [semi-bishop identity](../../literature/kings.md) follows from older Stirling number formulas.

## Lean proofs

The guides describe the formal statements and the dependencies of each check. See [rooks](../lean/RookMoves/README.md), [bishops and queens](../lean/Border/README.md), [the second-highest queen score](../lean/Border/RunnerUp.md) and [semi-bishops](../lean/SemiBishops/README.md).

## Independent computations

Use a C++17 compiler such as GCC or Clang, and Python 3.9 or newer. Run the following commands from this directory. All Python programs use only the standard library.

```sh
c++ -std=c++17 -O3 rook_search.cpp -o rook_search
./rook_search
python3 -B count_rooks.py
python3 -B check_rooks.py
c++ -std=c++17 -O3 SmallBoards.cpp -o small
./small
python3 -B check_chess.py
python3 -B gap.py
```

| Program | Output | Coverage |
|---|---|---|
| rook_search.cpp | [rook_search.txt](rook_search.txt) | All subsets through order 7, pruning by exact independent line maxima. Columns give order, best score, winning subsets and symmetry classes. |
| count_rooks.py | [rook_counts.txt](rook_counts.txt) | Separate enumeration by the equality conditions at orders 7 and 8. For each compatible interior, test possible row and column endpoints, then match the four shared corner bits. |
| check_rooks.py | [rooks.txt](rooks.txt) | Scores every constructed optimum at orders 8, 9, 10 and 14, checks the number of classes and the polynomial by rook count. |
| SmallBoards.cpp | [small.txt](small.txt) | Exhaustive enumeration of the bishop and queen maxima through order 6. |
| check_chess.py | [checks.txt](checks.txt) | Finite line estimates, queen weights and a check of the semi-bishop bijection by direct permutation counts. |
| gap.py | [gap.txt](gap.txt) | Finite estimates for the second-highest queen score and further checks on the weights. |

For the papers, run pdfLaTeX twice on the matching .tex source with REVTeX 4.2 and TikZ installed. These are written proofs for independent review.
