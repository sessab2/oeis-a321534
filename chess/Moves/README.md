# Maximum moves and a permutation bijection

![A seven-by-seven board with queens filling its border. Four straight and four diagonal arrows lead to the center.](../../problems/figures/queen-moves.svg)

[Queens](../../problems/A275815.md) · [Second place](../../problems/QueenRunnerUp.md) · [Bishops](../../problems/A278212.md) · [Rooks](../../problems/A278211.md) · [Semi-bishops](../../problems/A187235.md) · [All problems](../../README.md)

[Exactly 4096 ways to maximize rook moves](RookMoves.pdf) gives a formula for [A278211](https://oeis.org/A278211) and counts every maximizing set of squares. Here the pieces can share rows and columns. This is a different problem from counting directions between nonattacking rooks.

[The bishop and queen paper](Border.pdf) proves the conjectures in [A278212](https://oeis.org/A278212) and [A275815](https://oeis.org/A275815) using an estimate for each line and an exhaustive search at small sizes. [The second-highest queen score](RunnerUp.pdf) uses that estimate. A [separate proof effort](https://lefttosolve.com/a/ahrazzle) on A275815 is recorded online.

[From semi-bishops to permutation cycles](Semibishops.pdf) gives a direct bijection for the interpretation in [A187235](https://oeis.org/A187235). The OEIS entry already gives a related Stirling number identity.

## Verification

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

For the papers, run pdfLaTeX twice on the matching .tex source with REVTeX 4.2 and TikZ installed. These are written proofs for independent review. See the formal proofs for [rooks](../lean/RookMoves/README.md), [bishops and queens](../lean/Border/README.md) and [semi-bishops](../lean/SemiBishops/README.md). The [runner-up guide](../lean/Border/RunnerUp.md) describes the complete Lean proof, including independent certificates at orders 7 through 11.
