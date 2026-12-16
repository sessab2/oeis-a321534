# Chessboard proofs and conjectures

[Illustrated index](../README.md) · [Research scoreboard](../SCOREBOARD.md) · [Earlier work](../literature/README.md) · [Rook directions](../RookDirections.md)

Start with [ChessProofs.pdf](ChessProofs.pdf). Its opening page links to sixteen short papers. The original PDFs and REVTeX sources are included in the topic folders. For each problem the Lean guide describes the board model, names the theorems and gives the commands to check them.

| Papers and computations | What the proofs establish | Guide |
|---|---|---|
| [Short knight tours](Tours/README.md) | Nine exact formulas and generating functions. For both pieces with $k\ge2$ moves, the quadratic begins exactly at side $2k$. | [Five modules](lean/Tours/README.md) |
| [A003192 on 10 × 10](Uncrossed/README.md) | Lean checks 61 moves. [Exhaustive C++ search](Uncrossed/ten.cpp) proves optimality and counts all winning paths. | [The 62 squares](lean/Uncrossed/Ten.lean) |
| [A003192 on larger boards](../problems/A003192.md) | General lower and upper bounds. An optimal path misses a number of squares that grows linearly with the side length. | [Proofs of both bounds](lean/Uncrossed/Dense.md) |
| [Rook directions](../RookDirections.md) | An exact recurrence for A321531 and A321532. Division by eight for A321534 from side four onward. | [Counting](../any-order/README.md) and [symmetry](../VERIFICATION.md) |
| [Bishops and queens](Moves/Border.pdf) | A275815 and A278212, including the small orders, the unique border optimum from order six, and the relation at every positive order. | [Border](lean/Border/README.md) |
| [Second-highest queen score](Moves/RunnerUp.pdf) | For every $n\ge6$ the next distinct score is $8(n-2)^2-\min(n-5,5)$. | [Runner-up theorem](lean/Border/RunnerUp.md) |
| [Rook moves](Moves/RookMoves.pdf) | A278211 at all orders. From order eight, all 4,096 optimal boards, their distribution by number of pieces and their 610 symmetry classes. | [Rooks](lean/RookMoves/README.md) |
| [Semi-bishops](Moves/Semibishops.pdf) | A187235 via a bijection for every piece count and a verified counting algorithm. | [Semi-bishops](lean/SemiBishops/README.md) |
| [Balanced kings](BalancedKings/BalancedKings.pdf) | A387098 has positive counts exactly at $n\ge4k$ and $(1,1)$ for positive $k$. There are two boards at $n=4k$. | [Balanced kings](BalancedKings/README.md) |
| [Kings with prescribed row counts](RowKings/README.md) | A390419 has threshold $4k-1$ with the same exception. Strict growth from that threshold and exact formulas at $4k-1$ and $4k$. | [Formulas](lean/RowKings/README.md) and [growth](lean/RowKings/Support.md) |
| [Hexagonal queens](HexQueens/README.md) | A309746 is positive for $12\le n\le60$ and on infinite families. Four residue classes give a factor of twelve between A309746 and A309669. | [Construction and symmetry](lean/HexQueens/README.md) |
| [Within six queens](HexQueens/NearFull.pdf) | At every side $n\ge12$ at least $2n-7$ queens fit without attacking. | [Twelve parallel strings](lean/HexQueens/NearFull.md) |
| [Minimum directions](Diagonals/README.md) | The minimum for up to three moved columns. The two-diagonal theorem assumes Ramanujan's two-prime bound at unbounded orders and has a separate finite certificate. | [Swaps](lean/Diagonal/Swaps.md) and [diagonals](lean/Diagonal/README.md) |

## Scope and open questions

The [larger hexagon constructions](HexQueens/Growth.md) use an induction with Python-checked patterns. The [near-diagonal theorem](Diagonals/NearDiagonal.pdf), asymptotic estimates and separate enumerations in the papers are written or computational results. The general minimum for arbitrary noncollinear rooks and positivity of A309746 at every side from 12 onward remain open here. [ReviewNotes.md](ReviewNotes.md) lists the proposed questions.

## Reproduction

From the repository root use Python 3.9 or newer and the full Lean 4.24.0 distribution with its standard library and bundled CaDiCaL. The first command checks the chess directory. The original rook directions and the C++ searches are included in the [root checks](../VERIFICATION.md). The next two show how to select individual topics.

~~~sh
python3 -B chess/verify.py
python3 -B chess/verify.py Border RookMoves SemiBishops
python3 -B chess/verify.py BalancedKings RowKings Diagonal HexQueens Tours Uncrossed computations
~~~

The root verification command also runs this suite. Lean builds go to temporary directories. All scripts require assertions enabled. Set LEAN to an absolute path if the executable is outside PATH. Three large tour enumerations use compiler evaluation. The small bishop and queen cases use SAT and line weight certificates, and the two-diagonal proof uses compiled finite checks. Those steps trust the Lean compiler. The hexagonal queen witnesses use kernel reduction. The guides list dependencies and the commands for the longer C++ searches.

To assemble the collection, run pdfLaTeX twice on ChessProofs.tex in this directory with pdfpages installed. The individual papers retain their external links. This AI-assisted work is for independent review. No priority, peer review or OEIS acceptance is claimed. No OEIS entries have been edited.
