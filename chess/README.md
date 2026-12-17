# Chessboard proofs and conjectures

[Illustrated index](../README.md) · [Research scoreboard](../SCOREBOARD.md) · [Earlier work](../literature/README.md) · [Rook directions](../RookDirections.md)

[ChessProofs.pdf](ChessProofs.pdf) opens with a clickable guide to eighteen papers. Each topic folder contains the PDF and REVTeX source. The Lean guides identify the definitions, theorems and checks.

| Papers and computations | What the proofs establish | Guide |
|---|---|---|
| [Short knight tours](Tours/README.md) | Nine exact formulas and generating functions. For both pieces with $k\ge2$ moves, the quadratic begins exactly at side $2k$. | [Five modules](lean/Tours/README.md) |
| [A003192 on 10 × 10](Uncrossed/README.md) | Lean checks 61 moves. [Exhaustive C++ search](Uncrossed/ten.cpp) proves optimality and counts all winning paths. | [The 62 squares](lean/Uncrossed/Ten.lean) |
| [A003192 on larger boards](../problems/A003192.md) | General lower and upper bounds. An optimal path misses a number of squares that grows linearly with the side length. | [Proofs of both bounds](lean/Uncrossed/Dense.md) |
| [Rook directions](../RookDirections.md) | An exact recurrence for A321531 and A321532. Division by eight for A321534 from side four onward. | [Counting](../any-order/README.md) and [symmetry](../VERIFICATION.md) |
| [Bishops and queens](Moves/Border.pdf) | A275815 and A278212, including the small orders, the unique border optimum from order six, and the relation at every positive order. | [Border](lean/Border/README.md) |
| [Second-highest queen score](Moves/RunnerUp.pdf) | For every $n\ge6$ the next distinct score is $8(n-2)^2-\min(n-5,5)$. Counts of ties use [C++](Moves/runner_count.cpp) for the small boards. | [Runner-up theorem](lean/Border/RunnerUp.md) |
| [Fixed rook count](Moves/FixedRooks.pdf) | Exact maximum with any prescribed number of rooks (A278215). | [Proof and algorithm](lean/RookMoves/Fixed.md) |
| [Queens on one color](Moves/MonoQueens.pdf) | At most $\lfloor15n/19\rfloor$ on black or white, with just two exceptions. | [Bounds](lean/MonoQueens/README.md) |
| [Rook moves](Moves/RookMoves.pdf) | A278211 at all orders. From order eight, all 4,096 optimal boards, their distribution by number of pieces and their 610 symmetry classes. | [Rooks](lean/RookMoves/README.md) |
| [Semi-bishops](Moves/Semibishops.pdf) | A187235 via a bijection for every piece count and a verified counting algorithm. | [Semi-bishops](lean/SemiBishops/README.md) |
| [Balanced kings](BalancedKings/BalancedKings.pdf) | A387098 has positive counts exactly at $n\ge4k$ and $(1,1)$ for positive $k$. There are two boards at $n=4k$. | [Balanced kings](BalancedKings/README.md) |
| [Kings with prescribed row counts](RowKings/README.md) | A390419 has threshold $4k-1$ with the same exception. Strict growth from that threshold and exact formulas at $4k-1$ and $4k$. | [Formulas](lean/RowKings/README.md) and [growth](lean/RowKings/Support.md) |
| [Hexagonal queens](HexQueens/README.md) | A309746 is positive for $12\le n\le60$ and on infinite families. Four residue classes give a factor of twelve between A309746 and A309669. | [Construction and symmetry](lean/HexQueens/README.md) |
| [Within six queens](HexQueens/NearFull.pdf) | At every side $n\ge12$ at least $2n-7$ queens fit without attacking. | [Twelve parallel strings](lean/HexQueens/NearFull.md) |
| [Minimum directions](Diagonals/README.md) | The minimum for up to three moved columns. The two-diagonal theorem assumes Ramanujan's two-prime bound at unbounded orders and has a separate finite certificate. | [Swaps](lean/Diagonal/Swaps.md) and [diagonals](lean/Diagonal/README.md) |

## Scope and open questions

The [larger hexagons](HexQueens/Growth.md) and [near-diagonal bound](Diagonals/NearDiagonal.pdf) combine written arguments with computations. Asymptotic estimates are written proofs. The unrestricted minimum and full hexagons for every side from 12 remain [open](ReviewNotes.md).

## Reproduction

From the repository root, use Python 3.9+ with assertions enabled and Lean 4.24.0 with bundled CaDiCaL. Run the first command for this whole directory, or select topics as below. The [root checks](../VERIFICATION.md) add rook directions and C++ searches.

~~~sh
python3 -B chess/verify.py
python3 -B chess/verify.py Border RookMoves MonoQueens SemiBishops
python3 -B chess/verify.py BalancedKings RowKings Diagonal HexQueens Tours Uncrossed computations
~~~

Builds use temporary directories. Set `LEAN` to the executable’s absolute path if needed. Three tour enumerations, small bishop and queen cases and finite two-diagonal checks trust the Lean compiler. The hexagonal placement certificates use kernel reduction.

To rebuild the collection, run pdfLaTeX twice on `ChessProofs.tex` here with `pdfpages` installed. Open individual papers for live external links.

AI-assisted work for independent review. No priority, peer review or OEIS approval is claimed. No OEIS entries have been edited.
