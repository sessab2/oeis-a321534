# Chessboard problems from the OEIS

The [proof index](chess/README.md) links each result to its Lean source and verification instructions. The [twelve papers](chess/ChessProofs.pdf) have a clickable contents page. This repository began with the rook directions problem below.

| Problem | Main result | Lean |
|---|---|---|
| [Nine short knight tours](chess/Tours/README.md) | Exact formulas and generating functions for nine entries. With $k\ge2$ moves, the quadratic begins precisely at side $2k$. | [Short tours](chess/lean/Tours/README.md) |
| [A003192](problems/A003192.md) | A lower bound for uncrossed knight paths at every order. | [Construction](chess/lean/Uncrossed/README.md) |
| [A275815](https://oeis.org/A275815) and [A278212](https://oeis.org/A278212) | For $n\ge6$ the unique maximizing placement fills the border. Queen and bishop maxima are $8(n-2)^2$ and $4(n-2)^2$. The bishop maximum is half the queen maximum rounded down at every positive order. | [Border](chess/lean/Border/README.md) |
| [Second-highest queen score](chess/Moves/RunnerUp.pdf) | The gap below the maximum is $\min(n-5,5)$ for every $n\ge6$. | [Runner-up proof](chess/lean/Border/RunnerUp.md) |
| [A278211](https://oeis.org/A278211) | Exact rook maximum for every order, with 4,096 optimal placements in 610 symmetry classes for $n\ge8$. | [Rook moves](chess/lean/RookMoves/README.md) |
| [A187235](https://oeis.org/A187235) | A direct bijection between semi-bishop placements and parity-preserving permutations with prescribed cycle count. | [Semi-bishops](chess/lean/SemiBishops/README.md) |
| [A387098](https://oeis.org/A387098) and [A390419](https://oeis.org/A390419) | Sharp thresholds for balanced and row-restricted kings, and exact counts at the boundary. | [Balanced](chess/BalancedKings/README.md) and [row-restricted](chess/lean/RowKings/README.md) |
| [A309746](https://oeis.org/A309746) and [A309669](https://oeis.org/A309669) | Placements for every side from 12 through 60, infinite families and a symmetry formula. Existence at every side from 12 onward remains open here. | [Hexagonal queens](chess/lean/HexQueens/README.md) |
| [Minimum directions](chess/Diagonals/README.md) | A proposed counterpart to A321531. Several restricted cases are proved. The unrestricted minimum is conjectural. | [Two diagonals](chess/lean/Diagonal/README.md) and [up to three moved columns](chess/lean/Diagonal/Swaps.md) |

## Directions between nonattacking rooks

Place one rook in each row and column of an $n\times n$ board. Two pairs give the same direction if their absolute gaps agree after sorting and dividing by their greatest common divisor. For example, $(1,2)$ and $(2,-4)$ both give $(1,2)$.

| OEIS entry | What it measures | Result |
| --- | --- | --- |
| [A321531](https://oeis.org/A321531) | Maximum number of directions | An exact recurrence and a finite sum for every $n\ge1$ |
| [A321532](https://oeis.org/A321532) | Number of placements attaining the maximum | The same two formulas count all ties |
| [A321534](https://oeis.org/A321534) | Number of optimal placements up to square symmetry | Exactly A321532 divided by eight for every $n\ge4$ |

## Counting scores and ties

Start with the [two-page proof](any-order/AnyOrder.pdf) or the [REVTeX source](any-order/AnyOrder.tex). A pair is a repeat if an earlier pair has already supplied its direction. Adding a rook can never undo a repeat. Try increasing allowances for repeats until at least one board qualifies. Every board qualifying at that first allowance is optimal.

A separate signed sum gives a polynomial whose coefficient of $z^s$ counts all boards scoring $s$. At order four,

$$
H_4(z)=2z+10z^2+4z^3+8z^4.
$$

The highest power gives four directions and its coefficient gives eight optimal placements. The [Lean proof](any-order/AnyOrder.lean) verifies the recurrence and the exact score counts at every order. The polynomial identity has a separate written proof. Both formulas are expensive to evaluate. See [implementations and checks](any-order/README.md).

## Why divide by eight?

For $n\ge4$, every optimal placement has eight distinct images under rotations and reflections. The [three-page proof](docs/EightImages.pdf) explains how swapping two rooks rules out a symmetric optimum. The [detailed proof](PROOF.md) follows the estimates in the [Lean formalization](A321534.lean). The formalization uses compiler evaluation for finite cases.

## Computed values

The [table through order 19](order19/counts4-19.csv) includes all three counts starting at order 4. At order 19 there are **80 directions, 24 optimal placements and 3 symmetry classes**. Two [exhaustive searches](order19/README.md) establish completeness. [Lean](order19/Witnesses19.lean) checks the 24 witnesses. The [research notes](research/README.md) give bounds on growth. Convergence of the maximum divided by $n^2$ remains unresolved here.

## Reproduce the results

Use Python 3.9 or newer and Lean 4.24.0 with its bundled standard library. The first two commands need only Python. The third rebuilds the formal proofs across this repository, checks their dependencies and reruns the supporting examples. Use the full Lean distribution including CaDiCaL.

```sh
python3 any-order/rook_all.py 4 12
python3 any-order/edge_sum.py 4
python3 verify.py
```

See [VERIFICATION.md](VERIFICATION.md) for the dependency audit, C++ searches and instructions for rebuilding the papers.

## Provenance

Peter Kagey posed the A321534 conjecture in 2018. OpenAI ChatGPT (Codex) developed the argument, formalization, programs and documentation with the project owner directing the investigation. This repository presents the work for independent review. It makes no claim of priority, external peer review or OEIS approval.
