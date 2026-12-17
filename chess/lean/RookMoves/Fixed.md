# Exactly k rooks in Lean

[Illustrated example](../../../problems/A278215.md) · [Three-page proof](../../Moves/FixedRooks.pdf) · [REVTeX](../../Moves/FixedRooks.tex) · [OEIS A278215](https://oeis.org/A278215)

[Fixed.lean](Fixed.lean) defines the formula as `value n k`. Its final theorem `RookMoves.Fixed.oeis_A278215` says that for every positive side $n$ and every $0\le k\le n^2$,

1. every board with $k$ rooks scores at most the formula, and
2. some board with exactly $k$ rooks attains it.

A board assigns true or false to each square. Rooks may block one another. [RooksComplete.lean](RooksComplete.lean) relates a move to its destination and nearest source along a line. [RookSmall.lean](RookSmall.lean) gives the one-square board its score of zero.

## Reading the proof

The short paper counts endpoints. Lean keeps the same accounts by measuring how far each rook lies inside a strip of width $d$ at either edge.

| Step | Lean modules |
| --- | --- |
| Bound the score at any depth $d$. | [FixedBound](FixedBound.lean) proves the inequality for each line, then sums over both axes. |
| Choose $d$ and resolve the extra move. | [FixedMax](FixedMax.lean) compares three depths. A rook alone on its row would also have to be alone on its column in the forbidden equality case. |
| Place very few or very many rooks. | [FixedEdges](FixedEdges.lean) uses one diagonal or a full border. |
| Count rooks and empty ends. | [FixedLines](FixedLines.lean) computes the score from the first and last rook in each line. [FixedTotals](FixedTotals.lean) adds the contributions from the four corners. |
| Build a winner. | [FixedCorners](FixedCorners.lean) and [FixedBalanced](FixedBalanced.lean) choose four nearly equal corner sizes. [FixedSplit](FixedSplit.lean) handles the overlap. [FixedBonus](FixedBonus.lean) adds the rook that saves one move. |
| Combine every range, including $k=n+1$. | [Fixed](Fixed.lean) proves the formula and attainment. The [axiom report](checks/fixed-theorem-axioms.txt) lists only `propext`, `Classical.choice` and `Quot.sound`. |

## Reproduce

Use Python 3.9 or later and Lean 4.24.0 from the repository root. The Lean proof uses only the bundled standard library.

```sh
python3 -B chess/verify.py RookMoves
python3 -B chess/Moves/fixed_rooks.py
python3 -B chess/Moves/fixed_rooks.py --table 16
```

The second command tries every subset through side 4 and scores constructed boards by tracing moves. The third prints [Sievers’s 1,512 published values](https://oeis.org/A278215/b278215.txt) in the same order. The table through side 16 has SHA-256 digest `3d2c874e1e9d99dae699afc6adac68a48703ed17c459cce4567e58fdbdb31b1f` with one space between index and value and an LF after each line.

To inspect the actual rooks, use the independent [Python implementation](../../Moves/fixed_rooks.py).

```python
from chess.Moves.fixed_rooks import maximum, moves, placement

board = placement(6, 14)
assert len(board) == 14
assert moves(6, board) == maximum(6, 14) == 73
```
