# Earlier work on chessboard problems

[Research scoreboard](../SCOREBOARD.md) · [Illustrated index](../README.md) · Reviewed 16 December 2026

On a 10 × 10 board, can a knight make 61 uncrossed moves? Can it make 62? How many routes tie at 61? We found earlier answers to the first two questions. The [third](knight.md) is a possible contribution.

| Review | What to look for |
| --- | --- |
| [Rook directions](directions.md) | Why a reported counterexample counts different objects, and which exact values were public |
| [Rook, bishop and queen moves](moves.md) | The difference between a winning example, a proof of the maximum and a list of all winners |
| [Uncrossed knight paths](knight.md) | The history of the 61-move route and what older constructions imply for large boards |
| [Short knight tours](tours.md) | A link to each of the nine earlier Lean proofs and a separate result for arbitrary lengths |
| [Kings and semi-bishops](kings.md) | A theorem about planting trees, estimates for random matchings and a known cycle identity |
| [Hexagonal queens](hexagons.md) | Which results use the same board boundary, attack directions and symmetry rules |

## How to read the evidence

We searched by sequence number, description, formula and distinctive counts. We followed OEIS references into papers, preprints, puzzle archives, author pages, computation logs and proof repositories including [math0](https://github.com/Foundation-0/math0) and [Open Math Agents](https://github.com/lefttosolve2/open-math-agents). We checked definitions and ranges. Ordinary slopes and OEIS directions, for example, give different counts.

We compared [the original collection](https://github.com/sessab2/oeis-a321534/tree/4fb9116b9fee8899fbb781aa9c5e7ab5afc4b2b4) with the earliest proofs and largest exact counts we found, including work outside OEIS. We extended the [review of rooks and queens](moves.md) to cover fixed rook counts, second place for queens and queens confined to one color. We credit a prior proof even when OEIS still calls the result a conjecture.

This AI-assisted review may miss private, inaccessible or unindexed work, especially under other names. We did not audit every proof or rerun every program. “Open” means unresolved here and in the sources we found.

For corrections, please [open an issue](https://github.com/sessab2/oeis-a321534/issues) with a dated source and the relevant page, theorem or computation.
