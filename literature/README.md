# Earlier work on chessboard problems

[Research scoreboard](../SCOREBOARD.md) · [Illustrated index](../README.md) · Reviewed 16 December 2026

A record can hide three different questions. Can a knight jump 61 times on a 10 × 10 board? Can it jump 62 times? How many paths tie at 61? We found earlier answers to the first two. The [third](knight.md) is a possible contribution.

| Review | What to look for |
| --- | --- |
| [Rook directions](directions.md) | Why a reported counterexample counts different objects, and which exact values were public |
| [Rook, bishop and queen moves](moves.md) | The difference between a winning example, a proof of the maximum and a list of all winners |
| [Uncrossed knight paths](knight.md) | The history of the 61-move route and what older constructions imply for large boards |
| [Short knight tours](tours.md) | A link to each of the nine earlier Lean proofs and a separate result for arbitrary lengths |
| [Kings and semi-bishops](kings.md) | A theorem about planting trees, estimates for random matchings and a known cycle identity |
| [Hexagonal queens](hexagons.md) | Which results use the same board boundary, attack directions and symmetry rules |

## How to read the evidence

We searched by sequence number, problem description, formula and distinctive counts. We followed references in OEIS and checked related papers, preprints, puzzle archives, author pages, computation logs and public proof repositories, including [math0](https://github.com/Foundation-0/math0) and [Open Math Agents](https://github.com/lefttosolve2/open-math-agents). We checked the definitions and ranges of the claims. For example, a result for ordinary slopes can fail for OEIS directions. A proof for a single board size can leave the general case untouched.

The review compares the results in [this snapshot](https://github.com/sessab2/oeis-a321534/tree/4fb9116b9fee8899fbb781aa9c5e7ab5afc4b2b4) with earlier public evidence. An entry can still say “conjecture” after a proof appears elsewhere. We credit an earlier proof even if the entry has yet to cite it. For a numerical extension we compare with the largest exact result we found, including results outside OEIS.

This was an AI-assisted literature search. It cannot exclude unindexed papers, private computations, inaccessible archives or work described under other names. The source links document what we located. We did not rerun every external program or audit every earlier proof. Here “open” means unresolved in this project and in the sources we found.

Corrections are welcome. Please give the result, a dated source and the relevant page, theorem or computation in a [GitHub issue](https://github.com/sessab2/oeis-a321534/issues).
