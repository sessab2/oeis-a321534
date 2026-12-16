# The second-highest queen move count

For every n ≥ 6 the next distinct score below the maximum is

$$8(n-2)^2-\min(n-5,5).$$

The theorem `Border.Certified.runnerUp_all_checked` in `RunnerAll.lean` proves this statement for all such n. Its conclusion, `Border.runnerUp n`, says that some placement achieves this score, the full border achieves the maximum, and every placement different from the full border scores at most the displayed number.

## Reproduce the check

Use Lean 4.24.0 and run these commands from the directory containing the five files. No additional Lean packages or optimization tools are required.

```sh
export LEAN_PATH="$PWD"
lean -DwarningAsError=true -o BorderFull.olean BorderFull.lean
lean -DwarningAsError=true -o RunnerUp.olean RunnerUp.lean
lean -DwarningAsError=true -o RunnerOne.olean RunnerOne.lean
lean -DwarningAsError=true -o RunnerCert.olean RunnerCert.lean
lean -DwarningAsError=true RunnerAll.lean
```

The files print the axioms used. The complete result uses `propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool`, and `Lean.trustCompiler`. The last two reflect the use of native computation in the finite checks. The independent theorem for n ≥ 12 uses only the first three.

## Proof map

All names below are in namespace `Border`. The last board index N equals n − 1.

* `trial_score` counts two constructions exactly. Removing a corner queen costs n − 5 moves. Moving that queen one step diagonally inward instead costs five. `runner_attained` picks the better placement.
* `Gap.board_bound` shows that a board supported on the rim loses at least n − 5 moves per vacancy. At n ≥ 12 it also gives a loss of at least 76/36 moves per interior queen on average, allowing arbitrary holes on the rim. With at least two such queens, integrality gives a deficit of five or more.
* `Single.one_interior` covers exactly one interior queen for n ≥ 8 by choosing weights according to its location. See the opening comment of `RunnerOne.lean` for the actual weights.
* `runnerUp_large` combines these cases for n ≥ 12. The separate `runnerUp_six` follows directly from uniqueness and integrality and inherits the computer check of order six in `BorderFull.lean`.
* `Certified.score_bound` checks the argument for a board with a queen fixed on any specified interior square. `Certified.certificates` supplies a checked set of weights for every possible choice of this square at n = 7 through 11. This covers every board with at least one interior queen. The rim-only case already follows from `Gap.no_interior`.

## How the finite certificates work

Choose one occupied interior square (x,y). For each direction assign a credit to every line, in units of 1/36 of a move. The checker verifies the range and constancy of each credit, then checks the local budget at every cell (i,j). At each cell both occupation states must work, except that (x,y) is occupied by assumption. The budget is at most zero on the rim and at most 288 at interior cells. At (x,y) we require a further deduction of

$$36(\min(n-5,5)-1)+1.$$

Summing and using integrality proves the desired bound. The choice of weights may depend on (x,y). Only the verified inequalities matter.

The five strings in `RunnerAll.lean` hold 255 certificates in total. Each string fixes N and lists the interior anchors in increasing order of the zero-based index (x−1)(N−1)+(y−1). Each anchor contributes 12N+8 bytes, with each byte written as two hexadecimal digits. The eight blocks below are in order. Offsets within a block start at zero. The step gives the change in the original coordinates when moving from source toward destination.

| Direction | Step | Block size | Offset |
|---|---|---|---|
| 0 | (+1,+1) | 2N+1 | N+i−j |
| 1 | (−1,+1) | 2N+1 | i+j |
| 2 | (+1,−1) | 2N+1 | i+j |
| 3 | (−1,−1) | 2N+1 | N+i−j |
| 4 | (+1,0) | N+1 | j |
| 5 | (−1,0) | N+1 | j |
| 6 | (0,+1) | N+1 | i |
| 7 | (0,−1) | N+1 | i |

## Where the weights came from

We solved a linear program for each designated square. Give each corner diagonal three moves of credit. At every other border square distribute five moves among its three inward rays. Limit each ray to its number of interior squares. A ray of weight $w$ charges an occupied interior square at distance $d$ at most $\max(0,w+1-d)$. Minimize the largest sum of charges at any interior square after adding $\min(n-5,5)-1$ to the sum at the designated square. Rounding the credits to units of $1/36$ while preserving the totals gave the certificates here.

Anyone can check the resulting integers without solving a linear program. The [Python checker](check_credits.py) walks the lines from one end and checks all the inequalities using integer arithmetic. Run it with Python 3 and assertions enabled. The proof in [RunnerCert.lean](RunnerCert.lean) explains why the inequalities suffice, and [RunnerAll.lean](RunnerAll.lean) checks each certificate and gives the final theorem.
