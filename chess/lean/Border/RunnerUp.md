# The second-highest queen move count

For $n\ge6$, the best score outside the filled border is

$$8(n-2)^2-\min(n-5,5).$$

In [RunnerAll.lean](RunnerAll.lean), `Border.Certified.runnerUp_all_checked` proves `Border.runnerUp n`. The filled border wins, every other placement satisfies the displayed bound, and one attains it.

## Reproduce the check

Run Lean 4.24.0 in this directory. Its bundled tools suffice.

```sh
export LEAN_PATH="$PWD"
lean -DwarningAsError=true -o BorderFull.olean BorderFull.lean
lean -DwarningAsError=true -o RunnerUp.olean RunnerUp.lean
lean -DwarningAsError=true -o RunnerOne.olean RunnerOne.lean
lean -DwarningAsError=true -o RunnerCert.olean RunnerCert.lean
lean -DwarningAsError=true RunnerAll.lean
```

The files print the axioms used. The complete result uses `propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool`, and `Lean.trustCompiler`. Only the finite checks need the last two for native computation. The theorem for $n\ge12$ uses the first three.

## Proof map

Names below are in `Border`. The last board index is $N=n-1$.

* **Attainment.** Removing a corner queen costs $n-5$ moves. Moving it one step diagonally inward costs five (`trial_score`). The lemma `runner_attained` takes the better score.
* **No interior queens.** Each border vacancy costs at least $n-5$ moves (`Gap.board_bound`).
* **One interior queen.** For $n\ge8$, `Single.one_interior` chooses weights by location. [RunnerOne.lean](RunnerOne.lean) lists them.
* **Two or more.** For $n\ge12$, `Gap.board_bound` gives an average loss of at least $76/36$ moves per interior queen, even with border holes. Twice that exceeds four, so the integer loss is at least five. The theorem `runnerUp_large` combines the cases.
* **Small boards.** For $n=6$, uniqueness and integrality suffice (`runnerUp_six`). For $7\le n\le11$, `Certified.certificates` supplies weights for every possible occupied interior square. The lemma `Certified.score_bound` converts these into a bound for any board containing that queen. The remaining boards satisfy `Gap.no_interior`.

## How the finite certificates work

Fix one interior queen at $(x,y)$. Each oriented line gets a credit in units of $1/36$ of a move. The checker verifies that each credit stays constant along its line and within range. It tests both occupancy states at each square except $(x,y)$, which must be occupied.

The budget allows zero on the rim and 288 per interior square. At $(x,y)$ deduct another

$$36(\min(n-5,5)-1)+1.$$

That extra unit makes the total loss strictly greater than $\min(n-5,5)-1$ moves. Since scores are integers, the full gap follows.

The five strings in `RunnerAll.lean` encode 255 certificates, one per fixed interior queen. Each string fixes $N$ and lists squares in order of $(x-1)(N-1)+(y-1)$. Each square contributes $12N+8$ bytes, two hex digits each. Offsets start at zero in each block. Steps point from source to destination.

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

Run [check_credits.py](check_credits.py) with Python 3 and assertions enabled to check the integers independently. No optimizer is needed. [RunnerCert.lean](RunnerCert.lean) proves why the inequalities suffice. [RunnerAll.lean](RunnerAll.lean) checks each certificate and combines the results.
