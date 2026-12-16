# Bishop and queen mobility in Lean

[BorderFull.lean](BorderFull.lean) is a standalone file for Lean 4.24.0. It imports only Std and Std.Tactic.BVDecide from the bundled distribution. To check the whole file from this directory, use a standard Lean installation that includes CaDiCaL and run

```sh
lean -DwarningAsError=true BorderFull.lean
```

Compare the axiom listings with [full-audit.txt](full-audit.txt). The finite calculations take substantially longer than the geometric proofs. The solver timeout in the source is 180 seconds for the largest case. The source contains no admissions or bespoke axioms.

| Theorem in namespace Border | Verified claim | Scope |
|---|---|---|
| `bishops` | The filled border uniquely maximizes the number of bishop moves at $4(n-2)^2$. | All $n\ge 6$ |
| `queens` | The filled border uniquely maximizes the number of queen moves at $8(n-2)^2$. | All $n\ge 7$ by geometric proof alone |
| `A275815` | The same exact queen bound and unique maximizing board, including the exceptional finite case. | All $n\ge 6$ |
| `A278212` | Both maxima exist and the bishop maximum is the floor of half the queen maximum. | All $n\ge 1$ |

An order $n$ board is a Boolean function of two nonnegative integer coordinates. Only coordinates from $0$ to $N=n-1$ are used. The predicate `isBorder` compares functions on that square. Occupancy outside the board is irrelevant. The definition `score` counts moves at an empty destination by approach direction. A ray allows exactly one incoming move when it contains a friendly piece. Its nearest piece can move there and blocks every more distant piece.

## Geometric proof

The formal proof uses the same counting principle as the written line estimates in [Border.pdf](../../Moves/Border.pdf), with two changes that facilitate local verification.

* Multiply all scores by 36. Each line carries credit from each end into the board. The credit is slightly increased at selected lengths, so every vacant border square forces a strict inequality. Separate weights prove the analogous bishop result.
* The function `pot` records remaining credit. Each empty square uses up to 36 units before the first piece. The first piece sets the rest to zero. Each oriented contribution in `adjusted` equals 36 times the ordinary incoming count plus the preceding potential minus the current one. Terminal potential is zero and the changes telescope. The sum is proved unchanged in `grid_accounting`.

At a square, `adjusted_le` gives a bound independent of the other squares. The eight estimates, or four for bishops, add up to `budget`. By reflections and interchange of axes, it suffices to check the triangle with $0\le i\le j\le N/2$. The strict inequalities are `rim_empty` on vacant border cells and `B_small`, `Q_cost` on occupied interior cells. For queens, `Q_finite` checks the small corner triangle by kernel reduction and `Q_stable` covers the same distances on all larger boards. The remaining estimates are uniform in the board size.

Thus at most 4 or 8 moves are credited per interior square and none on the border, with strict total loss for every deviation from the filled border. The lemma `score_border` proves attainment independently. The two geometric proofs use only `propext`, `Classical.choice` and `Quot.sound`.

## Small orders

The finite part uses the same board and score definitions. A 9-bit comparison is enough because even eight moves into every square give at most $8\cdot 36=288<512$. The lemma `score_range` proves this bound, and `lift_small` transfers the bit-vector comparisons back to integers.

The file checks explicit lower-bound boards at side lengths 1–5. For upper bounds the `bv_decide` tactic checks all assignments to the occupancy bits. At side 6 the theorem `six_search` requires a score of at most 127 unless the board is precisely the filled border, which attains 128. The finite proofs additionally depend on `Lean.ofReduceBool` and `Lean.trustCompiler` because Lean uses compiled evaluation to check the SAT certificates. These checks are independent of the companion C++ searches.

This AI-assisted proof is for independent review. It formalizes [A278212](https://oeis.org/A278212) and [A275815](https://oeis.org/A275815). See the [separate runner-up results](RunnerUp.md) for the second-highest score at every order from six onward.
