# Bishop and queen mobility in Lean

Check [BorderFull.lean](BorderFull.lean) here with Lean 4.24.0, its bundled standard library and CaDiCaL.

```sh
lean -DwarningAsError=true BorderFull.lean
```

Compare the output with [full-audit.txt](full-audit.txt). The largest finite check allows the solver 180 seconds. The source has no admissions or custom axioms.

| Theorem in namespace Border | Verified claim | Scope |
|---|---|---|
| `bishops` | The filled border uniquely maximizes the number of bishop moves at $4(n-2)^2$. | All $n\ge 6$ |
| `queens` | The filled border uniquely maximizes the number of queen moves at $8(n-2)^2$. | All $n\ge 7$ by geometric proof alone |
| `A275815` | The same exact queen bound and unique maximizing board, including the exceptional finite case. | All $n\ge 6$ |
| `A278212` | Both maxima exist and the bishop maximum is the floor of half the queen maximum. | All $n\ge 1$ |

A board assigns an occupancy bit to each coordinate pair. Only $0,\ldots,N$ matter on either axis, where $N=n-1$. At an empty destination, `score` counts one move per ray containing a piece. Only the nearest piece can reach the square.

## Geometric proof

[The paper](../../Moves/Border.pdf) bounds moves line by line. Lean splits the same calculation across individual squares.

1. **Distribute credit.** Count in units of $1/36$ of a move. Start each line with credit at each end. Separate weights for queens and bishops ensure a strict loss at every empty border square.
2. **Preserve the total.** Moving inward, each empty square consumes up to 36 units. The first piece clears any balance. The function `pot` tracks the balance. Each `adjusted` contribution equals 36 times the incoming count plus the previous balance minus the current one. The final balance vanishes, so the differences telescope (`grid_accounting`).
3. **Bound one square.** Sum `adjusted_le` across four or eight directions to get `budget`. Reflections and swapping axes reduce the check to $0\le i\le j\le N/2$. Empty border squares lose credit by `rim_empty` and occupied interior squares by `B_small` or `Q_cost`. For queens, `Q_finite` checks the corner triangle by kernel reduction and `Q_stable` extends those estimates to larger boards.
4. **Identify equality.** The budget allows at most four or eight moves per interior square and zero on the border. Any deviation from the filled border loses credit. The lemma `score_border` proves attainment.

Both geometric proofs use only `propext`, `Classical.choice` and `Quot.sound`.

## Small orders

Through side six, nine bits suffice because $8\cdot36=288<512$ (`score_range`). The lemma `lift_small` transfers comparisons back to integers.

Explicit boards attain the bounds for sides 1–5. The tactic `bv_decide` verifies upper bounds over all occupancy bits. At side six, `six_search` limits every board except the filled border to 127 queen moves. The filled border scores 128.

These SAT certificate checks use compiled evaluation (`Lean.ofReduceBool` and `Lean.trustCompiler`). They run independently of the C++ searches.

This AI-assisted proof is for independent review. It formalizes [A278212](https://oeis.org/A278212) and [A275815](https://oeis.org/A275815). See the [separate runner-up results](RunnerUp.md) for the second-highest score at every order from six onward.
