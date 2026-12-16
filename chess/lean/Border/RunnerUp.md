# Runner-up score checks

Use Lean 4.24.0 with this directory on the import path. Compile the maximum proof first.

```sh
export LEAN_PATH="$PWD"
lean -DwarningAsError=true -o BorderFull.olean BorderFull.lean
lean -DwarningAsError=true -o RunnerUp.olean RunnerUp.lean
```

In namespace `Border`, `trial_score` counts both proposed constructions exactly and `runner_attained` proves that every order n ≥ 6 realizes the claimed score. The board index N equals n − 1.

The upper bound is partial. `Gap.board_bound` proves two estimates. A board supported on the rim loses at least n − 5 moves per vacancy. For n ≥ 12, every interior queen costs at least 76/36 moves on average, even allowing arbitrary vacancies. Thus `Gap.no_interior` and `Gap.many_interior` settle the upper bound when there are zero or at least two interior queens at these orders. The latter estimate uses different line weights from the paper. The remaining cases require separate arguments. The order-six gap follows immediately from `A275815` and integrality.

The file prints the axioms of the four main results. No external solver is required for these estimates.
