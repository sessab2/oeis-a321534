# Checking the nine tour identities

[Illustrated proof](../../Tours/README.md) · [Earlier results](../../../literature/tours.md)

Use Lean 4.24.0 and Python 3.9 or newer from the repository root.

~~~sh
python3 -B chess/verify.py Tours
python3 -B chess/lean/Tours/check_counts.py
~~~

The first command rebuilds the five modules in a temporary directory, rejects warnings and compares the axiom reports with the saved versions. The second independently generates all moves, enumerates paths by depth-first search and compares the initial terms, quadratics and numerators with Lean.

## Where each fact is proved

| Module | Result |
| --- | --- |
| [Walks.lean](Walks.lean) | `Walks.count_exact` enumerates every legal ordered path exactly once for any move list without duplicates. Storing the latest square first makes each extension a single list operation. |
| [Polynomial.lean](Polynomial.lean) | The span formula becomes quadratic. `Knight.GF` compares coefficients after multiplying by $(1-X)^3$, starting at degree zero and treating negative indices as zero. |
| [Counts.lean](Counts.lean) | `Walks.A187173` and the other eight numbered theorems prove the piecewise formulas for every board size. Coordinates increase rightward and downward. |
| [Series.lean](Series.lean) | `every_row`, `every_recurrence` and `every_series` cover arbitrary lengths. The `gf187173`–`gf187177` and `gf187851`–`gf187854` theorems give the nine numerators in ascending degree. |
| [Sharp.lean](Sharp.lean) | For either piece and $k\ge2$ moves, the quadratic starts exactly at side $2k$. The numerator has degree $2k+2$ and negative last coefficient. The [paper](../../Tours/Tours.pdf) evaluates that coefficient by hand. |

## Trust and evaluation

The general theorems use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. Three enumerations use `native_decide` and also trust Lean’s compiler. These are A187852, A187853 and A187854.

The largest enumeration sums 706,880 paths with a verified running total to avoid exhausting the stack. To evaluate a single term, use the closed formula, for example `#eval Walks.f187854 10`.

[Count audit](counts-axioms.txt) · [Series audit](series-audit.txt) · [Cutoff audit](sharp-audit.txt)

AI-assisted work for independent review. No priority or external acceptance is claimed.
