# Queens on squares of one color

[Black squares](https://oeis.org/A352241) · [White squares](https://oeis.org/A352426) · [Two-page proof](../../Moves/MonoQueens.pdf) · [Proof index](../../README.md)

On an $n\times n$ board, let $m$ nonattacking queens stand on squares of one color. For either color and every side,

```math
19nm\le15n^2+5.
```

The constant **five is best possible**. Four white-square queens on a $5\times5$ board give equality. In fact $m\le\lfloor 15n/19\rfloor$ except on black squares at side 1 and white squares at side 5.

Together with an exact weight sum at side 133, this rules out the original A352241 prediction at **every side from 129 onward**. It also excludes whole progressions earlier, for instance $62,67,72,\ldots$. The exact maximum remains undetermined in general.

## Where the bound comes from

Each queen uses a row, a column and two diagonals. No two queens share any of these lines. Give every line a weight. If the four weights through each square add to at least $76n$, the total weight of all occupied lines must be at least $76nm$.

| Module | What Lean checks |
| --- | --- |
| [Weights](Weights.lean) | `point` gives the $76n$ lower bound. The weights are piecewise linear. |
| [Telescope](Telescope.lean) | Line labels at least two apart have disjoint interval interiors. The weight on each interval is bounded by the increase of a function across it. These increases telescope. |
| [MonoQueens](MonoQueens.lean) | `F_sum` and `G_sum` bound the weight in each direction. Combining all four bounds gives `weight_bound`. |
| [Board](Board.lean) | `Legal` checks square coordinates, color and attacks. `queen_bound` gives $19nm\le15n^2+28$. This implies the floor bound from side 25. `refute_by_residue` and `refute_formula` compare with A352241. |
| [Sharp](Sharp.lean) | `queen_floor_sharp` sums the weights directly at sides 1, 2, 5, 10 and 24, the only positive sizes left by the bound with 28. `exceptions` checks both examples and `queen_tight` reduces 28 to 5. A final line sum at side 133 gives `refute_129`. |

Number rows and columns from zero. For a queen at $(i,j)$, the line labels are $2i+1-n$, $2j+1-n$, $i+j+1-n$ and $i-j$. The first two lists have spacing at least two because we doubled the coordinates. Each diagonal list also has that spacing because fixing the color fixes the parity.

## Exact values

[Witnesses.lean](Witnesses.lean) checks these placements against the floor bound. Each theorem proves both existence and optimality.

| Color | Side and maximum |
| --- | --- |
| Black | 65 → 51, 73 → 57, 83 → 65, 93 → 73, 119 → 93, 129 → 101, 139 → 109 |
| White | 97 → 76, 143 → 112, 153 → 120, 163 → 128 |

To find the boards, group cells by quarter-turns (half-turns at side 65). Keep a group only if its queens can coexist. Choose groups with a binary integer program, using each row, column and diagonal at most once. Include the center for odd target counts. The search used SciPy’s MILP solver. Lean expands the groups and checks every pair directly. The upper bound covers even asymmetric boards.

## Reproduce

Run from this folder with Lean 4.24.0 and its standard library.

```sh
build=$(mktemp -d)
export LEAN_PATH="$build"
for module in Telescope Weights MonoQueens Board Sharp Witnesses
do
  lean -DwarningAsError=true -o "$build/$module.olean" "$module.lean" || exit 1
done
```

All printed axiom lists use only `propext`, `Classical.choice` and `Quot.sound`.
