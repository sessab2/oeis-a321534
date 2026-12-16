# A placement within six queens of the limit

A hexagon of side 61 has 121 horizontal rows. A queen can capture another queen on its own row, so 121 is an upper bound. The first table in [NearFull.lean](NearFull.lean) puts **117 queens** on that board. When the side grows to 121, the same table puts 237 queens on 241 rows. The shortfall stays at four.

For every side $n\ge12$, we can leave **at most six rows empty**. If $M(n)$ is the largest number of nonattacking queens, then

$$
2n-7\le M(n)\le 2n-1.
$$

The fraction of rows we can occupy tends to one. [OEIS A309746](https://oeis.org/A309746) asks whether we can always fill every row. The bound leaves that question open.

## Why the pattern grows

Arrange the queens in twelve parallel strings. Each new queen in a string sits one step across and two steps along the other coordinate axis from its predecessor. The third coordinate is minus the sum of the first two.

Increase the side by 60. The board gains 120 horizontal rows. Each string shifts its starting point by a fixed amount and gains ten queens. Together the twelve strings supply all 120 additional queens.

There are six ways two queens can line up. In each direction, number the parallel lines they might occupy. Within a string the numbers increase by a fixed step, so they never repeat. Between strings either the ranges stay apart or the numbers have different remainders. For example, two strings can occupy overlapping ranges of horizontal rows if one uses only odd numbers and the other uses only even numbers.

Each of the 60 starting sizes from 61 through 120 has its own table. These cover all larger sizes as well. [Direct placements](Placements.lean) already reach the upper bound for sides 12 through 60.

## Verification

The [one-page proof](../../HexQueens/NearFull.pdf) prints the first table. [Strips.lean](Strips.lean) proves the checks work at every size. [NearFull.lean](NearFull.lean) checks all tables by kernel reduction and combines them with the smaller boards in the theorem `HexQueens.Strips.near_full`. The proof uses only the standard axioms `propext`, `Classical.choice` and `Quot.sound`.

Run these commands from the repository root. The last command prints all 237 pairs of coordinates for side 121.

~~~sh
python3 -B chess/verify.py HexQueens
python3 -B chess/lean/HexQueens/check_strips.py
python3 -B chess/lean/HexQueens/check_strips.py 121
~~~

The independent Python checker reads the same 60 tables, checks their endpoint inequalities and remainders, and tests the actual coordinates for sides 61 through 240.

[Hexagonal queens in Lean](README.md) · [Illustrated problem](../../../problems/A309746.md)
