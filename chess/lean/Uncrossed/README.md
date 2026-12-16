# Uncrossed knight paths in Lean

[OEIS A003192](https://oeis.org/A003192) counts the maximum number of **moves** by a knight on an $n$ by $n$ board without revisiting a square or crossing its own trail.

| Question | Proof |
| --- | --- |
| Can a knight make 61 moves on a 10 × 10 board? | [Lean witness](Ten.lean) and [separate exhaustive proof of maximality](../../Uncrossed/README.md) |
| How much of a large board can it visit? | [Diagonal sweeps and a boundary argument](Dense.md) give upper and lower bounds. |
| Is there an easier construction to try by hand? | The horizontal sweeps below give 100 moves on a 15 × 15 board. |

From the repository root run `python3 -B chess/verify.py Uncrossed` to rebuild all four modules. The [10 × 10 upper bound](../../Uncrossed/ten.cpp) is checked separately in C++.

## Horizontal sweeps

![Four pairs of zigzags on a 15 by 15 board.](../../../problems/figures/A003192.svg)

For any even $w\ge0$ and integer $k\ge0$, a board of width $w+5$ and height $3k+3$ admits a path of $k(2w+5)$ moves. On a square board with $n\ge5$, take

$$
w=2\left\lfloor\frac{n-5}2\right\rfloor,
\qquad k=\left\lfloor\frac{n-3}3\right\rfloor.
$$

Thus the constructed number of moves divided by $n^2$ tends to $2/3$. This limit describes the construction. The theorem gives a lower bound and makes no claim of optimality or priority. The order-nine conjecture is historical. OEIS credits Don Knuth with confirming the value 47 in 2010.

### Construction

Number rows and columns from zero. For $t=0,\ldots,k-1$, set $h=3t$. Follow the points in the order given below.

1. Travel right along $(2+i,h+2+2(i\bmod 2))$ for $i=0,\ldots,w$.
2. Visit $(w+3,h)$ and $(w+4,h+2)$.
3. Travel left along $(2+i,h+3+2(i\bmod 2))$ for $i=w,\ldots,0$.
4. Visit $(0,h+4)$ and then $(2,h+5)$. This last point starts the next pair of sweeps.

Each pair contains $2w$ moves along the sweeps and five turning moves. Even $w$ places both right endpoints at the lower height of their zigzags. In a fixed interior column every sweep is a vertical translate of the same segment. Turns stay in the two outside columns at each end. The right turns lie in strips of height three, touching the next strip only at its boundary, and the left turns lie in strips of height two. No two strips on the same side have overlapping interiors.

## What Lean checks

[Uncrossed.lean](Uncrossed.lean) defines a path as a function of the move index. The theorem `Uncrossed.construction` proves the construction fits any square containing the stated rectangle. The theorem `Uncrossed.bound` specializes it to every positive side, with the zero-move path for small boards. Lean checks the finite bound. The elementary limiting calculation above is separate.

The predicate `Path` requires distinct vertices, board bounds, knight moves and the following exact test for crossing. Split every segment at vertical grid lines and double all heights. Each piece runs across a unit column. Two pieces in that column must have the same weak vertical order at both ends. Linear interpolation preserves that order. A crossing exactly on a grid line would have to occur at a shared midpoint of two long moves. Such midpoints have odd doubled height. The last clause of `Path.order` requires pieces starting there to have equal ending heights, excluding a crossing. Distinct vertices prevent repeated segments, and a knight segment has no lattice point in its interior.

## Check just the horizontal sweeps

Use Lean 4.24.0 and its bundled standard library.

```sh
lean -DwarningAsError=true Uncrossed.lean
```

The two axiom reports should list only `propext`, `Classical.choice` and `Quot.sound`. No native evaluation or additional packages are required.
