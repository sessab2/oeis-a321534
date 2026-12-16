# Uncrossed knight paths in Lean

[OEIS A003192](https://oeis.org/A003192) asks how many **moves** a knight can make on an $n\times n$ board without revisiting a square or crossing its trail.

| Question | Proof |
| --- | --- |
| Can a knight make 61 moves on a 10 × 10 board? | [Lean witness](Ten.lean) and [separate exhaustive proof of maximality](../../Uncrossed/README.md) |
| How much of a large board can it visit? | [Diagonal sweeps and a boundary argument](Dense.md) give upper and lower bounds. |
| Is there an easier construction to try by hand? | The horizontal sweeps below give 100 moves on a 15 × 15 board. |

From the repository root run `python3 -B chess/verify.py Uncrossed` to rebuild all four modules. The [10 × 10 upper bound](../../Uncrossed/ten.cpp) is checked separately in C++.

## Horizontal sweeps

![Four pairs of zigzags on a 15 by 15 board.](../../../problems/figures/A003192.svg)

Each pair of zigzags takes $2w$ moves across the board and five around the turns. For even $w\ge0$ and integer $k\ge0$, the $k$ pairs fit a rectangle of width $w+5$ and height $3k+3$. The picture uses $w=10$ and $k=4$, giving $4(20+5)=100$ moves. On a square of side $n\ge5$, take

$$
w=2\left\lfloor\frac{n-5}2\right\rfloor,
\qquad k=\left\lfloor\frac{n-3}3\right\rfloor.
$$

The ratio $k(2w+5)/n^2$ tends to $2/3$. The [diagonal construction](Dense.md) improves this to 1. For $n=9$, OEIS credits Don Knuth with confirming the exact maximum of 47 in 2010.

### Construction

Number rows and columns from zero. For each $t=0,\ldots,k-1$, set $h=3t$ and trace one pair.

1. Travel right along $(2+i,h+2+2(i\bmod 2))$ for $i=0,\ldots,w$.
2. Visit $(w+3,h)$ and $(w+4,h+2)$.
3. Travel left along $(2+i,h+3+2(i\bmod 2))$ for $i=w,\ldots,0$.
4. Visit $(0,h+4)$ and then $(2,h+5)$. This last point starts the next pair of sweeps.

Even $w$ puts both right endpoints at the lower height of their zigzags. In each interior column the sweeps are vertical translates of one segment. Turns use two extra columns on either side. Right turns occupy strips of height three, left turns strips of height two. Strips on the same side have disjoint interiors.

## What Lean checks

In [Uncrossed.lean](Uncrossed.lean), `Uncrossed.construction` fits this path inside any square containing the rectangle. `Uncrossed.bound` covers every positive side, using zero moves on small boards. The limit above follows separately by arithmetic.

`Path` checks board bounds, distinct squares and legal jumps. To test crossings, split each jump at vertical grid lines and double all heights. Pieces in the same unit column must keep their weak vertical order at both ends and hence throughout the column.

A crossing on a grid line would have to be a shared midpoint of two jumps spanning two columns. Such a midpoint has odd doubled height. `Path.order` requires pieces starting there to end at equal heights, ruling out a crossing. Distinct vertices prevent repeated segments, and no knight jump passes through another square center.

## Check just the horizontal sweeps

Use Lean 4.24.0 and its bundled standard library.

```sh
lean -DwarningAsError=true Uncrossed.lean
```

The two axiom reports should list only `propext`, `Classical.choice` and `Quot.sound`. No native evaluation or additional packages are required.
