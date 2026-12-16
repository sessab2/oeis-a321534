# How much of the board can a knight cover?

Join the centers of successive squares with straight lines. A knight may never revisit a square or cross its trail. Let $a(n)$ be the most moves it can make on an $n\times n$ board, as in [OEIS A003192](https://oeis.org/A003192).

**A longest path visits a fraction of the board that tends to 100%.** It still misses linearly many squares. For $n\ge7$,

$$
n^2-11n+29 \ \le\ a(n)\ \le\ (n-2)^2+4\left\lfloor\frac{n-1}{2}\right\rfloor+1.
$$

Lean verifies the [lower](Dense.lean) and [upper](Upper.lean) bounds for every $n\ge7$. They leave the exact maximum open.

## Sweep along the diagonals

![A single diagonal zigzag, three zigzags joined along the edges, and a 55-move path on a board of side 13.](../../../problems/figures/DiagonalSweeps.svg)

Set aside two rows or columns on each edge for turning. Inside the white square, repeat two jumps. Go **one left and two up**, then **two right and one down**. Together they move the knight one square up and one to the right. A sweep can start with either jump. Trace every other sweep backward and connect neighboring ends with two orange jumps.

The 55-move example shows how to join the sweeps. Longer paths are known on this board.

### Where each sweep begins and ends

Number the coordinates from zero with the origin at the bottom left. Let $M=n-3$ and $L=n-5$. The white square runs from 2 to $M$ in both directions. Use each even $d$ from $-L$ to $L-3$ in increasing order. Sweep $d$ alternates between the lines $y-x=d$ and $y-x=d+3$.

| Label | Lower end | Upper end | Moves |
| --- | --- | --- | ---: |
| $d\le -4$ | $(2-d,2)$ | $(M,M+d)$ | $2(L+d)$ |
| $d=-2$ | $(2,3)$ | $(M,M-2)$ | $2L-3$ |
| $d\ge0$ | $(2,5+d)$ | $(M-3-d,M)$ | $2(L-3-d)$ |

From the lower end, take the first jump when $x+y$ is even and the second when it is odd. Each adds one to $x+y$, so subtracting the endpoint sums gives the move count. Every two moves add $(1,1)$. Checking the first and last points on each line therefore keeps the whole sweep inside the white square. The shortest sweep is a single square.

### Why the joins work

Walk forward if $d$ is divisible by four and backward otherwise. Join a forward sweep to the next at their upper ends, a backward sweep at their lower ends. The table puts each pair of ends two squares apart on one side. Even at the transitions, $-4$ joins $-2$ on the right and $-2$ joins 0 on the left when those labels occur. From the midpoint between the ends go two squares outward. This orange turn is a knight move from either end.

The sweeps use disjoint pairs of lines, so no square repeats. Between $x+y=t$ and $x+y=t+1$, the parity of $t$ fixes the jump toward the larger sum. These segments are parallel and start at different points. Turns stay outside the white square except at their ends. They occupy disjoint intervals along each side and separate margins on different sides.

### Count the moves

There are $L-1$ sweeps. Apart from the middle one, their lengths are exactly $0,2,4,\ldots,2(L-3)$. Indeed, halving the first and last rows of the table gives alternate integers of opposite parity. Adding the middle sweep and the $L-2$ turns gives

$$
(L-3)(L-2)+(2L-3)+2(L-2)=L^2-L-1=n^2-11n+29.
$$

For $L=2$ the middle sweep stands alone. At side 100 the formula gives **8,929 moves**.

## Why the boundary forces gaps

At a top-row square other than a path endpoint, both jumps point inward when viewed from that square. If it lies in column $x$, the jumps meet the line through the second row at two distinct positions among

$$
x-2,\quad x-\tfrac12,\quad x+\tfrac12,\quad x+2.
$$

The interval between them contains a unit interval centered at an integer. Choose center $x-1$ if both go left, $x+1$ if both go right, and $x$ otherwise.

Intervals from different visits cannot overlap in their interiors. Such an overlap would reverse the left-to-right order of two jumps between the first and second rows, forcing a crossing. Two selected unit intervals cannot even touch, since a meeting at a half-integer would be in the middle of two jumps.

The centers lie at least two apart in columns $1,\ldots,n-2$. This allows at most $\lfloor(n-1)/2\rfloor$ such visits per side. Add the four allowances, $(n-2)^2$ interior squares and up to two endpoints. Double counting can only increase this upper bound. Subtract one to convert visits to moves.

## Scope and checks

G. P. Jelliss’s [Non-Intersecting Paths](https://mayhematics.com/t/2n.htm) describes earlier diagonal zigzags and constructions missing only linearly many squares, including work by Robin Merson. We chose this formula for ease of verification and claim neither priority nor the best known bound.

Run `python3 -B chess/verify.py Uncrossed` from the repository root. In [Dense.lean](Dense.lean), **Uncrossed.Dense.lower_bound** uses the same [path definition](Uncrossed.lean) as the [horizontal sweeps](README.md). In [Upper.lean](Upper.lean), **Uncrossed.Rim.upper_bound** applies to every path satisfying that definition. Neither the [lower](dense-audit.txt) nor the [upper](upper-audit.txt) axiom report uses compiler evaluation. The [figure generator](../../../problems/generate_dense.py) independently checks the paths using integer determinants.

[Illustrated problem](../../../problems/A003192.md) · [All problems](../../../README.md)
