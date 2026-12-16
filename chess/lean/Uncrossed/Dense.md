# How much of the board can a knight cover?

Draw a straight line for each knight move. The knight may never revisit a square or cross its trail. Write $a(n)$ for the greatest possible number of moves on an $n\times n$ board, as in [OEIS A003192](https://oeis.org/A003192).

**The fraction of squares a best path visits tends to 100%.** The number of missed squares still grows at least linearly. In fact, for $n\ge7$,

$$
n^2-11n+29 \ \le\ a(n)\ \le\ (n-2)^2+4\left\lfloor\frac{n-1}{2}\right\rfloor+1.
$$

Lean verifies both the [lower bound](Dense.lean) and the [upper bound](Upper.lean) at every such board size. The exact general maximum remains open here.

## Sweep along the diagonals

![A single diagonal zigzag, three zigzags joined along the edges, and a 55-move path on a board of side 13.](../../../problems/figures/DiagonalSweeps.svg)

Set aside two rows or columns on each edge for turning. Inside the white square, repeat two jumps. Go **one left and two up**, then **two right and one down**. Together they move the knight one square up and one to the right. A sweep can start with either jump. Trace every other sweep backward and connect neighboring ends with two orange jumps.

The picture demonstrates the rule on a small board. Much longer paths are known there. The point of the construction is that its cost in missed squares grows only linearly.

### Where each sweep begins and ends

Number the coordinates from zero with the origin at the bottom left. Let $M=n-3$ and $L=n-5$. The white square runs from 2 to $M$ in both directions. Use each even $d$ from $-L$ to $L-3$ in increasing order. Sweep $d$ alternates between the lines $y-x=d$ and $y-x=d+3$.

| Label | Lower end | Upper end | Moves |
| --- | --- | --- | ---: |
| $d\le -4$ | $(2-d,2)$ | $(M,M+d)$ | $2(L+d)$ |
| $d=-2$ | $(2,3)$ | $(M,M-2)$ | $2L-3$ |
| $d\ge0$ | $(2,5+d)$ | $(M-3-d,M)$ | $2(L-3-d)$ |

Starting at the lower end, take the first jump when $x+y$ is even and the second when it is odd. Each increases $x+y$ by one. The endpoints lie on the indicated lines and their sums differ by the stated move count. Every two moves translate a point by $(1,1)$, so checking the first and last points on each of the two lines suffices to check the entire sweep stays inside the white square. The shortest sweep consists of one square.

### Why the joins work

Walk forward when $d$ is divisible by four and backward otherwise. A forward sweep joins the next at their upper ends, a backward sweep at their lower ends. Each pair of ends lies on the same side, two squares apart. At the transitions, $d=-4$ joins $-2$ on the right, and $-2$ joins 0 on the left whenever these labels occur. From the midpoint between the two ends, go two squares straight outward to locate the orange turn. Each end is a knight move from that turn.

No two sweeps share a square, since their pairs of line labels are disjoint. To see why their interiors cannot cross, look between any two successive diagonals $x+y=t$ and $x+y=t+1$. Every segment there runs in the same direction when followed toward the larger sum. These parallel segments start at different points. The turns stay outside the white square except at their ends. Turns along the same side use disjoint intervals of that side, and turns on different sides lie in separate margins.

### Count the moves

There are $L-1$ sweeps. Apart from the middle one, their lengths are exactly $0,2,4,\ldots,2(L-3)$. Indeed, halving the first and last rows of the table gives alternate integers of opposite parity. Adding the middle sweep and the $L-2$ turns gives

$$
(L-3)(L-2)+(2L-3)+2(L-2)=L^2-L-1=n^2-11n+29.
$$

For $L=2$ the middle sweep stands alone. At side 100 the formula gives **8,929 moves**.

## Why the boundary forces gaps

Consider a visit to the top row other than the start or finish of the path. Both incident jumps must head inward when viewed from this square. Draw a line through the centers of the second row. The two jumps from column $x$ meet that line at two distinct positions among

$$
x-2,\quad x-\tfrac12,\quad x+\tfrac12,\quad x+2.
$$

The interval between them contains a unit interval centered at an integer. Choose center $x-1$ if both go left, $x+1$ if both go right, and $x$ otherwise.

Intervals from different visits cannot overlap in their interiors. Such an overlap would reverse the left-to-right order of two jumps between the first and second rows, forcing a crossing. Two selected unit intervals cannot even touch, since a meeting at a half-integer would be in the middle of two jumps.

The centers therefore differ by at least two and lie in columns $1,\ldots,n-2$. There are at most $\lfloor(n-1)/2\rfloor$ such visits on each side. Count these four allowances, all $(n-2)^2$ interior squares and the two possible path endpoints. This may count some squares twice, which is harmless for an upper bound. Subtract one to convert visits to moves.

## Scope and checks

Diagonal zigzags and earlier constructions with only linearly many missed squares are described in G. P. Jelliss’s [Non-Intersecting Paths](https://mayhematics.com/t/2n.htm), including work by Robin Merson. The construction here gives a simple formula suited to formal checking. We make no claim of priority or of the best known lower bound.

Run `python3 -B chess/verify.py Uncrossed` from the repository root. In [Dense.lean](Dense.lean), **Uncrossed.Dense.lower_bound** uses the same [path definition](Uncrossed.lean) as the [horizontal sweeps](README.md). In [Upper.lean](Upper.lean), **Uncrossed.Rim.upper_bound** applies to every path satisfying that definition. Neither the [lower](dense-audit.txt) nor the [upper](upper-audit.txt) axiom report uses compiler evaluation. The [figure generator](../../../problems/generate_dense.py) independently checks the paths using integer determinants.

[Illustrated problem](../../../problems/A003192.md) · [All problems](../../../README.md)
