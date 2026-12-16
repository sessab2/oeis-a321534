# One counting trick for nine knight problems

[Left-handed knight](../../problems/A187173.md) · [King-knight](../../problems/A187851.md) · [All problems](../../README.md)

Move a whole trail around the board without turning it. How many places does it fit?

![A three-square knight route, its translation and the twelve positions of its start on a six by six board.](../../problems/figures/A187173.svg)

Here the trail needs four columns and three rows. Its left edge has three choices, its top edge has four, and each choice of one works with every choice of the other. This trail alone gives twelve routes.

## The same count for any route

Hardin's tables [A187172](https://oeis.org/A187172) and [A187850](https://oeis.org/A187850) count the starting square among the visits. Write $k$ for the number of moves. A row with $k+1$ visits contains ordered routes with $k$ moves and no repeated square.

Start at the origin on an infinite board. For each allowed route, measure its horizontal span $w$ and vertical span $h$ by subtracting the smallest coordinate from the largest. Its bounding box covers $w+1$ columns and $h+1$ rows. On an $n$ by $n$ board the answer is

$$
F_k(n)=\sum_{\text{routes starting at the origin}}\max(0,n-w)\max(0,n-h).
$$

Each move changes either coordinate by at most two, so $w,h\le2k$. Once $n\ge2k$ every term expands as $n^2-(w+h)n+wh$. This gives a quadratic at **every subsequent side length**.

For $k\ge2$, the starting side is exact. At $n=2k-1$ a route can have one span larger than $n$, but never both, since $w+h\le3k$. Its untruncated product would be nonpositive. A straight run of $k$ jumps by $(1,2)$ gives a strictly negative product. Replacing these products by zero therefore raises the count. Any other quadratic agreeing at every larger side would be identical to this one.

## The nine rows

For each entry the linked page gives an example, the smaller values, the exact quadratic and the generating function. Hardin recorded the counts. Colin Barker proposed the generating functions in 2018.

| Visits | Moves | Left-handed knight | King-knight | Quadratic begins |
|---|---|---|---|---|
| 3 | 2 | [A187173](../../problems/A187173.md) | [A187851](../../problems/A187851.md) | 4 |
| 4 | 3 | [A187174](../../problems/A187174.md) | [A187852](../../problems/A187852.md) | 6 |
| 5 | 4 | [A187175](../../problems/A187175.md) | [A187853](../../problems/A187853.md) | 8 |
| 6 | 5 | [A187176](../../problems/A187176.md) | [A187854](../../problems/A187854.md) | 10 |
| 7 | 6 | [A187177](../../problems/A187177.md) | | 12 |

The third backward difference of a quadratic vanishes. Thus for $n\ge2k+3$,

$$
F_k(n)=3F_k(n-1)-3F_k(n-2)+F_k(n-3).
$$

Multiplication of the generating series by $(1-x)^3$ takes those same differences, treating negative indices as zero. Only degrees up to $2k+2$ survive. The discrepancy at $2k-1$ makes the final coefficient strictly negative. The [two-page paper](Tours.pdf) gives every numerator and a separate derivation of that coefficient. See the [REVTeX source](Tours.tex), the [Lean guide](../lean/Tours/README.md) and the [independent counts](../lean/Tours/count-values.txt).

These are short tours with a fixed number of visits. For a different problem, see [uncrossed paths](../../problems/A003192.md). Back to the [problem index](../../README.md).
