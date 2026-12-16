# One counting trick for nine knight problems

How many ways can a left-handed knight visit **three different squares** on a 6 × 6 board? Count the start, then make two jumps. For each jump, face up, down, left or right and leap two squares forward and one to your left.

![One two-jump pattern, the same pattern shifted, and the twelve possible starts on a six-by-six board.](../../problems/figures/A187173.svg)

## Follow the box

The dashed box covers four columns and three rows. Its left edge can start in any of three columns, its top edge in any of four rows. That gives **3 × 4 = 12 starts** for this pair of jumps.

On an infinite board the knight has four first jumps. For the second jump it can repeat the first or turn either way. Jumping back would revisit the start. Rotating the box preserves its number of placements.

| Second jump | Sequences | Box size | Starts per sequence | Routes |
| --- | ---: | ---: | ---: | ---: |
| Repeat the first | 4 | 3 × 5 | 4 × 2 | 32 |
| Turn | 8 | 3 × 4 | 4 × 3 | 96 |

That makes **128 routes**. Each route uniquely determines its start and its two jumps.

## The rule for any number of moves

R. H. Hardin’s tables count ordered visits with no repeated square. [A187172](https://oeis.org/A187172) uses the left-handed knight. [A187850](https://oeis.org/A187850) uses a king-knight, which can take any king step or make any ordinary knight jump. The same argument works for both pieces.

Fix a start on an infinite board. Add one move at a time, rejecting any jump that revisits a square. Each sequence of $k$ moves appears once because removing the last move recovers its unique predecessor.

The **spans** $w$ and $h$ count gaps between columns and rows in the box. The picture shows $w=3$ and $h=2$. On a board of side $n$, the box has $n-w$ horizontal positions, or zero if it is too wide. Multiply by the vertical count and sum over sequences.

$$
F_k(n)=\sum_{\text{sequences of }k\text{ moves}}\max(0,n-w)\max(0,n-h).
$$

For example, the two rows above give $4(n-2)(n-4)+8(n-2)(n-3)$ for $n\ge4$. This simplifies to $12n^2-64n+80$.

## Why the quadratic starts at twice the move count

Each move changes each coordinate by at most two. For $n\ge 2k$ both factors are nonnegative, so we can drop both maxima. Even a box one column too wide contributes zero. Each term expands to $n^2-(w+h)n+wh$, making the sum quadratic in $n$.

**Can the quadratic start earlier?** Let $k\ge2$ and $n=2k-1$. Each move travels at most three squares across the two axes combined, so $w+h\le3k$. A span exceeding $n$ must equal $2k$, leaving the other span at most $k<n$. The quadratic assigns this sequence a **negative** count even though it has zero starts.

Repeating the jump two down and one right $k$ times gives just such a sequence. No error has the opposite sign, so the actual count exceeds the quadratic at $2k-1$. Three larger board sizes already determine the quadratic uniquely.

## The nine sequences

Each article gives a worked example and the count for every size. Expand its tables for the box sizes and generating function.

| Visits | Moves | Left-handed knight | King-knight | First side using the quadratic |
| ---: | ---: | --- | --- | ---: |
| 3 | 2 | [A187173](../../problems/A187173.md) | [A187851](../../problems/A187851.md) | 4 |
| 4 | 3 | [A187174](../../problems/A187174.md) | [A187852](../../problems/A187852.md) | 6 |
| 5 | 4 | [A187175](../../problems/A187175.md) | [A187853](../../problems/A187853.md) | 8 |
| 6 | 5 | [A187176](../../problems/A187176.md) | [A187854](../../problems/A187854.md) | 10 |
| 7 | 6 | [A187177](../../problems/A187177.md) | — | 12 |

All nine fixed identities have [earlier public Lean proofs](../../literature/tours.md). The exact starting point above works at **every length** of at least two moves.

## How the generating functions follow

Colin Barker proposed generating functions for these nine entries in 2018. A generating function stores $F_k(n)$ as the coefficient of $x^n$. Multiplying the series by $(1-x)^3=1-3x+3x^2-x^3$ changes that coefficient to

$$
F_k(n)-3F_k(n-1)+3F_k(n-2)-F_k(n-3),
$$

where negative indices count as zero. From $n=2k+3$ onward all four terms lie on the same quadratic, whose third difference is zero. This gives a finite numerator over $(1-x)^3$ and a recurrence

$$
F_k(n)=3F_k(n-1)-3F_k(n-2)+F_k(n-3).
$$

At $n=2k+2$ only the last term differs from the quadratic. We subtract a larger value, so the final coefficient is negative. For two jumps the quadratic predicts $-4$ at side 3, where the true count is zero. The numerator ends in $-4x^6$.

[Two-page proof](Tours.pdf) · [REVTeX source](Tours.tex) · [Lean verification](../lean/Tours/README.md) · [Independent counts](../lean/Tours/count-values.txt)

[Uncrossed knight paths](../../problems/A003192.md) · [All problems](../../README.md)
