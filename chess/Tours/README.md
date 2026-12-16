# One counting trick for nine knight problems

How many ways can a left-handed knight visit **three different squares** on a 6 × 6 board? The start counts as the first visit, so the knight jumps twice. For each jump, face up, down, left or right, then leap two squares forward and one to your left.

![One two-jump pattern, the same pattern shifted, and the twelve possible starts on a six-by-six board.](../../problems/figures/A187173.svg)

## Follow the box

The dashed box needs four columns and three rows. Its left edge can start in column 1, 2 or 3. Its top edge can start in row 1, 2, 3 or 4. That gives **3 × 4 = 12 starts** for the pictured pair of jumps.

Now ignore the edges for a moment. There are four choices for the first jump and three for the second, since going straight back would revisit the start. For each first jump, one choice repeats it and the other two turn. Rotating a box swaps its dimensions and leaves its number of placements unchanged.

| Second jump | Sequences | Box size | Starts per sequence | Routes |
| --- | ---: | ---: | ---: | ---: |
| Repeat the first | 4 | 3 × 5 | 4 × 2 | 32 |
| Turn | 8 | 3 × 4 | 4 × 3 | 96 |

So the answer is **128 routes**. Each route determines both its starting square and its sequence of jumps, so we counted it exactly once.

## The rule for any number of moves

R. H. Hardin’s tables count ordered visits with no repeated square. [A187172](https://oeis.org/A187172) uses the left-handed knight. [A187850](https://oeis.org/A187850) uses a king-knight, which can take any king step or make any ordinary knight jump. The same argument works for both pieces.

Fix a start on an infinite board. Build every sequence of $k$ moves by adding one legal move at a time and rejecting any landing on a visited square. Each sequence appears once because removing its last move recovers its only predecessor.

Measure the **spans** $w$ and $h$ of each sequence by counting the gaps across its box. The pictured box spans three gaps horizontally and two vertically. On a board of side $n$, the number of horizontal choices is $n-w$, or zero if the box is too wide. Count vertical choices the same way, multiply, then add over all sequences.

$$
F_k(n)=\sum_{\text{sequences of }k\text{ moves}}\max(0,n-w)\max(0,n-h).
$$

For example, the two rows above give $4(n-2)(n-4)+8(n-2)(n-3)$ for $n\ge4$. This simplifies to $12n^2-64n+80$.

## Why the quadratic starts at twice the move count

Each move changes either coordinate by at most two, so neither span exceeds $2k$. For $n\ge2k$ both factors are already nonnegative. Even a box one column too wide gives the correct contribution of zero. Each term now expands to $n^2-(w+h)n+wh$, so the sum is a quadratic in $n$.

Could it start one side earlier? Take $k\ge2$ and set $n=2k-1$. Each move travels at most three squares in total along the two axes, so $w+h\le3k$. If a span exceeds $n$, it must be $2k$ and the other span is at most $k<n$. The quadratic then counts this sequence **negatively**, while the board gives it zero starts.

At least one such sequence exists. Jump two squares down and one to the right, $k$ times in a row. Every discrepancy goes in the same direction, so the actual count exceeds the quadratic at $2k-1$. Any quadratic that agrees at all larger sides must be identical, since three points determine a quadratic.

## The nine sequences

Each article works through a small board and gives the answer for all sizes. Expand the tables for a breakdown by box size and the generating function.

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

where counts at negative indices are zero. From $n=2k+3$ onward, all four values come from the same quadratic. Substituting it makes the expression zero. This leaves a finite numerator over $(1-x)^3$ and gives a rule for computing each new count from the previous three.

$$
F_k(n)=3F_k(n-1)-3F_k(n-2)+F_k(n-3).
$$

At $n=2k+2$ only the last value differs from the quadratic. It is larger and gets subtracted, so the final coefficient is strictly negative. In the two-jump example the quadratic predicts $-4$ at side 3, where the actual count is zero. The numerator ends in $-4x^6$.

[Two-page proof](Tours.pdf) · [REVTeX source](Tours.tex) · [Lean verification](../lean/Tours/README.md) · [Independent counts](../lean/Tours/count-values.txt)

[Uncrossed knight paths](../../problems/A003192.md) · [All problems](../../README.md)
