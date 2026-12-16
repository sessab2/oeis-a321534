# How close can queens come to the maximum?

For a board of side $n\ge 6$, [OEIS A275815](https://oeis.org/A275815) has a [unique winning placement](A275815.md). Fill the border with queens of one color and leave the interior empty. That gives $Q_n=8(n-2)^2$ moves. What is the largest score strictly below it?

![Two ten-by-ten boards scoring 507 moves. Removing a corner loses one arrival at eight destinations. Moving that queen inward loses eight arrivals at one destination. Both gain three arrivals at the corner.](figures/queen-runner-up.svg)

## A tie at ten

The full border on a ten-by-ten board scores 512. Remove the upper-left queen. Eight interior squares along the diagonal each lose one possible arrival. Three queens can now reach the vacant corner. The result is **507**.

Instead, move that queen one step diagonally inward. It now supplies the missing direction to every empty square farther down the diagonal. Its own square, though, can no longer receive any of its eight moves. With the same three arrivals at the corner, the total is again **507**.

## The second-highest score

Removing a corner costs $n-5$ moves. Moving it one step inward always costs five. The better of the two choices gives the exact answer for every $n\ge 6$.

$$
Q_n-\min(n-5,5)
$$

The hard part is ruling out a better combination of changes. The proof bounds how many moves vacant edge squares can gain from queens in the interior. For sizes seven through eleven, Lean checks 255 sets of inequalities, one for each possible location of a chosen interior queen. Each check covers every way of filling the remaining squares. A general argument handles every size from twelve onward. At six, uniqueness of the maximum already forces a gap of at least one.

## Read or verify

[Written proof](../chess/Moves/RunnerUp.pdf) · [Lean theorem](../chess/lean/Border/RunnerAll.lean) · [Verification guide](../chess/lean/Border/RunnerUp.md) · [Independent certificate check](../chess/lean/Border/check_credits.py)

Back to [problem index](../README.md)
