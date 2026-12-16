# How close can queens come to the maximum?

For $n\ge6$, the [filled border](A275815.md) wins [OEIS A275815](https://oeis.org/A275815) with $Q_n=8(n-2)^2$ moves. What score comes second?

![Two ten-by-ten boards scoring 507 moves. Removing a corner loses one arrival at eight destinations. Moving that queen inward loses eight arrivals at one destination. Both gain three arrivals at the corner.](figures/queen-runner-up.svg)

## Two ways to lose five moves

Start with the full border on a ten-by-ten board. It scores $8\times64=512$.

- **Remove a corner queen.** Eight interior squares on its diagonal each lose one move. Three queens can reach the new vacancy, giving $512-8+3=507$.
- **Move it one step diagonally inward.** The queen still covers the diagonal, but its new square loses eight arrivals. The corner gains three. Again the score is 507.

## Which change is better?

Removing a corner costs $n-5$ moves. Moving it inward costs five. Remove it on sides 6–9, take either option at 10 and move inward from 11 onward.

No combination of changes does better. For every $n\ge6$ the second-highest score is

$$
Q_n-\min(n-5,5).
$$

## Ruling out a closer finish

With no queens inside, every hole in the border costs at least $n-5$ moves. With queens inside, the proof bounds how many moves they can restore.

Uniqueness settles side six, where a loss of one suffices. For sides 7–11 Lean checks 255 cases, one per possible interior queen position. Each covers every choice on the remaining squares. A general argument handles larger boards.

## Read or verify

[Written proof](../chess/Moves/RunnerUp.pdf) · [Lean theorem](../chess/lean/Border/RunnerAll.lean) · [Verification guide](../chess/lean/Border/RunnerUp.md) · [Independent certificate check](../chess/lean/Border/check_credits.py)

[Problem index](../README.md) · [Earlier work](../literature/moves.md) · [Research scoreboard](../SCOREBOARD.md)
