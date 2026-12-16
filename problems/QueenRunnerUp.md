# How close can queens come to the maximum?

For side $n\ge6$, the [winning board](A275815.md) in [OEIS A275815](https://oeis.org/A275815) has queens of one color all around the border and none inside. It offers $Q_n=8(n-2)^2$ moves. What is the largest score strictly below that?

![Two ten-by-ten boards scoring 507 moves. Removing a corner loses one arrival at eight destinations. Moving that queen inward loses eight arrivals at one destination. Both gain three arrivals at the corner.](figures/queen-runner-up.svg)

## Two ways to lose five moves

Start with the full border on a ten-by-ten board. It scores $8\times64=512$.

- **Remove a corner queen.** Eight interior squares on its diagonal each lose one move. Three queens can reach the new vacancy, giving $512-8+3=507$.
- **Move that queen one step diagonally inward.** It can still reach every empty square farther down the diagonal. But its new square loses all eight incoming moves. The corner again gains three, so the score is also 507.

## Which change is better?

Removing a corner costs $n-5$ moves. Moving it inward costs five at every size. So removal wins on sides 6 through 9, the choices tie at 10, and moving inward wins from 11 onward.

No combination of changes does better. For every $n\ge6$ the second-highest score is

$$
Q_n-\min(n-5,5).
$$

## Ruling out a closer finish

With no queens inside, every hole in the border costs at least $n-5$ moves. With queens inside, the proof bounds how many moves they can restore.

At side six the maximum is unique, so the next score must be at least one move lower. For sides seven through eleven, Lean checks 255 sets of inequalities, one for each possible location of a chosen interior queen. Each check covers every way of filling the remaining squares. A general argument handles all larger boards.

## Read or verify

[Written proof](../chess/Moves/RunnerUp.pdf) · [Lean theorem](../chess/lean/Border/RunnerAll.lean) · [Verification guide](../chess/lean/Border/RunnerUp.md) · [Independent certificate check](../chess/lean/Border/check_credits.py)

[Problem index](../README.md) · [Earlier work](../literature/moves.md) · [Research scoreboard](../SCOREBOARD.md)
