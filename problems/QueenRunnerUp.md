# Which queen placements come second?

For $n\ge6$, the [filled border](A275815.md) wins [OEIS A275815](https://oeis.org/A275815) with $Q_n=8(n-2)^2$ moves. Which boards come closest? On a 10 × 10 board the two pictures below give **every runner-up**, up to rotation.

![Two ten-by-ten boards scoring 507 moves. Removing a corner loses one arrival at eight destinations. Moving that queen inward loses eight arrivals at one destination. Both gain three arrivals at the corner.](figures/queen-runner-up.svg)

## Two ways to lose five moves

Start with the full border. It scores $8\times64=512$.

- **Remove a corner queen.** Eight interior squares on its diagonal each lose one move. Three queens can reach the new vacancy, giving $512-8+3=507$.
- **Move it one step diagonally inward.** The queen still covers the diagonal, but its new square loses eight arrivals. The corner gains three. Again the score is 507.

## Why ten is special

Removing a corner costs $n-5$ moves. Moving it inward always costs five. These losses match only at ten. Each change works at any of four corners.

| Side | All ways to finish second | Placements |
| --- | --- | ---: |
| 6–9 | Remove a corner queen | 4 |
| 10 | Remove it or move it one step diagonally inward | 8 |
| 11 onward | Move it one step diagonally inward | 4 |

Thus for every $n\ge6$ the second-highest score is

$$
Q_n-\min(n-5,5).
$$

## Why nothing else ties

Without interior queens, a missing corner costs at least $n-5$ moves and any other vacancy costs at least twice as much.

With one queen inside, its square loses eight arrivals. From side ten onward, the only way to recover three is to leave the adjacent corner empty. Any other hole costs moves. With two or more queens inside, the proof bounds the total number of moves restored along all four sides. The loss always exceeds the gap to second place.

On smaller boards the counts differ. Side one has only score zero.

| Side | 2 | 3 | 4 | 5 |
| --- | ---: | ---: | ---: | ---: |
| Second score | 3 | 16 | 39 | 75 |
| Placements | 8 | 20 | 56 | 8 |

## Read or verify

**Score.** [Lean](../chess/lean/Border/RunnerAll.lean) verifies the formula for $n\ge6$. For sides 7–11 it checks 255 cases, one per possible interior queen position. See the [verification guide](../chess/lean/Border/RunnerUp.md) and [independent certificate check](../chess/lean/Border/check_credits.py).

**Placements.** The [two-page proof](../chess/Moves/RunnerUp.pdf) uses a separate [C++ check](../chess/Moves/runner_count.cpp) for sides 2–11. The counts are outside the Lean theorem. Run from the repository root.

```sh
c++ -std=c++17 -O3 chess/Moves/runner_count.cpp -o /tmp/runner
/tmp/runner
```

[Problem index](../README.md) · [Earlier work](../literature/moves.md) · [Research scoreboard](../SCOREBOARD.md)
