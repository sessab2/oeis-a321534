# Directions between nonattacking rooks

Place one rook in each row and column of an $n\times n$ board. Two pairs give the same direction if their absolute gaps agree after sorting and dividing by their greatest common divisor. For example, $(1,2)$ and $(2,-4)$ both give $(1,2)$.

| OEIS entry | What it measures | Result |
| --- | --- | --- |
| [A321531](https://oeis.org/A321531) | Maximum number of directions | An exact recurrence and a finite sum for every $n\ge1$ |
| [A321532](https://oeis.org/A321532) | Number of placements attaining the maximum | The same two formulas count all ties |
| [A321534](https://oeis.org/A321534) | Number of optimal placements up to square symmetry | Exactly A321532 divided by eight for every $n\ge4$ |

## Counting scores and ties

Start with the [two-page proof](any-order/AnyOrder.pdf) or the [REVTeX source](any-order/AnyOrder.tex). A pair is a repeat if an earlier pair has already supplied its direction. Adding a rook can never undo a repeat. Try increasing allowances for repeats until at least one board qualifies. Every board qualifying at that first allowance is optimal.

A separate signed sum gives a polynomial whose coefficient of $z^s$ counts all boards scoring $s$. At order four,

$$
H_4(z)=2z+10z^2+4z^3+8z^4.
$$

The highest power gives four directions and its coefficient gives eight optimal placements. The [Lean proof](any-order/AnyOrder.lean) verifies the recurrence and the exact score counts at every order. The polynomial identity has a separate written proof. Both formulas are expensive to evaluate. See [implementations and checks](any-order/README.md).

## Why divide by eight?

For $n\ge4$, every optimal placement has eight distinct images under rotations and reflections. The [three-page proof](docs/EightImages.pdf) explains how swapping two rooks rules out a symmetric optimum. The [detailed proof](PROOF.md) follows the estimates in the [Lean formalization](A321534.lean). The formalization uses compiler evaluation for finite cases.

## Computed values

The [table through order 19](order19/counts4-19.csv) includes all three counts starting at order 4. At order 19 there are **80 directions, 24 optimal placements and 3 symmetry classes**. Two [exhaustive searches](order19/README.md) establish completeness. [Lean](order19/Witnesses19.lean) checks the 24 witnesses. The [research notes](research/README.md) give bounds on growth. Convergence of the maximum divided by $n^2$ remains unresolved here.

## Reproduce the results

Use Python 3.9 or newer and Lean 4.24.0 with its bundled standard library. The first two commands need only Python. The third checks both formal proofs, examples and saved data.

```sh
python3 any-order/rook_all.py 4 12
python3 any-order/edge_sum.py 4
python3 verify.py
```

See [VERIFICATION.md](VERIFICATION.md) for the dependency audit, C++ searches and instructions for rebuilding the papers.

## Provenance

Peter Kagey posed the conjecture in 2018. OpenAI ChatGPT (Codex) developed the argument, formalization, programs and documentation with the project owner directing the investigation. This repository presents the work for independent review. It makes no claim of priority, external peer review or OEIS approval.
