# Eight images of an optimal rook placement

**For every $n \ge 4$, every optimal placement of $n$ nonattacking rooks on an $n \times n$ board has eight distinct images under the symmetries of the square.** A placement is optimal if it realizes the largest possible number of distinct directions between pairs of rooks.

This gives the exact counting identity conjectured by Peter Kagey in [OEIS A321534](https://oeis.org/A321534).

```math
\mathrm{A321532}(n) = 8 \cdot \mathrm{A321534}(n) \qquad (n\ge 4).
```

[Read the proof](PROOF.md) · [Inspect the Lean statements](lean/RookTheorem.lean) · [Review the definitions](lean/RookSmall.lean) · [View the enumeration](enumeration/exact_counts.txt)

## Check the theorem

Use [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0). The included `lean-toolchain` file selects this version if you use [elan](https://github.com/leanprover/elan). Lean's bundled standard library is the only dependency for the formal proof.

```sh
git clone https://github.com/bcsessa/oeis-a321534.git
cd oeis-a321534
lean --version
lean A321534.lean
```

You can also download [A321534.lean](A321534.lean) alone and run the final command with Lean 4.24.0. All finite certificates are embedded. The file imports only `Std` and requires no network connection once Lean is installed.

A successful run exits with code 0 and prints the statements and their axiom dependencies. Compare with [the recorded compiler output](docs/lean-output.txt). For an independent review, check that the definitions match the intended question as well as checking the proof.

| Declaration in `RookTheorem` | What it proves |
| --- | --- |
| `optimum_exists` | Some legal placement attains the maximum at every order. |
| `eight_images` | For every $n\ge4$, the eight images of each optimum are pairwise distinct and optimal. |
| `count_relation` | The total number of optima is exactly eight times the number of symmetry classes. |
| `oeis_A321534` | The quotient formula as stated by OEIS. |

**Trust assumptions.** Lean reports `propext`, `Classical.choice`, `Quot.sound`, `Lean.ofReduceBool` and `Lean.trustCompiler` for the main theorem. The last two arise because `native_decide` evaluates the finite checks using Lean's compiler and runtime. There are no admitted proofs or project-specific axioms.

## What is being counted?

[OEIS A321531](https://oeis.org/A321531) identifies directions up to scaling, sign changes and exchanging the coordinates. Sort the two absolute coordinate differences and divide by their greatest common divisor. For example, $(1,2)$ and $(2,-4)$ both give $(1,2)$.

[OEIS A321532](https://oeis.org/A321532) counts every placement attaining the maximum score. [A321534](https://oeis.org/A321534) counts each class once. In Lean the second count selects the lexicographically least placement among its images. The factor of eight follows from a [partition of the optimal placements](lean/RookCount.lean). For example, on the $5\times 5$ board the maximum score is 6, attained by 16 placements in two classes.

### How the proof covers all orders

- For $4\le n\le8$, Lean checks all permutations and all tied maxima.
- From order 9 onward, the argument reduces to excluding half-turn and diagonal symmetries. Swapping two rooks in a symmetric optimum can lose only a few directions. Counting the possible gains gives inequalities that such a board must satisfy.
- Up to order 799, 159 explicit placements supply the required lower bounds. From order 800 onward, a uniform construction and a count of coprime pairs give the lower bound. A finite table scaled by arbitrary powers of 53 provides the other unbounded estimate.

[PROOF.md](PROOF.md) follows the argument formalized in Lean. The [earlier PDF](docs/rook_symmetry.pdf) and its [LaTeX source](docs/rook_symmetry.tex) use a probabilistic bound and a prime-interval theorem in place of the two elementary arguments. The PDF also explains the independent exhaustive search on page 5.

## Reproduce the checks

Run the commands below from the repository root. The scripts use Python 3.9 or newer with the standard library. Only the last two commands require a C++17 compiler with 128-bit integers, such as GCC or Clang.

| Command | Coverage |
| --- | --- |
| `python3 verify.py` | Reconstruct the single file, compare it to the checked-in source, check it in Lean, audit the axioms, repeat the finite computations in Python and check every saved representative. |
| `python3 verify.py --modules` | Also compile all 25 Lean modules separately in a fresh temporary directory. |
| `python3 verify.py --modules --smoke` | Also compile the C++ enumerator and reproduce all representatives for orders 4 through 12. |
| `python3 verify.py --modules --exhaustive` | Run both Lean builds, the independent checks and the full exhaustive search through order 18. Allow extra time for the last order. |

The [GitHub Actions workflow](.github/workflows/verify.yml) runs the third command on pushes to `main` and on pull requests. A manual run can select the full enumeration. For a direct check of the merged source, run `python3 lean/check_lean.py --merge > regenerated.lean` and compare it with `A321534.lean`.

## Separate numerical result

The [C++ search](enumeration/enumerate_rooks.cpp) computes each orbit size directly. Its exact counts through order 18 are separate from the theorem for all orders. The [saved data](enumeration/representatives.txt) contain 1,839 canonical representatives for orders 4 through 18. Rows in this file start at 1. The Lean development numbers rows from 0.

```sh
python3 enumeration/check_representatives.py
c++ -O3 -std=c++17 enumeration/enumerate_rooks.cpp -o rooks
./rooks 18
```

The Python check recomputes scores, verifies canonical representatives and checks that their images are disjoint. Establishing that no better or missing tied placement exists requires the exhaustive search. The final line for order 18 should be `n=18 best=71 placements=1504 orbits=188`.

## Provenance

Peter Kagey posed the conjecture in 2018. OpenAI ChatGPT (Codex) developed the argument, formalization, programs and documentation with the project owner directing the investigation. This repository presents the work for independent review. It makes no claim of priority, external peer review or OEIS approval.
