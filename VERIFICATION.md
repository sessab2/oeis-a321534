# Verify the proofs

[Research scoreboard](SCOREBOARD.md) · [Rook directions](literature/directions.md) · [All chess proofs](chess/README.md)

For A321534, one Lean file suffices. For the recurrence and polynomial formulas, see the [all-orders guide](any-order/README.md). The [full checks](#reproduce-the-checks) also cover the other chess problems.

## Check the symmetry theorem

Install [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0). [Elan](https://github.com/leanprover/elan) reads the version from `lean-toolchain`.

```sh
git clone https://github.com/sessab2/oeis-a321534.git
cd oeis-a321534
lean --version
lean A321534.lean
```

Alternatively, download [A321534.lean](A321534.lean) alone and run the last command. It imports only `Std` and embeds every certificate.

Success means exit code 0. Compare the statements and axioms with the [recorded output](docs/lean-output.txt). Check the definitions below against OEIS as well.

| Declaration in `RookTheorem` | What it proves |
| --- | --- |
| `optimum_exists` | Some legal placement attains the maximum at every order. |
| `eight_images` | For every $n\ge4$, the eight images of each optimum are pairwise distinct and optimal. |
| `count_relation` | The total number of optima is exactly eight times the number of symmetry classes. |
| `oeis_A321534` | The quotient formula as stated by OEIS. |

**Trust.** The main theorem uses `propext`, `Classical.choice` and `Quot.sound`. Its finite checks use `native_decide`, which adds `Lean.ofReduceBool` and `Lean.trustCompiler`. There are no admissions or project-specific axioms.

## What is being counted?

[A321531](https://oeis.org/A321531) maximizes distinct directions. Sort the two absolute gaps and divide by their gcd. Thus $(1,2)$ and $(2,-4)$ count once.

[A321532](https://oeis.org/A321532) counts winners. [A321534](https://oeis.org/A321534) counts classes. Lean [partitions the winners](lean/RookCount.lean) by taking the lexicographically first of the eight images. At side five the best score is six, with 16 winners in two classes.

### Why the proof covers every size

| Side | Argument in Lean |
| --- | --- |
| 4–8 | Check every permutation, including all ties. |
| 9 onward | Test half-turns and diagonal reflections. Swapping rooks from distinct two-element orbits loses at most three directions. A winner can gain no more than it loses. |
| 9–799 | Use 159 explicit placements for the required lower bounds. |
| 800 onward | Use one construction and count coprime pairs. A finite table scaled by powers of 53 supplies the other unbounded estimate. |

[PROOF.md](PROOF.md) follows Lean. The [three-page paper](docs/EightImages.pdf) shortens the estimates by scaling four primes together, applying Cauchy–Schwarz and sorting the diagonal costs. Its [checker](check_paper.py) uses the same 159 placements. At side 257 the margin is just one direction.

To check and typeset the paper with REVTeX 4.2, run from the repository root.

```sh
python3 check_paper.py
cd docs
pdflatex -halt-on-error EightImages.tex
pdflatex -halt-on-error EightImages.tex
```

The [earlier paper](docs/rook_symmetry.pdf) and its [source](docs/rook_symmetry.tex) use a probabilistic bound and a prime-interval theorem. Page 5 explains the original search.

## Fixed rook counts and queens on one color

```sh
python3 -B chess/verify.py RookMoves MonoQueens
python3 -B chess/Moves/fixed_rooks.py
```

[Fixed.lean](chess/lean/RookMoves/Fixed.lean) proves the maximum with any prescribed number of rooks and gives a matching placement. [Sharp.lean](chess/lean/MonoQueens/Sharp.lean) bounds nonattacking queens on either color. Both use only the three standard Lean axioms. The second command tests the separate Python implementation by tracing moves.

## Reproduce the checks

Use Python 3.9 or newer from the repository root. The scripts need only its standard library. Install Lean with CaDiCaL and use GCC or Clang with C++17 and 128-bit integers for searches.

| Command | Coverage |
| --- | --- |
| `python3 verify.py` | Rebuild the [chess proofs](chess/README.md), audit axioms and check links, figures, the merged source, finite calculations, representatives and CSV through side 19. |
| `python3 verify.py --modules` | Also build all 25 rook modules separately. |
| `python3 verify.py --modules --smoke` | Add the [queen runner-up counts](chess/Moves/runner_count.cpp), three [knight searches](chess/Uncrossed/README.md), the near-diagonal checks for 32–262,144 and rook enumeration for 4–12. |
| `python3 verify.py --modules --exhaustive` | Extend the search through side 18 and classify all winning 10 × 10 knight paths. |
| `python3 order19/check19.py --full` | Compile both order-19 searches and compare their complete results at thresholds 81 and 80. |
| `python3 any-order/verify.py --lean --long` | Compare the solvers through order 14, the interpolation calculation through order 7 and the signed sum through order 5. Check the Lean proof and examples. |
| `python3 research/check.py --large` | Reproduce the arithmetic for the separate research notes and score constructed boards through order 4000. |

The [GitHub Actions workflow](.github/workflows/verify.yml) runs `--modules --smoke` on pushes to `main` and pull requests. Manual runs can select the full enumeration. For a direct check of the merged source, run `python3 lean/check_lean.py --merge > regenerated.lean` and compare it with `A321534.lean`.

## Exact counts through order 19

The [table](order19/counts4-19.csv) gives maxima, winners and classes. At side 19 [Lean](order19/Witnesses19.lean) checks 24 distinct boards scoring 80. [Two searches](order19/README.md) rule out higher scores and find exactly [three classes](order19/representatives19.txt). They share an upper bound but use different search orders and symmetry rules. See the [three boards](research/RookDirections.pdf) on page 1.

### Orders 4 through 18

The [C++ search](enumeration/enumerate_rooks.cpp) computes orbit sizes directly. The [1,839 saved representatives](enumeration/representatives.txt) use one-based rows. Lean starts at zero.

```sh
python3 enumeration/check_representatives.py
c++ -O3 -std=c++17 enumeration/enumerate_rooks.cpp -o rooks
./rooks 18
```

Python checks scores, canonical representatives and disjoint orbits. The search establishes completeness. Its last line should read `n=18 best=71 placements=1504 orbits=188`.
