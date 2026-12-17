# Hexagonal queens in Lean

On a Gliński hexagon of side $n\ge1$, a full placement has $2n-1$ nonattacking queens. Let $A(n)$ count all full placements and $B(n)$ count them up to rotations and reflections. These are Václav Kotešovec’s [A309746](https://oeis.org/A309746) and [A309669](https://oeis.org/A309669). Let $S(n)$ count full placements fixed by a 60° turn.

| Lean theorem in namespace `HexQueens` | Conclusion |
|---|---|
| [`Strips.near_full`](NearFull.md) | At least $2n-7$ mutually safe queens fit on every side $n\ge12$. |
| [`independent_growth`](Independent.lean) | $A(7n-3)\ge 2^{2n-1} A(n)$. Choose a pattern or its mirror independently for every parent queen. |
| `doubling` | $A(7n-3)\ge2A(n)$ for $n\ge1$. |
| `infinitely_many` | For every $M$, some $n>M$ has $A(n)>0$. |
| `exponential` | $A((7^k+1)/2)\ge 2^{(7^{k+1}-7-6k)/36}$ for $k\ge0$. |
| `rotation_growth` | If $6t+1\le2(7n-3)-1$, $S(7n-3)\ge 2^t S(n)$. |
| `side25` | The construction yields at least 512 invariant placements at side 25. |
| `half_turn` and `third_turn` | A half-turn symmetry requires $n\equiv0,1\pmod4$. A third-turn requires $n\equiv1\pmod3$. |
| `twelve_distinct`, `twelvefold` | For $n\equiv2,3,6,11\pmod{12}$, each solution has twelve distinct images and $A(n)=12B(n)$. |

**Scope.** Whether $A(n)>0$ for every $n\ge12$ remains open here. The exact count $S(25)=1280$ and [conjecture about this count](../../HexQueens/README.md) lie outside these Lean proofs.

## Checking the proofs

Run `python3 -B chess/verify.py HexQueens` from the repository root to check all seven modules. [HexWitness.lean](HexWitness.lean) proves that a successful coordinate check gives a legal board. [Placements.lean](Placements.lean) applies it by kernel reduction to every side from 12 through 60 in `positive_interval`. A [Python checker](../../HexQueens/README.md) tests the same coordinates by explicit moves.

## How the proofs fit together

[HexQueens.lean](HexQueens.lean) represents each cell by integers $x,y,z$ with sum zero and magnitudes below $n$. Queens share a rook line if they agree in $x,y$ or $z$, and a bishop line if they agree in $x-y$, $y-z$ or $z-x$. For example, equal $x-y$ gives displacement $(s,s,-2s)$. On any shared line, consecutive queens attack.

A board is a predicate on cells. In `Legal`, a list of distinct cells certifies the size. The list `boards` contains every legal board exactly once. Its length defines $A(n)$. Classical equality of predicates lets us compare counts without evaluating these lists.

Three lemmas drive the growth bounds.

* `replaceAll_legal` uses distinct residues modulo seven along each axis. Every queen can become a seven-cell pattern in either orientation.
* `binary_choices` counts independent flips. In [Independent.lean](Independent.lean) we flip individual patterns. To preserve rotation symmetry we first expand the board, then flip whole rings of queens. Each ring holds at most six queens, one per side.
* `count_children` adds the contributions from different starting boards. Recovering the parent from each new board prevents double counting.

[HexSymmetry.lean](HexSymmetry.lean) counts odd coordinates to restrict symmetries. For example, opposite queens contribute either zero or four odd coordinates. The lemma `same_class_iff` shows that two boards share a symmetry class exactly when one is among the other’s twelve images.

## Checking just the construction and symmetry

From this directory with Lean 4.24.0, the bundled standard library and Python 3.9 or newer, run

```sh
python3 -B verify_hex.py
```

Set `LEAN` to select an executable. The script builds in a temporary directory and compares the [construction](build.txt) and [symmetry](symmetry.txt) axiom reports. The reported axioms are subsets of `propext`, `Classical.choice`, `Quot.sound`. There are no admitted proofs or native compiler evaluations.

For a direct check using only Lean, run the following in the source directory.

```sh
lean -DwarningAsError=true -o HexQueens.olean HexQueens.lean
LEAN_PATH=. lean -DwarningAsError=true HexSymmetry.lean
```

AI-assisted proof draft for independent mathematical review. No priority or external acceptance is claimed.
