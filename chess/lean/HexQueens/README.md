# Hexagonal queens in Lean

Václav Kotešovec's [A309746](https://oeis.org/A309746) counts placements of $2n-1$ nonattacking queens on a Gliński hexagon of side $n$. [A309669](https://oeis.org/A309669) identifies boards related by rotations and reflections. The following results use all positive side lengths in the indicated ranges.

| Lean theorem in namespace `HexQueens` | Conclusion |
|---|---|
| [`Strips.near_full`](NearFull.md) | At least $2n-7$ mutually safe queens fit on every side $n\ge12$. |
| [`independent_growth`](Independent.lean) | $A(7n-3)\ge 2^{2n-1} A(n)$. Choose a pattern or its mirror independently for every parent queen. |
| `doubling` | $A(7n-3)\ge2A(n)$ for $n\ge1$. |
| `infinitely_many` | For every $M$, some $n>M$ has $A(n)>0$. |
| `exponential` | $A((7^k+1)/2)\ge 2^{(7^{k+1}-7-6k)/36}$ for $k\ge0$. |
| `rotation_growth` | If $6t+1\le2(7n-3)-1$, the number $S$ of 60-degree invariant placements satisfies $S(7n-3)\ge 2^t S(n)$. |
| `side25` | The construction yields at least 512 invariant placements at side 25. |
| `half_turn` and `third_turn` | A half-turn symmetry requires $n\equiv0,1\pmod4$. A third-turn requires $n\equiv1\pmod3$. |
| `twelve_distinct`, `twelvefold` | For $n\equiv2,3,6,11\pmod{12}$, each solution has twelve distinct images and $A(n)=12B(n)$. |

**Scope.** The conjecture that $A(n)>0$ for every $n\ge12$ remains unresolved here. The numerical partition counts such as $S(25)=1280$ and the proposed conjecture about all 60-degree invariant solutions are outside the Lean results.

## Finite interval

[HexWitness.lean](HexWitness.lean) proves that a checked coordinate list gives a legal board. [Placements.lean](Placements.lean) proves `HexQueens.positive_interval` for every $12\le n\le60$ by kernel reduction. The [data and independent checker](../../HexQueens/README.md) reproduce each case. To include all modules and the general six-row bound, run `python3 -B chess/verify.py HexQueens` at the repository root.

## Model

[HexQueens.lean](HexQueens.lean) uses integer triples summing to zero with every coordinate between $1-n$ and $n-1$. A queen line is a level set of one of $x,y,z,x-y,y-z,z-x$. The first three directions are the lines of rook moves. The last three are the lines of bishop moves. For example equal $x-y$ gives displacement $(s,s,-2s)$. On a line containing several queens the closest consecutive pair attack. This explains the six-line convention used as the definition of nonattacking.

Boards are predicates on cells. A list of distinct cells witnesses the size in `Legal`. The exhaustive list `boards` is proved duplicate-free and contains exactly those legal subsets. The definitions of the counts are noncomputable, using classical equality of predicates. The checked results compare cardinalities without evaluating large lists.

The seven local offsets have different residues along each of the six lines. Replacing each queen by a translated pattern preserves safety. To reflect individual groups independently, the formalization uses the radius $\max(|x|,|y|,|z|)$. At a fixed radius each of the six sides of the smaller hexagon can contain at most one queen. Reflection preserves the radius. The proof recovers the parent board after the reflections, ruling out double counting.

[HexSymmetry.lean](HexSymmetry.lean) proves the symmetry restrictions by counting signed coordinate values. In particular each noncentral opposite pair on a half-turn invariant placement contributes either zero or four odd coordinates. The file then partitions all legal boards by equality of their orbits, with `same_class_iff` proving the equivalence with membership in the twelve images.

## Original construction and symmetry checks

From this directory with Lean 4.24.0, the bundled standard library and Python 3.9 or newer, run

```sh
python3 -B verify_hex.py
```

The script also accepts a LEAN environment variable pointing to the executable. It checks the recorded [first audit](build.txt) and [second audit](symmetry.txt) in a temporary build directory. The reported axioms are subsets of `propext`, `Classical.choice`, `Quot.sound`. There are no admitted proofs or native compiler evaluations.

For a direct check using only Lean, run the following in the source directory.

```sh
lean -DwarningAsError=true -o HexQueens.olean HexQueens.lean
LEAN_PATH=. lean -DwarningAsError=true HexSymmetry.lean
```

AI-assisted proof draft for independent mathematical review. No priority or external acceptance is claimed.
