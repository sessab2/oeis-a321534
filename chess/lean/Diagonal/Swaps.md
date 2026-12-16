# The minimum when at most three rooks move

Start with the identity permutation, one rook at each $(i,i)$ for $0\le i<n$. Permute at most three of the rows and require some rook to move. For $n\ge4$, every such board is noncollinear. As in [A321531](https://oeis.org/A321531), count directions by taking the two absolute coordinate gaps, dividing by their gcd and putting the smaller gap first.

**Theorem.** A single transposition attains the least score in this family. The exact minimum at every order $n\ge4$ is

$$
T(n) = \min\{F(n),F(n+1)\}.
$$

For $m=\lfloor n/2\rfloor$, take $R_n=\{1,\ldots,m\}$ if $n$ is odd and $R_n=\{1,3,\ldots,2m-1\}$ if $n$ is even. Then

$$
F(n) = m - \max_{r\in R_n}
\#\{a\in R_n : a<r,\;\exists b\in R_n,\;ab=r^2\}.
$$

For example, $F(8)=4$ and $F(9)=3$. Swapping rows 2 and 6 at order 8 gives $(0,1,6,3,4,5,2,7)$ and just the directions $(1,1),(1,3),(1,5)$. This explains why the next order occurs in the formula.

## Proof

**Center a swap.** For a swap $u<v$, the two moved rooks supply the diagonal direction. A fixed rook at $i$ supplies the unordered pair of gaps $|i-u|,|i-v|$ to either moved rook. Reflecting $i$ in the midpoint of $u,v$ preserves this direction.

For a fixed separation $v-u$, move the midpoint as close as possible to the board center. Every direction now present occurred before the move. Indeed, if the original midpoint was to the right, first reflect the whole board. When shifting right by $k$ places, an index $i\ge k$ on the centered board corresponds to the old index $i-k$. For $i<k$, reflect in the new midpoint first and use $u+v+k-i$ on the old board. Taking $k=\lfloor(n-u-v)/2\rfloor$ centers the swap exactly on a board of order $n$ or $n+1$, and both mappings stay within the old board.

**Count centered directions.** At order $s$, measure radius from the center, doubling distances for even $s$. A centered swap moves the two rooks at one radius $r$. Each other positive radius $a$ supplies one direction with gaps proportional to $|a-r|,a+r$. Two radii $a<b$ coincide in direction exactly when $ab=r^2$, necessarily with $a<r<b$. Each has at most one partner. Including the diagonal, the best centered score is therefore $F(s)$. The previous step proves every swap has score at least $T(n)$.

**Attain the bound.** If $F(n)$ is smaller, use its centered swap. For $F(n+1)$, choose an optimal swap that leaves the outermost radius fixed. Swapping the outermost pair never produces a collision, so if that radius were optimal, any inner radius would also be optimal. Delete the last fixed rook. This yields an order-$n$ swap and cannot add directions.

**Allow a third moved rook.** A permutation moving exactly three indices $u<v<w$ is a three-cycle. Either $u$ goes to $w$ or $w$ goes to $u$. The moved rook at that endpoint reproduces every direction from a fixed rook to the swap of $u,w$, except possibly the direction contributed by the formerly fixed middle index $v$. Its reflection $u+w-v$ is strictly between the endpoints. If distinct from $v$, this reflection is fixed and supplies the missing direction. If equal to $v$, the missing direction is diagonal. The diagonal occurs anyway, from two fixed rooks for $n\ge5$. At order 4, each of the eight three-cycles has two adjacent columns with consecutive rows. This last finite case is proved by arithmetic in Lean.

Thus a three-cycle contains every direction of the swap of its extreme indices. This proves the theorem.

## Lean verification

[Swaps.lean](Swaps.lean) imports the direction and radius calculations from [Diagonals.lean](Diagonals.lean). The proof uses no prime distribution hypothesis. The [axiom audit](swaps-check.txt) for each of the following theorems lists only Lean's standard principles `propext`, `Classical.choice` and `Quot.sound`. In particular, none of these results depends on the native computations used elsewhere in the diagonal classification.

| Declaration in namespace Diagonal | Conclusion |
|---|---|
| swap_minimum | The exact minimum over all single swaps is $T(n)$. |
| cycle_bound | The score of a three-cycle is at least that of the swap of its extremes. |
| three_lower | Every nonidentity permutation supported on three specified columns scores at least $T(n)$. |
| small_support_minimum | The minimum for noncollinear placements moving at most three indices is attained by a swap and equals $T(n)$. |
| unrestricted_upper | Some admissible board scores $T(n)$ even when all noncollinear permutations are allowed. |

Run these commands in this directory with Lean 4.24.0 and its standard library.

```sh
lean -DwarningAsError=true -o Diagonals.olean Diagonals.lean
LEAN_PATH=. lean -DwarningAsError=true -o Swaps.olean Swaps.lean
LEAN_PATH=. lean -DwarningAsError=true SwapExamples.lean
```

The first two commands check the proofs. [SwapExamples.lean](SwapExamples.lean) separately enumerates all transpositions and three-cycles at orders 4 through 15, prints $T(n)$ through order 29 and evaluates the order-8 example. See [the recorded output](swap-examples.txt).

The conjecture that every noncollinear board scores at least $T(n)$ remains open here. The theorem proves the upper bound and rules out counterexamples with at most three moved indices. This is a proposed minimum problem related to the OEIS maximum problem. No proof of the general maximum or its multiplicity is claimed.
