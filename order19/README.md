# The 19-rook direction problem

**Two exhaustive searches found 24 boards with 80 directions and none with 81 or more.** Rotations and reflections group the winners into three families.

| Sequence | Count at order 19 | Meaning |
| --- | ---: | --- |
| [A321531](https://oeis.org/A321531) | 80 | Maximum number of distinct directions |
| [A321532](https://oeis.org/A321532) | 24 | Placements attaining the maximum |
| [A321534](https://oeis.org/A321534) | 3 | Classes of optimal placements under square symmetries |

These order-19 results extend the [enumeration through 18](../enumeration/). See the [symmetry proof](../docs/EightImages.pdf) for the all-orders identity.

## Check the winners

Each line in [representatives19.txt](representatives19.txt) lists one-based rows in column order, then the number of distinct images under the eight square symmetries. For each pair of rooks, sort the absolute coordinate gaps and divide by their gcd. For example, $(1,2)$ and $(2,-4)$ both give $(1,2)$. Count the distinct results.

From this directory, use Python 3.9 or later to check every image with exact rational arithmetic.

```sh
python3 check19.py
```

[Witnesses19.lean](Witnesses19.lean) uses zero-based rows. It verifies 24 distinct legal boards scoring 80 and deduces a lower bound. The certificate uses `native_decide`, which trusts Lean’s compiler and runtime. Compare [lean-check.txt](lean-check.txt) using Lean 4.24.0.

```sh
lean -DwarningAsError=true Witnesses19.lean
```

## Check optimality and completeness

Both conclusions rely on the C++ searches. Use GCC or Clang with C++17 and unsigned 128-bit integers. Set `CXX` if needed. This command builds both programs, runs each at thresholds 80 and 81 and checks the saved results line by line. Allow several minutes.

```sh
python3 check19.py --full
```

For the maximum alone, check the winners above and rule out scores of 81 or more with

```sh
c++ -O3 -std=c++17 rook19.cpp -o rook19
./rook19 --higher
```

Run `./rook19` to include ties. The second program takes a threshold argument. See [its output at 80](independent80.txt) and [at 81](independent81.txt).

## Why the search is exhaustive

### An upper bound for every partial board

Let $D$ contain all primitive directions $(a,b)$ with $1\le a\le b<n$ and $\gcd(a,b)=1$. Choose a set $H$ of gaps $n/2\le h<n$. Let $D_H$ contain the directions with **either** component in $H$. Doubling that component would exceed the board, so each such direction must occur at scale one.

There are $C_H=2\sum_{h\in H}(n-h)$ row or column pairs with these gaps. Each direction in $D_H$ needs at least one such pair. Distinct directions cannot share it, since each pair of rows or columns determines a unique pair of rooks. The score is therefore at most $|D|-|D_H|+C_H$.

At order 19, $H=\{13,16,17,18\}$ gives 44 directions in $D_H$ but only 24 available pairs. The initial bound is $102-44+24=82$. Both components matter. For instance, $(13,14)$ uses gap 13.

If a partial board has used $u$ pairs to realize $s$ distinct directions in $D_H$, at most $C_H-u$ further directions can appear in $D_H$. This sharpens the bound to

```math
|D|-|D_H| + s + C_H-u.
```

Discard a branch if any gap set gives a bound strictly below the target. **Keep equality** to preserve ties. Check the final score directly.

[rook19.cpp](rook19.cpp) counts pending pairs from vacant rows and columns. [independent19.cpp](independent19.cpp) accumulates $u$ as each rook arrives. Its four counters each fit in one byte because no total exceeds 48. Both programs store the 102 direction bits in an unsigned 128-bit word.

### Why the symmetry restrictions retain every class

Each search chooses an unoccupied row or column deterministically and branches over the free coordinates on the other axis. The only extra restrictions concern boundary rooks.

- In `rook19.cpp`, the lexicographically least image has the smallest possible first row among the eight images. Those eight candidate values, in zero-based coordinates, are the distances of the four boundary rooks from the two ends of their respective edges. The tests retain this least image.
- In `independent19.cpp`, choose a boundary rook closest to its edge midpoint. Move that edge to the left by a square symmetry and reflect if necessary so its row is at most 9. This orientation satisfies the second program's tests.

Ties can leave multiple orientations. Each program generates all eight images of each qualifying placement and stores the least one in a set. Counting the distinct images for each stored representative gives 24 placements directly, without assuming the symmetry theorem.

Peter Kagey posed the sequences and conjecture. OpenAI ChatGPT (Codex) developed and ran the checks. This AI-assisted result is for independent review. No priority or editorial acceptance is claimed.
