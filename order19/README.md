# The 19-rook direction problem

For 19 nonattacking rooks on a 19 by 19 board, two exhaustive searches gave the following values.

| Sequence | Count at order 19 | Meaning |
| --- | ---: | --- |
| [A321531](https://oeis.org/A321531) | 80 | Maximum number of distinct directions |
| [A321532](https://oeis.org/A321532) | 24 | Placements attaining the maximum |
| [A321534](https://oeis.org/A321534) | 3 | Classes of optimal placements under square symmetries |

The conjecture and sequence definitions are due to Peter Kagey. OpenAI ChatGPT (Codex) developed and ran these checks as part of an AI-assisted investigation. This is a computational result for a single board size. The [symmetry proof](../docs/EightImages.pdf) gives the all-orders identity. The [earlier enumeration](../enumeration/) covers orders 4 through 18. This package makes no claim of priority or editorial acceptance.

## Reproduce the result

Run the following from the `order19` directory. Python 3.9 or later with its standard library suffices for the first command. The full search requires GCC or Clang with C++17 and unsigned 128-bit integers. Allow several minutes for both searches. Set CXX to the compiler executable if needed.

```sh
python3 check19.py
python3 check19.py --full
```

The first command checks the representatives with exact rational arithmetic and direct transformations of point sets. The second also compiles both C++ programs, runs each at both thresholds, and compares the results line by line. The programs share the mathematical upper bound below but use different search orders, symmetry choices, and ways of keeping track of directions and available gaps.

To check the maximum alone, a shorter route is

```sh
python3 check19.py
c++ -O3 -std=c++17 rook19.cpp -o rook19
./rook19 --higher
```

The first command checks boards attaining 80. The last rules out any score of at least 81. To get all ties use `./rook19` with no arguments. The second implementation accepts a fixed integer threshold, as in `./independent19 80` and `./independent19 81`. It writes diagnostic counts and timing to standard error.

### Optional Lean check

With Lean 4.24.0 and its bundled standard library, run

```sh
lean Witnesses19.lean
```

Lean verifies that the three representatives generate 24 pairwise distinct legal boards, every one of which scores 80. The proof uses `native_decide`, which relies on Lean's compiler and runtime. Its output is in `lean-check.txt`. The upper bound of 80 and completeness of the list rely on the C++ searches. Neither claim has been formalized in Lean in this package.

## Directions and output

A placement is a permutation. The entries of each line of `representatives19.txt` before the vertical bar are the one-based rows in successive columns. The last number is the size of the orbit, computed by explicitly applying all eight symmetries. Lean uses zero-based rows. The files `independent80.txt` and `independent81.txt` record the second program's standard output.

For every pair of rooks sort the absolute gaps as $x\le y$ and divide both by $\gcd(x,y)$. Thus the displacement vectors $(1,2)$ and $(2,-4)$ give the same direction. The score is the number of distinct resulting pairs.

## Why the search is exhaustive

### An upper bound for every partial board

For a board of order $n$, write $D$ for the set of possible primitive directions $(a,b)$ with $1\le a\le b<n$ and $\gcd(a,b)=1$. Choose a set $H$ of gaps with $2h\ge n$ for each $h\in H$. Let $D_H$ contain the directions with **either** component in $H$. A direction in $D_H$ can be realized only at scale one because doubling its large component would exceed the board.

Each completed board has exactly $C_H=2\sum_{h\in H}(n-h)$ pairs of rows or columns with a gap in $H$, counting the two axes separately. Every direction in $D_H$ consumes at least one such pair. On a given axis, a fixed pair of coordinates identifies just one pair of rooks in a completed permutation. Consequently, different directions cannot consume the same axis pair. In particular, the score is at most $|D|-|D_H|+C_H$.

For $n=19$ there are 102 possible directions. Taking $H=\{13,16,17,18\}$ gives 44 directions in $D_H$ and only 24 available axis pairs. This gives an initial upper bound of $102-44+24=82$. It matters that we count either coordinate. For instance, $(13,14)$ uses gap 13 even though its larger coordinate is 14.

Suppose a partial placement has used $u$ such axis pairs and already realized $s$ distinct directions in $D_H$. Every additional direction in $D_H$ needs a pair that is still unresolved. The score of any completion is therefore at most

```math
|D|-|D_H| + s + C_H-u.
```

The same argument applies separately to every gap set in the source. A branch is discarded if any upper bound is strictly below the threshold. Equality is retained to preserve ties. At a full board the score is checked directly. The first program counts pending pairs from the vacant rows and columns. The second accumulates $u$ from the actual gaps between rooks as they are installed. Its four counters fit in separate bytes because each total is at most 48. Both programs use one bit per primitive direction, and 102 bits fit in an unsigned 128-bit word.

### Why the symmetry restrictions retain every class

Each search chooses an unoccupied row or column deterministically and branches over the free coordinates on the other axis. The only extra restrictions concern boundary rooks.

- In `rook19.cpp`, the lexicographically least image has the smallest possible first row among the eight images. Those eight candidate values, in zero-based coordinates, are the distances of the four boundary rooks from the two ends of their respective edges. The tests retain this least image.
- In `independent19.cpp`, choose a boundary rook closest to its edge midpoint. Move that edge to the left by a square symmetry and reflect if necessary so its row is at most 9. This orientation satisfies the second program's tests.

Ties can leave multiple orientations. Each program generates all eight images of each qualifying placement and stores the least one in a set. Counting the distinct images for each stored representative gives 24 placements directly, without assuming the symmetry theorem.
