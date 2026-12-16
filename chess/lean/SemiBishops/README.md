# Semi-bishops and permutation cycles

On an $n\times n$ board, each nonattacking placement of $k$ semi-bishops corresponds to a parity-preserving permutation of $2n+1$ symbols with $2n+1-k$ cycles, and vice versa. [Lean](Semibishops.lean) proves this for $n\ge1$ and $0\le k\le2n-1$. Taking $k=n$ gives Peter Luschny’s conjecture in [A187235](https://oeis.org/A187235).

## The correspondence

A semi-bishop can attack along one family of diagonals. Their lengths, in increasing order, are $1,1,2,2,\ldots,n-1,n-1,n$. For each symbol from 3 through $2n+1$ the number of earlier symbols of its own parity gives exactly the corresponding diagonal length.

Start with two singleton cycles. An empty diagonal introduces a singleton. A piece in the $j$th square of a diagonal inserts the new symbol after the $j$th earlier symbol of its own parity. To recover the board, remove the symbols in decreasing order. Each non-singleton has a unique predecessor. A placement with $k$ pieces creates $k$ fewer cycles than the all-empty placement.

## What Lean verifies

Symbols and square coordinates in the file start at zero. Relabeling every symbol by adding one preserves the condition that a symbol and its image have the same parity. Squares with the same coordinate sum lie on an attacking diagonal.

* `Board n k` is a set of $k$ occupied squares, each inside the board, with at most one on each attacking diagonal. A duplicate-free list certifies its size. The list order is immaterial.
* `IsPerm m p` requires an injective and surjective function on the natural numbers fixing every number from $m$ onward and preserving parity. The count `cycles m p` counts the least members of the components of $i\mapsto p(i)$ among the first $m$ symbols.
* `pack`, `unpack`, `draw_injective` and `draw_surjective` establish the correspondence between actual square sets and insertion instructions.
* `run_injective`, `run_surjective` and `accounting` prove reversibility and the relation between insertions and cycle counts.
* `placements_and_cycles` and `oeis_A187235` give the bijections. `count_all` and `oeis_count` show that each side has a duplicate-free complete enumeration of the same prescribed length.

## Computing the sequence

Let $C(m,k)$ count insertion instructions on $m$ symbols with $k$ nonsingleton insertions. Symbol $m+1$ can start a cycle or follow any of $\lfloor m/2\rfloor$ earlier symbols of its parity. Hence

$$
C(m+1,k+1)=C(m,k+1)+\lfloor m/2\rfloor C(m,k).
$$

The initial conditions are $C(m,0)=1$ and $C(0,j)=0$ for $j>0$. The answer is $C(2n+1,n)$. Theorem `eval_correct` certifies the implementation `evalA187235`, which retains a single row of the recurrence. Examples at orders 1 through 5 give $1,5,51,769,15345$.

## Reproduction

Use Lean 4.24.0 with its bundled standard library. The first command checks all proofs, including the numerical recurrence. The second also runs examples and independent arithmetic with Python 3.9 or later.

```sh
lean -DwarningAsError=true Semibishops.lean
python3 -B verify.py
```

Set `LEAN` to choose the executable. The checker compares [Examples.lean](Examples.lean) with [examples.txt](examples.txt), tests the unsigned Stirling formula through order 100 and enumerates square sets through order 4.

The [five audited theorems](build.txt) use only `propext`, `Classical.choice` and `Quot.sound`.

Václav Kotešovec introduced A187235. The OEIS entry already records an equivalent Stirling number formula. This AI-assisted proof is for independent review and makes no claim of priority or external acceptance.
