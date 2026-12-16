# Computing both rook sequences at every order

Let $S(P)$ count the directions determined by a partial permutation board $P$. To obtain a direction, sort a pair's two absolute gaps and divide by their gcd. Write $M_n$ for the maximum score of a full board ([A321531](https://oeis.org/A321531)) and $B_n$ for the number of full boards attaining it ([A321532](https://oeis.org/A321532)).

**Theorem.** A single exact recurrence computes $(M_n,B_n)$ for any integer $n\ge1$, without a table of target values. It uses polynomial space. Given the established gap between the asymptotic maximum and the uniform mean in the companion research notes, its running time is

```math
O\!\left(n!\exp(-n/3718)\right).
```

This saves an exponential factor over visiting every permutation. The time bound is still superexponential in $n$. The constant in the exponent is an asymptotic guarantee with no claimed practical cutoff. Correctness at every finite order is independent of the asymptotic results.

## The recurrence

Suppose $P$ has $k$ rooks and $r=n-k$ entries are still free. At most

```math
E_n(r)=\binom n2-\binom{n-r}2=r(2n-r-1)/2
```

pairs can still contribute. Take $U(P)=S(P)+E_n(r)$, optionally reduced by any valid upper bounds for completions. Even if every new pair gives a different direction, no completion can score more than $U(P)$.

When $k<n$, choose any free column, or any free row, deterministically. Let $Z(P)$ be the $r$ allowed cells on this line. For an integer target $t$ define

```math
F_t(P)=
\begin{cases}
0 & U(P)<t,\\
1 & k=n\text{ and }U(P)\ge t,\\
\displaystyle\sum_{z\in Z(P)}F_t(P\cup\{z\}) & \text{otherwise}.
\end{cases}
```

Every completion has one rook on the chosen line, so the children partition the completions. At a full board $U(P)=S(P)$. Induction on $r$ proves that $F_t(P)$ counts precisely the completions with score at least $t$.

Evaluate $F_t(\varnothing)$ for decreasing integers starting at $U(\varnothing)$, stopping at the first positive value. Then

```math
(M_n,B_n)=\big(t,F_t(\varnothing)\big).
```

A target of zero always succeeds. For $n=1$ the answer is $(0,1)$. Even when the initial bound is exact, the recurrence counts all ties.

## Why few partial boards have to be expanded

Here descending from a proven upper bound is crucial. Every target actually tried satisfies $t\ge M_n$. Consequently every node that passes the upper-bound test has $S(P)\ge M_n-E_n(r)$. **Every one of its $r!$ completions** scores at least this much, since the old directions remain.

Let $\mu_n$ be the mean score of a uniform random board. For $n\ge3$ and any integer $1\le R\le n$, set

```math
p_R=\exp\!\left(
-\frac{[M_n-\mu_n-E_n(R)]_+^2}{2(n-1)(n-2)^2}
\right),\qquad [x]_+=\max(x,0).
```

At most $n!p_R$ permutations score at least $M_n-E_n(R)$. To see this, reveal their values in column order. Conditional means with two different choices in the next column differ by at most $2(n-2)$ because swapping those two values bijects the completions, preserving the swapped pair's own direction. The remaining $2(n-2)$ incident pairs can change the score by at most this number. The last value is forced. The conditional form of Hoeffding's lemma for the $n-1$ successive mean-zero increments of this martingale gives an exponential moment at most $\exp((n-1)(n-2)^2s^2/2)$ at parameter $s$. Optimizing the exponential tail bound gives the claimed inequality. This exposure order is only for the probability estimate. The algorithm may choose lines differently.

At each fixed depth, distinct expanded nodes have disjoint sets of completions, even when the chosen line depends on previous placements. For $r\le R$ the number of passing nodes is therefore at most $n!p_R/r!$. For $r>R$ the unrestricted bound is $n!/r!$. Summing proves that the number of passing nodes for any one target is at most

```math
n!\left(e p_R+\frac{2}{(R+1)!}\right).
```

All visited nodes other than the root are children of passing nodes. There are at most $n$ children per node, at most $1+\binom n2$ targets and polynomial work per node. A depth-first traversal stores only polynomially many pending siblings. Their states contain polynomially many bits, and even the final count fits in $O(n\log(n+1))$ bits.

Choose $R=\lceil n/\log n\rceil$ for $n\ge3$ using natural logarithms. Then $E_n(R)=o(n^2)$ and $\log((R+1)!)=(1+o(1))n$. The shifted Lempel construction in [Golomb.md](../research/Golomb.md) and the uniform mean proof in [Random.md](../research/Random.md) give

```math
\liminf M_n/n^2>0.181171418,
\qquad \lim \mu_n/n^2<0.157976241.
```

Hence the exponential rate in $p_R$ is eventually at least $(0.181171418-0.157976241)^2/2>1/3718$. The strict margin absorbs every polynomial factor. More generally, any positive asymptotic gap $\delta=\liminf (M_n-\mu_n)/n^2$ gives running time $O(n!e^{-c n})$ for every $0<c<\delta^2/2$. Neither the mean nor the asymptotic gap is needed to run the algorithm.

## A symmetry reduction with no list of representatives

Suppose $n\ge2$. In zero-based coordinates let $y_0$ be the row of the first column's rook. Each of the eight symmetries of the square gives a candidate for $y_0$. These eight numbers are the two distances from the boundary rook on each edge to the ends of that edge. A corner rook belongs to both incident edges and must be counted twice.

Let $m$ be the multiplicity of the minimum among the eight numbers. Keep only boards on which $y_0$ attains that minimum, and weight each retained board by $8/m$. As soon as an exposed boundary rook gives a smaller distance the branch can be dropped.

To see why the weight works, fix a target and let $T_m$ be the set of all qualifying boards with this multiplicity, and $C_m$ the subset retained. Count pairs $(P,g)$ with $P\in T_m$ and $g$ one of the eight symmetries such that $gP\in C_m$. For each $P$ there are exactly $m$ choices of $g$. For each $g$ the map $P\mapsto gP$ permutes $T_m$, yielding $|C_m|$ choices of $P$. Thus

```math
m|T_m|=8|C_m|.
```

The code computes $F_t(\varnothing)=\sum_{m=1}^8 8|C_m|/m$ by counting retained leaves in eight integer bins. Each division is exact even when a board has fewer than eight distinct images. In particular this optimization does not assume the all-orders asymmetry theorem. It simply removes nodes from the unweighted search, preserving the time bound.

## Optional bounds used in the code

Let $D$ be the set of primitive positive directions $(a,b)$ with $a\le b<n$. Fix any set $H$ of gaps between $\lceil n/2\rceil$ and $n-1$. Let $D_H$ consist of labels with at least one component in $H$. Write $D(P)$ for the labels already present. Let $C_H(P)$ count row pairs and column pairs at gaps in $H$ where at least one coordinate is free, counting the two axes separately. Then another valid bound is

```math
|D\setminus D_H|+|D(P)\cap D_H|+C_H(P).
```

Indeed, doubling a gap in $H$ is impossible. Any additional label in $D_H$ must therefore use an unresolved coordinate pair at that gap. A coordinate pair on one axis determines a unique pair of rooks in a full board, so distinct additional labels require distinct pairs.

The implementation takes the minimum of the pair bound, $|D|$ and up to six such bounds with the smallest values at the empty board. It streams the $2^{\lfloor n/2\rfloor}-1$ nonempty candidate sets in polynomial space. This preprocessing is asymptotically smaller than the stated time bound and can be omitted. Each new rook resolves exactly its pairs with the occupied coordinates on each axis. The code tracks the remaining counts with integer bit masks and Python's unbounded integers.

## Running the calculation

```sh
python3 rook_all.py 1 2 3 10 11 12
python3 check_all.py
python3 check_all.py --long
```

Use Python 3.9 or newer, with assertions enabled. The verifier checks all permutations directly with rational slopes up to order 9. It compares with independently recorded values for orders 10–12 and, with `--long`, orders 13–14. The main solver uses no recorded values. The argument above gives an exact algorithm for each requested input. The convergence of $M_n/n^2$ and a simple explicit expression for $B_n$ remain unresolved here.
