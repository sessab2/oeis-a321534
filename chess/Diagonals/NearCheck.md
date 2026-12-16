# The near-diagonal theorem from order 32 to 262144

This is the finite part of the proof in [NearDiagonal.pdf](NearDiagonal.pdf). The check uses inequalities for possible direction labels. It never enumerates the placements. Run [near.cpp](near.cpp) with a C++17 compiler.

```sh
c++ -std=c++17 -O3 near.cpp -o near
./near
```

The expected line is `All three arithmetic bounds passed for 32 <= n <= 262144.` A failed inequality stops the check even when assertions are disabled.

## A common target and a bound for one jump

Write $m=\lfloor n/2\rfloor$, $l=\lfloor n/16\rfloor$ and $G=\max_{a\le m}\#\{t:a<t\le m,\ t\mid a^2\}$, using positive integers. Equation (1) for the odd member of $n,n+1$ gives $B(n)\le m-G$. In each branch it suffices to reach $m-G$ unless the argument already gives $B(n)$ directly.

For jump $d$, a possible numerator $u$ satisfies

$$
0\le u\le 2(n-1)-d,\qquad u\equiv d\pmod 2,\qquad u\ne d.
$$

Indeed $u=d$ would use a moved column. Two different positive numerators coincide in direction only if their product is $d^2$. Count such pairs by their larger member. For odd $d=a$ this member is an odd divisor $t>a$ of $a^2$ with $n\ge1+(t+a)/2$. For even $d=2a$ the larger member is $2t$ with $t>a$ dividing $a^2$ and $n\ge1+t+a$.

Let $S$ be the maximum of these pair counts over all jumps. The routine `single_jump` sorts divisors of each $a^2$ and records when the successive savings or losses first become possible. For odd $a$ the bound for $d=a$ covers $d=2a$ as well, because it starts earlier. Taking running maxima gives $G$ and $S$ at every order.

## Two distinct jumps

For $l<3$ there is at most one swap. Otherwise take jumps $d>e$ and $A=d/\gcd(d,e)$. As in the paper, keep all fixed columns for $e$ and only those outside the forbidden residue class for $d$. The corresponding possible numerator sets have the restrictions above, with $u\not\equiv d\pmod{2A}$ for $d$. Direct coincidences are excluded. Within each jump, at most $S$ labels are lost to reciprocal coincidences.

Let $T$ bound the number of remaining pairs $uv=de$ across these two sets. For $n\le3072$, `two_jumps` enumerates them. For each $d,u$ it suffices to try multiples $e$ of $u/\gcd(d,u)$ smaller than $d$. Each pair is possible starting at order

$$
1+\max\{d,(d+u)/2,(e+v)/2\}.
$$

Sorting these thresholds for each pair of jumps and taking running maxima bounds $T$ for every order. For larger orders take $T=9\lceil\sqrt n\rceil$ by the divisor bound in the paper.

Each numerator comes from at most two columns. The first lower bound checked is

$$
\lceil(n-l)/2\rceil + \lceil(m-l)/2\rceil -2S-T.
$$

If it falls short, the code verifies that $n\le136$ and checks all pairs $d>e$. The second summand improves to $\lceil(n-\lceil n/A\rceil-l+2)/2\rceil$ because both moved columns at the ends of jump $d$ are in the excluded residue class. If necessary, replace $2S+T$ by the exact number of duplicate labels in the combined possible numerator lists. Restricting a list to realized numerators cannot increase its number of duplicates. Labels are reduced fractions, identifying reciprocals by putting the smaller entry first.

## Equal jumps

In the overlapping case with a missing long value, the spread $w$ is at least $\lceil(m+2)/3\rceil$, since $M\ge m+1$. On the longer side of the extreme midpoint there are at least $\lfloor(n-1+w)/2\rfloor+1$ columns with distinct numerators. One moved endpoint of the extreme swap is on the other side. Thus the check uses

$$
\lfloor(n-1+w)/2\rfloor+2-l-S.
$$

In the disjoint case, the constant word, complete list and alternating word with even $d$ are already covered in the paper. Otherwise put

$$
K_* = \max\{\lfloor M/2\rfloor,\lceil 2M/3\rceil-2\}.
$$

The nonperiod estimate gives at least $K_*$ long values for $p\ge3$. For $p=2$ and odd $d$ we count $\lfloor M/2\rfloor$ long values together with the extra even short values, again at least $K_*$ labels before reciprocal losses.

As in the paper a loss at offset $h$ requires $2h^2/(d+2h)$ to be an integer. This expression is strictly increasing, with $1\le h\le M-1$. Thus the lower bound is

$$
\lceil d/2\rceil+K_*-W,\qquad
W=\min\left(S,\left\lfloor\frac{2(M-1)^2}{n+M-2}\right\rfloor\right).
$$

For $M>6(S-G+3)$ this is already greater than $m-G$ because $K_*-M/2\ge M/6-2$. The code checks every smaller $M\le m$. If this bound falls short the program verifies $n\le70$ and replaces $W$ by the actual number of offsets satisfying the divisibility condition.

All computations use integers. In particular the divisors of $a^2$ use 64-bit arithmetic and the square root bound is rounded up by integer comparisons. This is a reproducible computer-assisted proof of the finite inequalities. It is separate from the Lean sources for other results.
