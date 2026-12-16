# The near-diagonal theorem from order 32 to 262144

[near.cpp](near.cpp) checks the finite inequalities in [NearDiagonal.pdf](NearDiagonal.pdf) using possible direction labels. No board enumeration is needed.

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

Let $S$ be the largest pair count over all jumps. `single_jump` sorts the divisors of each $a^2$ and records when each pair first becomes possible. For odd $a$, the bound for $d=a$ also covers $d=2a$ because it starts earlier. Running maxima give $G$ and $S$ at every order.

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

If this falls short, the code verifies $n\le136$ and tests all $d>e$. Both endpoints of jump $d$ are in the excluded residue class, improving the second summand to $\lceil(n-\lceil n/A\rceil-l+2)/2\rceil$.

If needed, replace $2S+T$ by the exact duplicate count in the two possible numerator lists combined. Reduce each label and put the smaller entry first to identify reciprocals. Restricting to realized numerators can only decrease the duplicate count or leave it unchanged.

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

For $M>6(S-G+3)$ this exceeds $m-G$ since $K_*-M/2\ge M/6-2$. The code checks the remaining $M\le m$. If the bound falls short, it verifies $n\le70$ and counts the offsets satisfying the divisibility condition exactly.

The check uses integer arithmetic, including 64-bit divisors of $a^2$ and integer comparisons to round square roots up. This finite argument is separate from the Lean proofs.
