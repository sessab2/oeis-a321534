# How rare are optimal boards?

Let $B(n)$ be the number of placements attaining $M(n)$. A placement means a permutation, so there are $n!$ possibilities. Let $S$ be the score of a uniformly random placement, and put $\mu_n=\mathbb E S$.

**Theorem.** For $n\ge3$,
$$
 \frac{B(n)}{n!}\le
 \exp\left(-\frac{(M(n)-\mu_n)^2}{2(n-1)(n-2)^2}\right).
$$
In particular, for every sufficiently large $n$,
$$
 \boxed{B(n)\le n!\,e^{-n/3800}.}
$$

The conclusion is about the fraction of all boards that are optimal. This bound gives no monotonicity or exact formula for $B(n)$.

## Why the score concentrates

Exchange the rows of two rooks. Their mutual direction stays the same. All pairs missing both rooks stay in place. Of the remaining $2(n-2)$ pairs, each can introduce at most one direction and remove at most one. Hence the absolute change in the score is at most $2(n-2)$.

Reveal the permutation one column at a time, keeping track of the conditional expected score. Given the first $j-1$ columns, completions assigning two different possible rows to column $j$ correspond bijectively by swapping those rows. The two expected scores therefore differ by at most $2(n-2)$. The range of the next conditional expectation has at most this width. The last column is forced.

For clarity, a mean-zero variable $Z$ in an interval of width $w$ satisfies $\mathbb E e^{tZ}\le e^{t^2w^2/8}$. Indeed, the logarithm of the left side and its first derivative vanish at zero. Its second derivative is the variance under weights proportional to $e^{tZ}$, at most $w^2/4$ by measuring squared distance to the midpoint. Apply this argument conditionally to each increment of the revealed expectation. Iterating for $n-1$ increments gives
$$
 \mathbb E e^{t(S-\mu_n)}\le
 \exp\left(\frac{t^2}2(n-1)(n-2)^2\right).
$$
Markov's inequality and minimization over $t\ge0$ give the first bound because $\Pr(S\ge M(n))=B(n)/n!$.

## A numerical consequence

The shifted Lempel construction gives $M(n)>0.1811n^2$ eventually. The random-board calculation gives $\mu_n<0.158n^2$ eventually. Their difference is greater than $0.0231n^2$. Since $0.0231^2/2>1/3800$, substitution proves the exponential estimate.

The same calculation applies to all boards within $\delta n^2$ of the optimum for any fixed $0<\delta<0.0231$. Their fraction is eventually at most $\exp[-(0.0231-\delta)^2n/2]$. The proof supplies no practical order at which these asymptotic estimates start to hold. The companion note RookFluctuations.md gives additional arguments for matching fluctuation scales on both sides of the mean.
