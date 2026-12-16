# Fluctuations of rook scores and the rarity of optimal boards

Let $S_n$ be the number of distinct rider directions in a uniform random permutation board of order $n$. A direction is the sorted pair of absolute gaps divided by their gcd. Write $\mu_n=\mathbb E S_n$, $M_n=\mathrm{A321531}(n)$ and $B_n=\mathrm{A321532}(n)$.

**Theorem.** There are absolute constants $C,c>0$ such that, for all sufficiently large $n$, every $1\le t\le c\sqrt n$ and either sign $\sigma\in\{-1,1\}$,
$$
 e^{-C t^2}\ \le\
 \Pr\big(\sigma(S_n-\mu_n)\ge t n^{3/2}\big)
 \ \le\ e^{-t^2/2}.
$$
In particular $\operatorname{Var} S_n=\Theta(n^3)$, $M_n-\mu_n=\Omega(n^2)$ and $B_n\le n!\, e^{-\Omega(n)}$. The last bound also holds for all boards within $\epsilon n^2$ of optimality for some fixed $\epsilon>0$.

The following finite bound is useful with any independent estimates, for $n\ge3$.
$$
 B_n\le n!\exp\left(-\frac{(M_n-\mu_n)^2}{2(n-1)(n-2)^2}\right).
$$
Using the separate estimates $\liminf M_n/n^2>0.1811$ from the shifted Lempel construction and $\limsup\mu_n/n^2<0.158$ from the uniform integral, we obtain **$B_n\le n!\,e^{-n/3800}$ eventually**, since $(0.1811-0.158)^2/2>1/3800$. The qualitative theorem does not require these numerical estimates.

## 1. The upper bound

Swapping two entries can change only directions from the two moved rooks to other rooks, since their mutual direction stays fixed. Thus the score changes in absolute value by at most $2(n-2)$. Expose the permutation successively. Completions with different choices for the next entry are in bijection under a single swap, so each conditional range of the Doob martingale has width at most $2(n-2)$. There are $n-1$ nontrivial exposures. The bounded-difference inequality gives the upper bound for a deviation $s$ on either side as $\exp(-s^2/[2(n-1)(n-2)^2])$. Taking $s=M_n-\mu_n$ proves the finite count bound.

## 2. Block conditioning and a uniform estimate for the mean

Partition each axis into a fixed number $m$ of consecutive blocks of sizes $b_i=n/m+O(1)$. Fix a nonnegative integer matrix $N=(N_{ij})$ with these row and column margins. Condition on having exactly $N_{ij}$ rooks in each block pair. Constants below are uniform when $N_{ij}\ge c_0 n$ for a fixed $c_0>0$. Divide the unit interval into lengths $b_i/n$ and define the density $f_N=nN_{ij}/(b_i b_j)$ on the corresponding rectangles. Extend densities by zero outside the square.

For positive $u<v\le1$ put
$$
 C_f(s,t)=\int_{\mathbb R^2} f(x,y) f(x+s,y+t)\,dx\,dy,
$$
$$
 \lambda_f(u,v)=\sum_{k\ge1}\big[C_f(ku,kv)+C_f(ku,-kv)+C_f(kv,ku)+C_f(kv,-ku)\big],
$$
$$
 G_n(f)=\sum_{1\le a<q<n,\ (a,q)=1}
 \left(1-e^{-\lambda_f(a/n,q/n)}\right).
$$

**Mean estimate.** Uniformly in the allowed matrices,
$$
 \mathbb E[S_n\mid N]=G_n(f_N)+O(n).
$$
The same result with $m=1$ gives $\mu_n=G_n(1)+O(n)$. Direction $(1,1)$ affects the error by at most one.

To prove it, fix a primitive direction $(a,q)$ with $a<q$. Write $K=\lfloor(n-1)/q\rfloor$ and let $X$ count its occupied cell pairs. Each cell has at most $8K$ candidate neighbors. Represent the conditioned board by $N_{ij}$ distinct labels assigned to block pair $(i,j)$. Independently in each column block, assign that block's labels uniformly bijectively to its columns. Do the same independently in each row block for the rows. Each board arises from exactly $\prod N_{ij}!$ assignments. The probability of two specified compatible cells being occupied equals the product of their $f_N$ values divided by $n^2$, times $1+O(1/n)$. Indeed the numbers of available labels and coordinate slots for the second cell differ by at most one from their original values. Summing the products is exactly the integral defining $\lambda_{f_N}(a/n,q/n)$, since the shifts align with the grid of unit cells rescaled to side $1/n$. Consequently
$$
 \lambda:=\mathbb E[X\mid N]=\lambda_{f_N}(a/n,q/n)+O(K/n).
$$

Here and below probabilities in this step are under the block condition. Choose a candidate cell pair $e$ independently of the initial assignments, with probability proportional to its occupancy probability. Statements about independence of the recorded slots below are conditional on the choice of $e$. Couple the board to a board conditioned to occupy $e$ as follows. For the two cells take any prescribed distinct labels from their respective block pairs. In each coordinate bijection, put the prescribed labels into their target slots by swaps, fixing one target at a time. The resulting assignments are uniform subject to the prescriptions. This follows by undoing the swaps in reverse order, since each prescribed label's previous slot is uniform among the then-unlocked slots and independent of the final assignment. Relabeling within each block pair shows that the resulting board has the required conditional law.

Let $X^*$ be the resulting count. We claim
$$
 \Pr(X^*\ne X+1)=O(K/n).
$$
Before the change each prescribed label has expected incident count $O(K/n)$. Indeed, conditional on its position, each other label occupies any specified cell with probability $O(n^{-2})$. This argument also applies to the original occupant of any target slot by conditioning on its identity and position. These labels include every label whose coordinates can change. After the change each prescribed label has expected incident count $O(K/n)$ apart from the forced pair. Any other changed label now occupies, on at least one axis, a slot recorded as a previous slot during the swaps. There are at most four recorded slots, each independent of the final assignment and uniform on a set of $\Omega(n)$ slots. The sum of all incident counts on either axis is $2X^*$, with $\mathbb E X^*=O(K)$ since all unforced pairs of labels have probability $O(K/n^2)$ of realizing the direction. Thus the expected number of other affected incidences is $O(K/n)$. If none of the exceptional incidences occur, the count increases by exactly one. This proves the claim.

By construction $\mathbb E[Xg(X)]=\lambda\mathbb E[g(X^*)]$. For $j\ge1$ take
$$
 g(j)=\int_0^1 z^{j-1}e^{-\lambda z}\,dz,\qquad g(0)=0.
$$
Integration by parts gives $\lambda g(j+1)-j g(j)=\mathbf 1_{j=0}-e^{-\lambda}$ for $j\ge0$, and $0\le\lambda g(j)\le1$. It follows that
$$
 |\Pr(X=0)-e^{-\lambda}|\le\Pr(X^*\ne X+1)=O(K/n).
$$
The mean approximation adds another $O(K/n)$ since the exponential on negative arguments is 1-Lipschitz. Summing over fewer than $q$ choices for $a$ at each $q$ costs $O(n)$ in total. This proves the mean estimate.

## 3. An explicit nonzero first variation

Take $m=32$. Let $h$ be symmetric under $x\mapsto1-x$, equal to $1$ on $[0,1/32)$, $-1$ on $[1/32,1/16)$ and zero on the remaining part of $[0,1/2]$. Endpoint conventions do not matter. Set
$$
 f_\theta(x,y)=1+\theta h(x)h(y)\quad (0\le x,y\le1),\qquad |\theta|\le1/2.
$$
Both marginals are uniform. Write $H(u)=\int_0^u h(x)\,dx$ on $[0,1]$, zero elsewhere. It satisfies $H(1-u)=-H(u)$. For $0<u,v<1$ put
$$
 \Lambda(u,v)=4\sum_{k\ge1}(1-ku)_+(1-kv)_+.
$$
Differentiating the correlations at zero gives
$$
 \left.\partial_\theta\lambda_{f_\theta}(u,v)\right|_0
 =8\sum_{k\ge1}H(ku)H(kv).
$$
Indeed each signed shift contributes two copies of the product because the integrals of $h$ over either end interval of length $1-s$ equal $-H(s)$.

Write $F_n(\theta)=G_n(f_\theta)/n^2$. Uniformly on the given parameter interval, $|F_n''|=O(1)$. This follows termwise from $\lambda_{f_\theta}\ge\Lambda/4$, $|\partial_\theta\lambda_{f_\theta}|\le 3\Lambda$ and $|\partial_\theta^2\lambda_{f_\theta}|\le2\Lambda$, since $(3\Lambda+9\Lambda^2)e^{-\Lambda/4}$ is bounded. The primitive lattice Riemann sum then gives
$$
 \lim_{n\to\infty} F_n'(0)=\frac{24}{\pi^2}
 \int_{[0,1]^2} H(u)H(v) W(u,v)\,du\,dv,
 \qquad
 W(u,v)=\sum_{k\ge1} k^{-2} e^{-\Lambda(u/k,v/k)}.
$$
To check the limit, the original derivative integrand is bounded and continuous away from the origin. Inclusion-exclusion over common divisors gives the usual density $\sum_{d\ge1}\mu(d)/d^2=6/\pi^2$ by dominated convergence on the rescaled Riemann sums. Symmetry replaces the triangle by half the square. Rescaling each summand by $k$ gives the displayed integral, with absolute convergence by $\sum k^{-2}<\infty$.

This integral is strictly negative. For $0<u,v<1/16$,
$$
 W(u,v)\le 2e^{-8},\qquad W(1-u,1-v)\le1+e^{-1},
 \qquad W(u,1-v), W(1-u,v)\ge e^{-1/4}.
$$
For the first bound use the first eight summands of $\Lambda$, each at least one. For the second, when $k\ge2$ the first summand of $\Lambda((1-u)/k,(1-v)/k)$ is at least one. For each cross term keep $k=1$ in $W$ and use $\Lambda(u,1-v)=4(1-u)v$. Since $2e^{-8}+1+e^{-1}<2e^{-1/4}$, reflecting the four rectangles supporting $H(u)H(v)$ onto the lower left proves the sign.

Hence there exist $d,\eta>0$ such that, for large $n$, $0<r\le\eta$ and either sign $\sigma$,
$$
 \sigma\,[G_n(f_{-\sigma r})-G_n(1)]\ge d r n^2.
$$

## 4. Counting the tilted boards

Take balanced integer block lengths $b_i$ as above. For a fixed $|\theta|\le\eta\le1/2$ let
$$
 T_{ij}=n\int_{I_i\times I_j} f_\theta(x,y)\,dx\,dy
$$
where $I_i$ are the actual intervals of length $b_i/n$. This matrix has the required integer margins. Choose the first $(m-1)^2=:D$ entries in the upper left square independently as integers within $\sqrt n$ of their targets, then fill in the last row and column from the margins. This gives $\Omega(n^{D/2})$ distinct matrices, all within $O(\sqrt n)$ entrywise of $T$, with all entries $\Omega(n)$.

Their densities satisfy $\|f_N-f_\theta\|_1=O(n^{-1/2})$ since moving the finitely many interval boundaries by $O(1/n)$ affects only that much area. Boundedness of both densities gives an error $O(n^{-1/2})$ per correlation uniformly in the shift. As $\sum_{q<n}q(n/q)=O(n^2)$, the mean estimate yields
$$
 \mathbb E[S_n\mid N]=G_n(f_\theta)+O(n^{3/2}).
$$
This error is uniform over the parameter and the matrices.

Stirling's formula gives the exact probability and a uniform lower bound
$$
 \Pr(N)=\frac{\prod_i (b_i!)^2}{n!\prod_{ij}N_{ij}!}
 \ \ge\ c_1 n^{-D/2}\exp\left[-n\sum_{ij}p_{ij}\log(p_{ij}/q_{ij})\right],
 \qquad p_{ij}=N_{ij}/n,\quad q_{ij}=b_i b_j/n^2.
$$
Here $q_{ij}$ is bounded away from zero, and $|p_{ij}-q_{ij}|=O(|\theta|+n^{-1/2})$. The sum is at most $\sum (p_{ij}-q_{ij})^2/q_{ij}=O(\theta^2+1/n)$ by $\log x\le x-1$. Summing over all these matrices cancels the polynomial factor, giving total probability at least $c_2 e^{-C_2 n\theta^2}$.

Under each such condition the label construction has fewer than $2n$ nontrivial permutation exposures. Swapping two coordinate slots changes the score by at most $2(n-2)$. The argument in Section 1 therefore bounds either conditional tail at distance $s$ from its own mean by $\exp(-s^2/(4n^3))$.

Choose $\theta=-\sigma A t/\sqrt n$ for a sufficiently large fixed $A$, with $1\le t\le(\eta/A)\sqrt n$. By Section 3 and the uniform error bound, for every matrix just counted,
$$
 \sigma(\mathbb E[S_n\mid N]-\mu_n)\ge3 t n^{3/2}.
$$
The desired deviation then holds conditionally with probability at least $1-e^{-t^2}$. Multiplying by the total probability above proves the asserted lower bound after adjusting $C$. Taking $t=1$ gives the variance lower bound, and integration of the upper tail gives the matching upper bound. Taking $t=(\eta/A)\sqrt n$ on the positive side gives the quadratic gap, which combined with Section 1 proves exponential rarity.
