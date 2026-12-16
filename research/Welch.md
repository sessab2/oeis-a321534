# A lower bound from quarter-shifted Welch permutations

Let $M(n)$ denote A321531 at order $n$. A permutation of $0,\ldots,n-1$ places a rook in every column, with one in each row. Its score counts distinct primitive directions $(a,b)$ obtained by sorting the two absolute gaps of a pair of rooks and dividing by their gcd. The maximum score is $M(n)$.

**Theorem.** Define $z_+=\max(z,0)$ and

$$
h(x,y)=2(1-x)_+(1-y)_+-(1-2x)_+(1-2y)_+.
$$

Then

$$
\liminf_{n\to\infty}\frac{M(n)}{n^2}\ge W=\frac3{\pi^2}\int_0^1\int_0^1
\left[1-\prod_{k\ge1}(1-h(ku,kv))^2\right]\,du\,dv,
$$

where $0.175649974842<W<0.175649974843$. This gives a lower bound on the extremal problem. The constant $W$ itself is the limiting normalized score of the explicit family below.

## Construction and the two signs

Let $p$ tend to infinity through odd primes, $P=p-1$, $g$ any generator of $\mathbb F_p^\times$, and $t=\lfloor p/4\rfloor$. Write $[z]_p$ for the least nonnegative representative. Use

$$
\sigma(i)=[g^i+t]_p\quad (0\le i<P),\qquad \sigma(P)=t.
$$

This is a permutation of size $p$. Ignoring the final column changes its score by at most $P$.

Fix positive coprime $a<b<p$, and write $u=a/p,\ v=b/p$. For horizontal gap $ka$ and signed vertical gap $kb$, subtraction gives $g^i(g^{ka}-1)=kb$ in $\mathbb F_p$. The starting field value $g^i$ must therefore equal

$$
z_k=\frac{kb}{g^{ka}-1}\ \in\mathbb F_p.
$$

For gap $-kb$ it must equal $-z_k$. For the other orientation interchange $a,b$ to obtain $w_k=ka/(g^{kb}-1)$. Only $ka,kb<p$ can contribute. For any fixed number $K$ of scales we may discard the $O_K(p)$ pairs where some denominator vanishes. Indeed $P\mid ka$ holds for at most $k$ values of $a$ in the range, and likewise for $b$.

For $z=z_k$ put $s=(\log_g z)/P$, using the exponent in $[0,P)$, and $r=[z]_p/p$. Let $x=ku$, $y=kv$, initially with $x,y<1$. Up to boundary sets of measure zero, the limiting conditions for the positive sign are

$$
s\in[0,1-x),\qquad r+1/4\in[0,1-y)\pmod 1 .
$$

Indeed we need $i+ka<P$ and $[z+t]_p+kb<p$. For the negative sign we need the exponent of $-z$ and $[-z+t]_p\ge kb$. Thus the limiting intervals are

$$
s+1/2\in[0,1-x),\qquad r-1/4\in[0,1-y)\pmod 1 .
$$

The exponent shift follows from $g^{P/2}=-1$. The chosen row translation separates the two vertical intervals by half a turn as well. At finite $p$ the endpoints differ from these limits by $O_K(1/p)$.

For independent uniform $r,s$, the area of the union of the two rectangles is $h(x,y)$. Each has area $(1-x)(1-y)$ and the overlap lengths are $(1-2x)_+$ and $(1-2y)_+$. When either gap is too large the area is zero. The swapped orientation gives the same probability.

## Joint equidistribution

Fix $K$. As $(a,b)$ runs through coprime pairs with $1\le a,b<p$, consider $a/p,b/p$ and the $4K$ coordinates

$$
\left(\frac{[z_k]_p}p,\frac{\log_g z_k}{P},
\frac{[w_k]_p}p,\frac{\log_g w_k}{P}\right)_{1\le k\le K}.
$$

With weight $p^{-2}$ per pair, these points converge to $6/\pi^2$ times Lebesgue measure on the unit cube. Independence here follows from averaging over the candidate directions of a single board.

By Möbius inversion it suffices to restrict $a,b$ to multiples of any fixed $d$ and prove the assertion with density $1/d^2$. The normalized absolute contribution from divisors above $D$ is bounded by $\sum_{d>D}d^{-2}$. Restrict $a/p,b/p$ further to arbitrary fixed intervals. For the remaining coordinates use the Fourier criterion for uniform distribution. The zero frequency gives the ordinary count. We show that every fixed nonzero frequency gives $o(p^2)$.

### A nonzero frequency on a field value

Write $e_p(z)=\exp(2\pi i[z]_p/p)$ and $\chi(z)=\exp(2\pi i(\log_g z)/P)$, a character of order $P$. All factors involving logarithms separate into a function of $a$ times a function of $b$, since $\chi$ is multiplicative. Thus the sum has the form

$$
\sum_{a,b}\alpha_a\beta_b\, e_p\big(bF(g^a)+aG(g^b)\big),
\qquad
F(X)=\sum_{k=1}^K\frac{k c_k}{X^k-1},
$$

where $G$ has the analogous form and the weights have modulus at most one. Here $c_k$ is the integer frequency on $[z_k]_p/p$. The interval and divisibility restrictions and the discarded indices are included in the weights. At least one coefficient vector is nonzero. After interchanging variables suppose it is the one defining $F$. For all sufficiently large $p$, $F$ has a pole at a primitive $k$th root of unity in the algebraic closure, where $k$ is the largest active index. Its degree is bounded in terms of $K$, and it is regular at zero.

The graph $A=\{(a,F(g^a))\}$ in $\mathbb F_p^2$ has additive energy $O_K(p^2)$, meaning that the sum of the squared multiplicities of its differences is $O_K(p^2)$. To see this, a specified difference in the first coordinate allows at most two integer differences $j$ between the exponents. The second difference then has the form $F(g^j X)-F(X)$ with $X=g^a$. Unless this rational function is constant, any prescribed value has $O_K(1)$ preimages. A constant must be zero by evaluation at zero. In that case multiplication by $g^j$ permutes the finite, nonempty set of nonzero poles of $F$. There are $O_K(1)$ such multipliers, hence $O_K(1)$ exceptional integer differences in the available range. Each contributes at most $p$ copies of a single vector. This proves the energy bound.

For $\xi\in\mathbb F_p^2$ let $H(\xi)=\sum_{v\in A}\alpha_{v_1} e_p(\xi\cdot v)$. Orthogonality gives $\sum_\xi|H(\xi)|^4\le p^2 E(A)=O_K(p^4)$. The vectors $(G(g^b),b)$ are distinct. Hölder's inequality now bounds the double sum by $O_K(p^{3/4}p)=o(p^2)$.

### Only logarithmic frequencies

Let the frequencies of $(\log_g z_k)/P$ be $r_k$ and those of $(\log_g w_k)/P$ be $s_k$. Suppose some $r_k$ is nonzero, interchanging $a,b$ if necessary. Up to a constant, the double sum factors, and its $a$-factor is

$$
\sum_a \chi(a)^{\sum s_k}\,\chi(R(g^a)),\qquad
R(X)=\prod_{k=1}^K(X^k-1)^{-r_k}.
$$

Write $a=dm$ and take differences of initial segments to impose the interval restriction. We need $\sum_{m\le N}\nu(m)B(m)=o(p)$ for $N\le p/d$, with $\nu(m)=\chi(m)^{\sum s_k}$ completely multiplicative and $B(m)=\chi(R(g^{dm}))$. Define values at exceptional arguments to be zero. For large $p$ the relevant indices are less than $p$.

For any two fixed distinct primes $l>j$ we have

$$
\sum_{m\le N/l} B(lm)\overline{B(jm)}=O_{K,d,l,j,r}(\sqrt p\log p).
$$

In fact, complete the interval in the cyclic exponent group modulo $P$. Its normalized Fourier coefficients have total absolute value $O(\log p)$ by the geometric-series bound. The Fourier mode $\exp(2\pi i h m/P)$ equals $\chi(X^h)$ under $X=g^m$. Thus each complete sum, up to a bounded number of exceptional arguments, is

$$
\sum_{X\in\mathbb F_p^\times}
\chi\left(X^h R(X^{dl})/R(X^{dj})\right)
$$

for some integer $h$. For the dilate correlation let $k$ be the largest index with $r_k\ne0$. At a primitive $(dlk)$th root of unity the displayed rational function has order $-r_k$, since every other factor has smaller exponent. For sufficiently large $p$ this order is nonzero modulo $P$. Replace all factor exponents by their residues modulo $P$ to get a polynomial inducing the same character values outside the exceptional set. It has boundedly many **distinct** roots, independently of $h,p$, and cannot be a constant times a $P$th power. For such a polynomial with $q$ distinct roots over the algebraic closure, the multiplicative Weil bound on the complete sum is $(q-1)\sqrt p$. Thus our sums are $O_{K,d,l,j,r}(\sqrt p)$ uniformly in $h$.

For completeness, a short Kátai argument finishes the proof even though the sequences vary with $p$. Fix a finite set $\mathcal P$ of primes and put $J=\sum_{l\in\mathcal P}1/l$, $\omega(m)=\sum_{l\in\mathcal P}1_{l\mid m}$. Expanding the square gives $\sum_{m\le N}(\omega(m)-J)^2\le NJ+O_{\mathcal P}(1)$. Also

$$
\sum_{m\le N}\omega(m)\nu(m)B(m)=
\sum_{t\le N}\nu(t)\sum_{\substack{l\in\mathcal P\\ l t\le N}}\nu(l)B(lt).
$$

Cauchy–Schwarz and the preceding correlation bound make the right side at most $N\sqrt J+o_{\mathcal P}(p)$ in modulus. The diagonal contributes at most $NJ$ inside the second moment, and the off-diagonal terms contribute $o_{\mathcal P}(p)$. Replacing $\omega$ by $J$ costs at most another $N\sqrt J+o_{\mathcal P}(p)$ by the variance estimate. Divide by $J$ and let $J$ grow after $p$ tends to infinity, using divergence of the reciprocal prime sum. The $a$-factor is $o(p)$, completing the Fourier proof.

## From the cube to the score

For fixed $K$ the union of the directional tests has boundary of measure zero. Conditional on $u,v$, the limiting cube measure gives independent coordinate pairs for the two orientations and for each scale. The coverage probability is therefore $1-\prod_{k=1}^K(1-h(ku,kv))^2$. We count $a<b$ once, so symmetry changes the density factor $6/\pi^2$ on the triangle to $3/\pi^2$ on the full square. The single diagonal direction contributes at most one. Scales beyond $K$ can add only directions with $b<p/(K+1)$, hence at most $O(p^2/(K+1)^2)$ more. Let $K$ increase to obtain $W$.

By the prime number theorem every fixed $0<\varepsilon<1$ gives primes in $((1-\varepsilon)n,n]$ for all sufficiently large $n$. Thus the largest prime $p\le n$ has $p/n\to1$. Extend the placement to order $n$ by adding diagonal rooks, preserving its old directions. This proves the claimed liminf.

## Which translations are best in this family?

The proof also identifies the optimal limiting row translations. Allow $t/p\to\beta$ and an arbitrary cyclic shift of the exponents $i\mapsto i+c_p$ modulo $P$. An exponent shift simply translates every horizontal interval by the same amount. Along any subsequence with $c_p/P$ convergent, the two horizontal intervals still differ by a half-turn and their overlap is unchanged. Compactness gives the same conclusion for arbitrary exponent shifts.

Write $\delta=\operatorname{dist}(2\beta,\mathbb Z)\in[0,1/2]$. The vertical overlap for $0<y<1$ is now

$$
(1-y-\delta)_+ + (\delta-y)_+ .
$$

It is minimized at $\delta=1/2$. Thus each orientation at each scale covers at most as much area as for the quarter shift, and the independent union has the same ordering. If $\delta<1/2$, consider $0<u<1/2<v<1-\delta$. The horizontal overlap for the first orientation is positive, and its vertical overlap is strictly above the minimum. The other orientation has coverage $2(1-u)(1-v)<1$, and no larger scale fits. The score constant is therefore strictly smaller. Among convergent row shifts, equality holds precisely for $\beta=1/4$ or $3/4$ modulo one.

## Exact evaluation

The script `welch_check.py` integrates the first $K$ factors by rational polynomial arithmetic on rectangles cut at $1/k$ and $1/(2k)$ for $1\le k\le K$. For the tail put $m=\lfloor(K+1)/2\rfloor$. Further coverage is confined to $[0,1/(K+1)]^2$. On that square $1-h(ku,kv)=2k^2uv$ for $k\le m$, so the unscaled error in the integral is bounded by

$$
\int_0^{1/(K+1)}\int_0^{1/(K+1)}\prod_{k=1}^m(2k^2uv)^2\,du\,dv
=\frac{(2^m(m!)^2)^2}{(2m+1)^2(K+1)^{4m+2}}.
$$

At $K=12$ this yields the stated enclosure using rational bounds on $\pi$ from `uniform_check.py`.

The external estimates used here are the [multiplicative Weil bound, Theorem 3.7](https://people.cs.uchicago.edu/~laci/papers/span1.pdf#page=14) and the [prime number theorem, DLMF 27.12](https://dlmf.nist.gov/27.12).
