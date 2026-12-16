# An optimized upper bound for the number of rook directions

Let $M(n)$ be the maximum number of distinct directions between $n$ nonattacking rooks on an $n$ by $n$ board, as in [OEIS A321531](https://oeis.org/A321531). A direction is the pair of positive coordinate gaps, divided by their greatest common divisor and sorted in increasing order. For instance, gaps $(6,4)$ give direction $(2,3)$.

We prove

$$
\limsup_{n\to\infty}\frac{M(n)}{n^2}\le c,
\qquad
0.22361540095852\le c\le 0.22361540095904.
$$

The constant $c$ is the exact asymptotic value of the **best single gap-set bound** defined below. The parity argument in the next note proves strict separation from this constant. The proof gives a rapidly converging series for $c$ and a short [verifier](check_upper.py) for the decimal enclosure.

## 1. Counting gaps on either axis

Put

$$
\mathcal D_n=\{(a,q):1\le a\le q<n,\ \gcd(a,q)=1\}.
$$

Choose any set $H\subseteq\{\lceil n/2\rceil,\ldots,n-1\}$. A direction with either component in $H$ has to occur at its primitive scale. Doubling that component would take a pair of rooks off the board. Thus some pair of columns or some pair of rows at a gap in $H$ must witness it. A particular pair of columns determines its two rooks, and the same holds for rows.

For each such direction present, choose one witness and one qualifying axis. Distinct directions use distinct pairs on their chosen axes. For each gap $h$ there are $n-h$ pairs on each axis. Allowing all remaining directions gives

$$
M(n)\le U_n(H)
=2\sum_{h\in H}(n-h)
+\#\{(a,q)\in\mathcal D_n:a\notin H,\ q\notin H\}.
$$

The smaller component matters. For example, with $n=19$ and $H=\{13,16,17,18\}$, there are $12$ pairs per axis at the selected gaps and $58$ directions avoiding both components of $H$. The bound is $82$. A direction like $(13,14)$ consumes a selected pair even though $14\notin H$.

Write $U_n=\min_H U_n(H)$. We will prove $U_n/n^2\to c$. As a baseline, if $H$ consists of all integers at least $tn$ with $1/2\le t\le 1$, the limiting bound is $(1-t)^2+3t^2/\pi^2$ by the density of coprime pairs. Its minimum is $3/(\pi^2+3)$, about $0.2331074$. We can do better by varying the cutoff according to the prime divisors of the gap.

## 2. Truncate the coprimality test

Fix an integer $P\ge2$. Replace the gcd test in $U_n(H)$ by the requirement that no prime $p\le P$ divides both components. Denote the relaxed expression by $U_{n,P}(H)$ and its minimum by $U_{n,P}$. Uniformly in $H$,

$$
0\le U_{n,P}(H)-U_n(H)
\le\sum_{p>P}\left\lfloor\frac{n-1}{p}\right\rfloor^2
\le\frac{n^2}{P}.
$$

Indeed, each extra pair has a common prime factor above $P$, and $\sum_{k>P} k^{-2}\le 1/P$. The same error bounds the difference of the minima.

Classify each positive integer by the set $A$ of primes up to $P$ that divide it. By periodicity and the Chinese remainder theorem, class $A$ has density

$$
d_A=\prod_{p\in A}\frac1p
\prod_{\substack{p\le P\\p\notin A}}\left(1-\frac1p\right),
$$

where products indexed by $p$ run over primes. Its count in any interval differs from the interval length times $d_A$ by $O_P(1)$. Two classes pass the relaxed test exactly when they are disjoint.

For a fixed number $r_A$ of selected gaps in each class, the count of remaining directions depends only on those numbers. Hence we should select the $r_A$ largest eligible gaps in each class to minimize the cost. Set $w_A=r_A/(nd_A)$. The $j$th largest gap in class $A$ below $n$ is $n-j/d_A+O_P(1)$. The normalized cost of the selected gaps in that class is therefore

$$
\frac{2}{n^2}\sum_{j=1}^{r_A}\left(\frac{j}{d_A}+O_P(1)\right)
=d_Aw_A^2+O_P(1/n).
$$

The number of integers left in class $A$ is $nd_A(1-w_A)+O_P(1)$. We may count ordered pairs and divide by two, with only $O(n)$ error from the diagonal. The feasible values of $w_A$ have mesh $1/(nd_A)$ and upper endpoint $1/2+O_P(1/n)$. All errors here are uniform for fixed $P$. The finite optimization thus tends to a minimum on a cube,

$$
\lim_{n\to\infty}\frac{U_{n,P}}{n^2}=c_P
=\min_{0\le w_A\le1/2}
\left(
\sum_A d_Aw_A^2+
\frac12\sum_{A\cap B=\varnothing}d_Ad_B(1-w_A)(1-w_B)
\right).
$$

As $P$ increases, $c_P$ decreases weakly and is nonnegative. Let $c=\lim_{P\to\infty}c_P$. The uniform truncation estimate puts both the lower and upper limits of $U_n/n^2$ in $[c_P-1/P,c_P]$ for every $P$. This proves convergence to $c$.

## 3. Solve the cutoff problem by counting paths

For vectors indexed by the classes use the inner product $\langle f,g\rangle=\sum_A d_A f_Ag_A$ and operator

$$
(Tf)_A=\sum_{B\cap A=\varnothing}d_B f_B.
$$

The operator is self-adjoint and has norm at most one in the maximum norm. Write $\mathbf 1$ for the constant vector with value one. The map $w\mapsto T(\mathbf 1-w)/2$ takes the cube into itself and is a contraction. Its unique fixed point satisfies

$$
2w=T(\mathbf 1-w).
$$

This point minimizes the quadratic in Section 2. Indeed, adding any vector $v$ to that point changes the objective by

$$
\langle v,v\rangle+\tfrac12\langle v,Tv\rangle
\ge\tfrac12\langle v,v\rangle,
$$

since $2|v_Av_B|\le v_A^2+v_B^2$ and the row sums of $T$ are at most one. Substituting the fixed-point equation into the objective gives $c_P=\langle\mathbf 1,w\rangle$. Iterating the equation yields

$$
c_P=\sum_{m=1}^{\infty}\frac{(-1)^{m-1}}{2^m}
\langle\mathbf 1,T^m\mathbf 1\rangle.
$$

Choose $m+1$ independent classes with probabilities $d_A$ and arrange them along a path. The inner product is the probability that adjacent classes are disjoint. For a prime $p$, each vertex independently contains $p$ with probability $1/p$. Let $e_{p,m}$ be the probability that no edge has $p$ at both ends. Independence across primes gives

$$
\langle\mathbf 1,T^m\mathbf 1\rangle=\prod_{p\le P}e_{p,m}.
$$

Set $t=1/p$. Conditioning on the last vertex gives

$$
e_{p,0}=1,\qquad e_{p,1}=1-t^2,\qquad
e_{p,m}=(1-t)e_{p,m-1}+t(1-t)e_{p,m-2}\quad(m\ge2).
$$

The series tail after $L$ edges has absolute value at most $2^{-L}$, uniformly in $P$. Taking the limit term by term proves

$$
\boxed{\displaystyle
c=\sum_{m=1}^{\infty}\frac{(-1)^{m-1}}{2^m}
\prod_p e_{p,m}.}
$$

This avoids constructing the exponentially many divisibility classes.

## 4. Certifying the digits

The program computes the products up to a prime cutoff $N$ and estimates the rest using a single common factor

$$
R=\prod_{p>N}(1-p^{-2})
=\frac{1}{\zeta(2)\prod_{p\le N}(1-p^{-2})}.
$$

The identity follows by expanding the geometric series for each prime and using unique factorization. For each fixed $p$, the ratios $s_m=e_{p,m}/e_{p,m-1}$ start at $1-t^2$ and satisfy $s_m=(1-t)+t(1-t)/s_{m-1}$ for $m\ge2$. Induction gives

$$
1-t^2\le s_m\le 1-\frac{t^2}{1+t}\le 1-t^2+t^3.
$$

The difference of two products of numbers in $[0,1]$ is bounded in absolute value by the sum of the absolute differences of corresponding factors. Applying this first to the ratios, then across primes, gives

$$
0\le\prod_{p>N}e_{p,m}-R^m
\le(m-1)\sum_{p>N}p^{-3}\le\frac{m-1}{2N^2}.
$$

For $\zeta(2)$ the program uses the first $N$ terms and the telescoping sum

$$
\sum_{k>N}\frac1{k^2-1/4}=\frac2{2N+1}.
$$

This overestimates the omitted terms by at most $1/(9N^3)$, since the excess at $k$ is $1/(k^2(4k^2-1))\le1/(3k^4)$.

For the finite products the integers $b_m=p^{m+1}e_{p,m}$ satisfy $b_0=p$, $b_1=p^2-1$ and $b_m=(p-1)(b_{m-1}+b_{m-2})$. After each multiplication the program rounds down to a multiple of $10^{-30}$. All factors lie in $[0,1]$, so at most $N$ such roundings contribute a total error at most $N\cdot10^{-30}$. The same estimate applies to the rounded sum of reciprocals of squares. All subsequent bounds use exact rational arithmetic.

Run with Python 3.9 or later and no external packages.

```sh
python3 check_upper.py
```

With $N=10^6$ and $L=48$ the result, rounded outwards, is

```text
0.22361540095852 <= c <= 0.22361540095904
```
