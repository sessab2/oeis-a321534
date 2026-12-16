# A uniform lower bound for the maximum number of rook directions

Let $S(N)$ denote A321531. A legal placement consists of $N$ nonattacking rooks on an $N$ by $N$ board. Reduce the two absolute coordinate differences of a pair of rooks by their greatest common divisor, then sort the two entries. The score is the number of distinct resulting pairs. We prove

```math
\liminf_{N\to\infty}\frac{S(N)}{N^2}\ \ge\ C,
\qquad 0.175649974842044751<C<0.175649974842044752.
```

The proof supplies a lower bound at every sufficiently large order. Existence of a limit remains open in this argument.

For $u,v\ge0$ put

```math
U(u,v)=2(1-u)_+(1-v)_+-(1-2u)_+(1-2v)_+,\qquad z_+=\max(0,z).
```

For $0<x<y<1$ define

```math
F_K(x,y)=1-\prod_{d=1}^K (1-U(dx,dy))^2,\qquad
C=\frac6{\pi^2}\int_0^1\int_0^y F_\infty(x,y)\,dx\,dy.
```

Here $F_\infty$ is the increasing limit of $F_K$. Each product stabilizes when $K\ge1/y$. The function $U$ is symmetric and nonincreasing in each variable. It equals $1-2uv$ when both arguments are at most $1/2$, and $2(1-u)_+(1-v)_+$ otherwise.

## 1. Construction at arbitrary ambient order

Fix a positive integer $K$ and an odd prime $p>2K+1$. Write $l=p-1$, $h=l/2$, and take a generator $g$ of $\mathbb F_p^\times$. Choose $m$ as the largest positive integer satisfying

```math
pm\le N,\qquad m\equiv 1\pmod{(p-1)!}.
```

For fixed $p$ and $N\to\infty$, we have $m\to\infty$, $pm/N\to1$, and $m$ is odd. In particular, every integer of absolute value from 1 through $p-1$ is a unit modulo $m$. This choice of $m$ requires no estimate for prime gaps.

Write $A=lm$ and $B=pm$. First place $A$ rooks on the rectangle $[0,A)\times[0,B)$ in integer coordinates. Regard these two intervals as residue classes modulo $A$ and $B$ when using translations. For $0\le i<l$, let $e_i$ denote the representative of $g^i$ in $\{1,\ldots,p-1\}$. Each group $i$ contains one rook for each high index $t\in\mathbb Z/m\mathbb Z$, at

```math
 X=i+l t,\qquad Y=e_i+p f_i(t).
```

High indices and values are represented in $[0,m)$. For $0\le i<h$, independently choose a uniformly random intercept $c_i$ modulo $m$ and set

```math
 f_i(t)=(i+1)t+c_i\pmod m .
```

Create group $i+h$ by applying to all of group $i$ the torus involution

```math
 T(X,Y)=(X+A/2\bmod A,\quad D-Y\bmod B),
 \qquad D=p(m-1)/2.
```

Indeed $A/2\equiv h\pmod l$, $D\equiv0\pmod p$, and $e_{i+h}=p-e_i$. Writing $s=(m-1)/2$, the partner's affine map satisfies

```math
 f_{i+h}(t+s)=s-1-f_i(t)\pmod m.
```

Consequently the slopes in the $l$ groups are $1,\ldots,h,-1,\ldots,-h$. Their pairwise differences are units modulo $m$. Each intercept is uniform, and groups from different pairs $\{i,i+h\}$ have independent intercepts.

Every column of the rectangle is occupied once and every row with nonzero residue modulo $p$ is occupied once. Match the remaining $N-A$ columns to the remaining $N-A$ rows arbitrarily to complete the board. We count only directions from the original $A$ rooks.

## 2. A prescribed displacement

For integer differences $(r,s)$ with $r\not\equiv 0\pmod l$ and $s\not\equiv0\pmod p$, there is exactly one ordered pair of low groups $i,j$ allowing this displacement modulo $(A,B)$. The low equations are

```math
 j-i\equiv r\pmod l,\quad e_j-e_i\equiv s\pmod p,
 \qquad e_i=\frac{s}{g^r-1},\quad e_j=\frac{s g^r}{g^r-1}\quad\text{in }\mathbb F_p.
```

Suppose the two groups belong to different pairs under $T$. Define integers

```math
 \alpha=(r+i-j)/l,\qquad \beta=(s+e_i-e_j)/p.
```

Write $f_i(t)=\lambda_i t+c_i$, $f_j(t)=\lambda_j t+c_j$. The displacement between two rooks equals $(r,s)$ on the torus exactly when the initial high coordinates $t,z$ satisfy

```math
 z=\lambda_i t+c_i,\qquad z+\beta=\lambda_j(t+\alpha)+c_j\pmod m.
```

The difference $\lambda_i-\lambda_j$ is a unit. Hence there is a unique solution for every pair of intercepts. Conversely each $(t,z)$ determines the two intercepts. The initial high coordinates are thus independent and uniform. This argument is exact for composite $m$ as well.

Take $0<r<A$ and $0<s<B$. The torus displacement gives an ordinary displacement $(r,s)$ precisely for starting coordinates

```math
 X\in[0,A-r),\qquad Y\in[0,B-s).
```

The image under $T$ has torus displacement $(r,-s)$. It gives the ordinary displacement $(r,-s)$ precisely when $X+A/2\bmod A\in[0,A-r)$ and $D-Y\bmod B\in[s,B)$. Pulling back, the second admissible rectangle is the first one translated cyclically by $(A/2,D+1)$. For the vertical coordinate this uses the integer interval from $D-B+1$ through $D-s$ inclusive.

The horizontal shift is half the circumference, and $|D+1-B/2|\le p/2$. Two equal circle intervals of relative length $w$ separated by a half turn overlap in relative length $(2w-1)_+$. Each starting coordinate is uniform on an equally spaced grid of $m$ points. Probabilities for each interval or intersection of two intervals differ from relative lengths by $O(1/m)$, uniformly in the offsets. The vertical deviation from a half turn also changes relative overlap by $O(1/m)$. By inclusion and exclusion, the probability of at least one of the two ordinary displacements is

```math
 U(r/A,s/B)+O(1/m).
```

These are the two genuinely different signs for a fixed assignment of positive sizes to axes. Negating both entries only reverses the ordered pair of rooks.

## 3. Independence across orientations and scales

For $1\le a<b<A$ consider the $2K$ positive displacements

```math
 (da,db),\quad (db,da),\qquad 1\le d\le K.
```

For each displacement we pair its two possible vertical signs as above. We show that outside an exceptional set of $O_K(A^2/p)+o_{p,K}(A^2)$ integer pairs $(a,b)$, all these positive displacements have valid low formulas and their $4K$ endpoints belong to distinct pairs of groups under $T$. The exception bound includes noncoprime $(a,b)$, so it remains valid when we later restrict to coprime pairs.

First work modulo $p(p-1)$ in each variable. By the Chinese remainder theorem,

```math
 u=g^a,\quad v=g^b,\quad a\bmod p,\quad b\bmod p
```

are independent uniform variables, the first two in $\mathbb F_p^\times$ and the last two in $\mathbb F_p$. Exclude $a b=0\bmod p$ and $u^d=1$ or $v^d=1$ for $1\le d\le K$. These cases have proportion $O_K(1/p)$.

For the first orientation the two row endpoints at scale $d$ are

```math
 b\,\frac{d u^r}{u^d-1},\qquad r\in\{0,d\}.
```

A pair of groups under $T$ corresponds exactly to a row residue up to sign. The two endpoints at one scale can agree up to sign only if $u^d=\pm1$. At distinct scales $d,e$, agreement up to sign requires

```math
 d u^r(u^e-1)=\pm e u^t(u^d-1),\qquad t\in\{0,e\}.
```

This is a nonzero polynomial equation of degree at most $2K$. If the leading degrees coincide, their coefficients are unequal since $d\ne e$ and $p>2K$. The proportion of bad choices is $O_K(1/p)$ after summing over the finitely many indices and signs. The same argument applies to the second orientation with $v$ and $a$.

For agreement across orientations fix $u,v$ satisfying the preceding exclusions. Each equality up to sign has the form $b c=\pm a c'$, with $c,c'$ fixed nonzero field elements. Its proportion is again $O(1/p)$. The union of all exceptions therefore has proportion $O_K(1/p)$. Tiling the square $1\le a,b<A$ by complete residue blocks gives the asserted bound, since the boundary blocks have area $O(p(p-1)A)=o_{p,K}(A^2)$.

For every nonexceptional pair, the $2K$ events, each already including the negative vertical sign, involve disjoint sets of the independent intercepts. Therefore they are independent.

## 4. Passing to all board sizes

Set $x=a/A,\ y=b/A$. Only use scales with $db<A$, since $U(dx,dy)=0$ at other scales. For each used scale, both orientations have paired success probability at least

```math
 U(dx,dy)-O(1/m),
```

by symmetry and monotonicity of $U$, since $A\le B$. The probability that the primitive direction $(a,b)$ is present is at least $F_K(x,y)-O_K(1/m)$. Each successful displacement is a positive multiple of the direction, up to a sign and an axis interchange.

The expectation of the score is at most $S(N)$. Summing the probability bounds over coprime pairs and allowing a loss of one on each exception gives

```math
 S(N)\ \ge\ \sum_{\substack{1\le a<b<A\\(a,b)=1}}F_K(a/A,b/A)
 -O_K(A^2/p)-o_{p,K}(A^2).
```

For a bounded Riemann integrable function on the triangle, the coprime Riemann sum divided by $A^2$ tends to $6/\pi^2$ times its integral. Indeed insert $\sum_{j\mid a,\ j\mid b}\mu(j)$, take the ordinary Riemann sum for each fixed $j$, and bound the tail by a constant times $\sum_{j>J}j^{-2}$. The multiplier is $\sum_j\mu(j)/j^2=1/\zeta(2)=6/\pi^2$.

With $K,p$ fixed, first let $N\to\infty$. Since $A/N\to 1-1/p$, this gives

```math
 \liminf_{N\to\infty} S(N)/N^2
 \ \ge\ (1-1/p)^2\,\frac6{\pi^2}\int_0^1\int_0^y F_K(x,y)\,dx\,dy-O_K(1/p).
```

Now let $p$ tend to infinity through odd primes and then let $K\to\infty$. Monotone convergence proves the claimed lower bound. The factorial modulus affects only how large $N$ must be for a given $p$. The conclusion applies to every sufficiently large integer order for each fixed error tolerance.

## 5. Evaluating the constant

On the slab $1/(k+1)<y<1/k$ write $h=\lfloor k/2\rfloor$. The missing fraction $1-F_\infty$ is the polynomial

```math
 4^h(h!)^4(xy)^{2h}
 \prod_{d=h+1}^{k}(-1+2dx+2dy-2d^2xy)^2.
```

The integral of $x^iy^j$ over the triangular slice $0<x<y$ of the slab is

```math
 \frac{k^{-(i+j+2)}-(k+1)^{-(i+j+2)}}{(i+1)(i+j+2)}.
```

Below $y=1/(K+1)$, retain just the first $h=\lfloor(K+1)/2\rfloor$ factors of the missing fraction. This bounds the omitted missing integral between zero and

```math
 \frac{4^h(h!)^4}{(2h+1)(4h+2)(K+1)^{4h+2}}.
```

The companion script welch_constant.py takes $K=20$ and uses rational arithmetic throughout, including an alternating-series enclosure from Machin's formula for $\pi$. Subtract the missing integral from $1/2$ and multiply by $6/\pi^2$. Even restricting to the single scale $d=1$ gives $83/(48\pi^2)>0.1752$.
