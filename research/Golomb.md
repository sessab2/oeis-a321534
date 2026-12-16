# A shifted Lempel array realizes more than $0.181171418\,n^2$ rook directions

For a permutation board of order $n$, each column and each row contains one rook. Given two rooks, sort the absolute gaps between their coordinates and divide both gaps by their greatest common divisor. The resulting pair $(a,b)$, with $1\le a\le b$ and $\gcd(a,b)=1$, is their **direction**. Let $M(n)$ be the maximum number of distinct directions on such a board, as in [OEIS A321531](https://oeis.org/A321531).

**Theorem.** There are explicit permutation boards of every sufficiently large order whose number of directions divided by $n^2$ tends to

$$
 C=\frac{227049854737}{126978969600\,\pi^2}
   \approx 0.181171418387173 .
$$

In particular $\liminf_{n\to\infty}M(n)/n^2\ge C$. The result concerns a constructed family. The optimal asymptotic constant remains undetermined by this argument.

The construction starts from the symmetric Lempel case of the Golomb Costas array [1]. A cyclic shift of half a period separates the two possible coordinate orders of a direction. The two signs of a displacement also obey a useful half-period identity. These two facts allow a direct count. Counting only primitive displacements already gives the constant $143/(80\pi^2)\approx 0.181111615760679$. Multiples by two and three give the remaining improvement.

## 1. The board and its cyclic displacements

Let $p$ be an odd prime, $L=p-1$, and $g$ any primitive root modulo $p$. Use residues modulo $L$, represented by $0,\ldots,L-1$, as coordinates. First take the raw points
$$
 \mathcal P=\{(i,j):g^i+g^j=1\text{ in }\mathbb F_p\}.
$$
Each nonzero exponent $i$ has exactly one partner $j$, also nonzero. The set is invariant under transposition. The physical board is
$$
 \mathcal B_p=\{(i,(j+L/2)\bmod L):(i,j)\in\mathcal P\}
                  \ \cup\ \{(0,L/2)\}.
$$
This fills every row and column once. We count ordinary gaps on this board. The added point affects at most $L-1$ directions, so throughout the calculation we may omit it and keep the coordinate grid unchanged.

Write $x=a/L,\ y=b/L,\ A=g^a,\ B=g^b$. For an integer scale $t\ge1$ and $\epsilon\in\{+1,-1\}$, consider a raw ordered pair starting at $(i_\epsilon,j_\epsilon)$ with cyclic displacement $(ta,\epsilon tb)$. Suppressing $t$ in the subscripts, the two linear equations for $g^{i_\epsilon},g^{j_\epsilon}$ give
$$
 g^{i_\epsilon}=\frac{1-B^{\epsilon t}}{A^t-B^{\epsilon t}},\qquad
 g^{j_\epsilon}=\frac{A^t-1}{A^t-B^{\epsilon t}}.
 \tag{1}
$$
The pair exists uniquely whenever $A^t,B^t\ne1$ and $A^t\ne B^{\epsilon t}$. For any fixed $S$ we call a choice of $a,b$ regular if these conditions hold for both signs and $1\le t\le S$. Of the $L^2$ choices $1\le a,b\le L$, only $O_S(L)$ are irregular. Indeed each forbidden equation excludes at most $tL$ choices. We omit them when taking limits.

Work on the circle $\mathbb T=\mathbb R/\mathbb Z$. Normalize the raw lower left corners of the two displacement rectangles by $L$, giving
$$
 U_t=(i_+,j_+)/L,\qquad V_t=(i_-,j_--tb)/L
 \quad\text{in }\mathbb T^2.
$$
The second corner combines the left endpoint's column and the right endpoint's row. Put $D_t=U_{t,1}-U_{t,2}$. By (1),
$$
 g^{i_+-j_+}=\frac{1-B^t}{A^t-1},\qquad
 g^{i_--(j_--tb)}=-\frac{1-B^t}{A^t-1}.
$$
Since $g^{L/2}=-1$, we have the exact identity
$$
 V_{t,1}-V_{t,2}=D_t+\tfrac12 \quad\text{in }\mathbb T .
 \tag{2}
$$

For $0\le r\le1$ write $I_r=[0,r)$ on the circle and $J_r=I_r+1/2$. At scale $t$ write $r=(1-tx)_+$ and $s=(1-ty)_+$, where $z_+=\max(z,0)$. Ordinary gaps with horizontal size $ta$ and vertical size $tb$ occur precisely when the appropriate raw corner lies in $I_r\times J_s$. The column must have room to increase by $ta$, and the lower row after the half-period shift must have room to increase by $tb$. By raw transposition the reversed coordinate order uses the transposed corner, reversing the endpoints too for the negative sign. Its test in the original coordinates is $J_r\times I_s$. Thus the direction occurs at this scale if and only if $U_t$ or $V_t$ lies in
$$
 R_{r,s}=(I_r\times J_s)\cup(J_r\times I_s).
 \tag{3}
$$
This test applies to regular pairs. If either gap is at least $L$, both rectangles are empty.

## 2. The limiting distribution on primitive gaps

For each fixed $S$, as $p$ tends to infinity through odd primes, the vectors
$$
 \left(x,y,\ (D_t,U_{t,1},V_{t,1})_{1\le t\le S}\right)
 \tag{4}
$$
over all regular $1\le a,b\le L$ become uniformly distributed on the product torus. Thus all coordinates displayed in (4) have independent uniform limits. This assertion is uniform in the choice of primitive root.

**Proof.** We apply the Weyl criterion. Let $\chi(g)=\exp(2\pi i/L)$, defining a multiplicative character of order $L$. For integer Fourier frequencies $m,n$ and $\ell_t,h_t,k_t$ the Fourier summand is $\chi(F(A,B))$, with
$$
 F(A,B)= A^m B^n \prod_{t=1}^S
 \left(\frac{1-B^t}{A^t-1}\right)^{\ell_t}
 \left(\frac{1-B^t}{A^t-B^t}\right)^{h_t}
 \left(\frac{1-B^{-t}}{A^t-B^{-t}}\right)^{k_t}.
 \tag{5}
$$
The exponents are fixed as $p$ increases. If only $m,n$ occur and at least one is nonzero, orthogonality on the full square gives zero for large $p$. Deleting irregular pairs costs $O_S(L)$.

Otherwise fix $B$ with $B^j\ne1$ for $1\le j\le 2S^2$, excluding $O_S(1)$ values. Assume $p>S$ and $L$ exceeds the absolute values of all frequencies. In the algebraic closure choose a primitive $t$-th root $\zeta_t$ for each $t$.

* If any $h_t,k_t$ is nonzero, choose the largest such $t$ and one active sign $\epsilon$ at that scale. The corresponding denominator has the simple root $\alpha=\zeta_t B^\epsilon$ as a polynomial in $A$. A smaller scale $j<t$ of the same sign cannot share it, since $t\nmid j$. A denominator of the other sign would give $B^{2jt}=1$, and $A^j-1$ would give $B^{jt}=1$. Both are excluded. Hence the order at $\alpha$ is $-h_t$ or $-k_t$, nonzero modulo $L$.
* Otherwise choose the largest $t$ with $\ell_t\ne0$. The simple root $\zeta_t$ of $A^t-1$ isolates the order $-\ell_t$. In both cases the monomial $A^m$ contributes no order at the chosen root.

For fixed $B$, replace every exponent of an $A$-dependent polynomial factor by its least nonnegative residue modulo $L$. On regular inputs this preserves the character. The resulting polynomial, up to a nonzero scalar, has $O_S(1)$ distinct geometric roots and one root of multiplicity nonzero modulo $L$. The distinct-root form of the multiplicative Weil bound [2] therefore bounds the complete character sum in $A$ by $O_S(\sqrt p)$. This form uses the number of distinct roots even when the degree increases with $p$. Restricting to regular $A\ne0$ removes only $O_S(1)$ terms for each retained $B$. Summing in $B$, including the trivial estimate on the excluded values, gives $O_S(p^{3/2})=o(L^2)$. This proves (4).

For primitive pairs $\gcd(a,b)=1$, the same limiting measure acquires the factor $6/\pi^2$ when sums are normalized by $L^2$. Here are details because the divisibility condition uses the integer representatives. Fix a scale cutoff $T$ and a positive divisor $d$. To sum over $a=dc,\ b=de$, apply (4) to $c,e$ with $S=dT$. Restrict $c/L,e/L$ to $[0,1/d]$, multiply these first two coordinates by $d$, and retain the scales $dt$, $1\le t\le T$. These are precisely the variables for $a,b$ at scale $t$. The restriction contributes $1/d^2$ times the uniform integral. Extra exclusions for regularity at other scales cost $O_{d,T}(L)$. All test regions used here have boundaries of measure zero, so the same statements hold for their indicators. Möbius inversion over $d\le H$ now gives the desired limit on letting $H\to\infty$, since the normalized tail is at most $\sum_{d>H}d^{-2}$ and $\sum_{d\ge1}\mu(d)/d^2=6/\pi^2$.

## 3. The probability that all four possibilities miss at a given scale

Fix $x,y,t$ in the limiting model. By (2) and (4), conditional on $D_t=d$ the two raw corners are independent, each uniform along its corresponding diagonal of difference $d$ or $d+1/2$. For a diagonal of difference $d$ write
$$
 q(d)=\int_{\mathbb T} \mathbf 1_{R_{r,s}^{\,c}}(z,z-d)\,dz.
$$
Thus the probability that both signs and both coordinate orders miss is
$$
 Q(r,s)=\int_{\mathbb T}q(d)q(d+1/2)\,dd.
 \tag{6}
$$
The two signs need the common parameter $d$ in this integral.

Put $u=\min(r,1-r)$, $v=\min(s,1-s)$ and
$$
 f(d)=|I_u\cap (I_v+d)|,\qquad w=(u+v-1/2)_+,
$$
where bars denote interval length. Each rectangle formed from translates of $I_u,I_v$ cuts a diagonal in a segment of length $f(d+\tau)$ for a fixed translation $\tau$. Moving the rectangle by $(1/2,1/2)$ leaves these lengths unchanged. Since (6) is invariant under translation of $q$, we can omit $\tau$ in the following formulas.

* If $r,s\le1/2$, the two rectangles in (3) are disjoint and $q=1-2f$.
* If $r\le1/2\le s$, the two rectangles are still disjoint. In each, subtract the gap of length $v$ on the row axis from a strip of width $u$. This gives $q=1-2u+2f$. If $s\le1/2\le r$ the formula is $q=1-2v+2f$.
* If $r,s\ge1/2$, the complement of (3) is the disjoint union of $I_r^c\times I_s^c$ and $J_r^c\times J_s^c$. Hence $q=2f$.

We have $\int f=uv$ by integration over the two intervals. Also
$$
 \int_{\mathbb T} f(d)f(d+1/2)\,dd
     =2\int_0^w z(w-z)\,dz=\frac{w^3}{3}.
$$
Indeed, $f$ is supported on the arc from $-v$ to $u$. For $u+v>1/2$ the two supports overlap on two arcs of length $w$. On the arc $[-v,u-1/2]$ the lengths are $d+v$ and $u-1/2-d$, because each of $u,v$ is at most $1/2$. The other arc is a half-period translate.

Let $A_{r,s}=|R_{r,s}|=2rs-(2r-1)_+(2s-1)_+$, obtained by subtracting the intersection of the two rectangles. In all four cases the mean of $q$ is $1-A_{r,s}$ and the coefficient of the translated $f$ has absolute value $2$. Substitution into (6) gives
$$
 \boxed{Q(r,s)=(1-A_{r,s})^2-4u^2v^2+\tfrac43 w^3.}
 \tag{7}
$$
In particular $Q(0,s)=Q(r,0)=1$.

## 4. Counting directions

Write $Q_t(x,y)=Q((1-tx)_+,(1-ty)_+)$. For a fixed cutoff $T$ the variables for distinct scales are independent in the limiting model. The number of directions obtained from scales $1,\ldots,T$, divided by $L^2$, tends to
$$
 \frac{3}{\pi^2}\,P_T,\qquad
 P_T=\int_0^1\int_0^1
 \left(1-\prod_{t=1}^T Q_t(x,y)\right)\,dx\,dy .
 \tag{8}
$$
The factor $3/\pi^2$ is half the primitive density. The square counts each unordered primitive pair twice, apart from the single possible diagonal direction $(1,1)$.

For the first scale, the change $r=1-x,\ s=1-y$ preserves area. The polynomial part of (7) on $r,s\le1/2$ is $1-4rs$, with integral $3/16$. On $r\le1/2\le s$ it is $(1-2u)(1-2u+4uv)$, with integral $5/48$, and the reflected mixed quadrant gives the same value. The polynomial part vanishes on $r,s\ge1/2$. The cubic term integrates to $1/480$ on each quadrant. Thus the first-scale miss integral is $97/240$, and $P_1=143/240$.

**Three scales suffice.** For $x+y\le1/2$, formula (7) gives $Q_1(x,y)=0$. In fact the coverage here holds on each finite board for $a<b$. The first scale is regular since $0<a<b$ and $a+b<L$. With $r=1-x,\ s=1-y$ the complement in (3) consists of two rectangles of side lengths $x,y$, related by a translation of $(1/2,1/2)$. Their coordinate differences lie in the same open arc of length $x+y\le1/2$, because each coordinate interval is half open. This arc cannot contain both $D_1$ and $D_1+1/2$. Thus the first scale realizes the direction by (2)–(3).

Any scale at least four requires $x,y<1/4$, so all such scales together can add at most the diagonal direction $(1,1)$. The added rook contributes at most $L-1$ directions, so the full board has limiting score $3P_3/\pi^2$ after division by $L^2$.

## 5. Rational evaluation and extension to all orders

Exact integration of (7)–(8) gives

| Scales used | $P_T$ | $3P_T/\pi^2$, approximately |
|---|---:|---:|
| 1 | $143/240$ | 0.181111615760679 |
| 1, 2 | $439441/737280$ | 0.181171395918671 |
| 1, 2, 3 | $227049854737/380936908800$ | 0.181171418387173 |

The companion program `golomb_constant.py` verifies these integrals using only rational arithmetic. Here is a reproducible quadrature rule. Divide the unit square into $12\times12$ equal squares and cut each along both diagonals, obtaining 576 triangles. All changes of formula for each $t=1,2,3$ occur at vertical or horizontal lines through multiples of $1/(2t)$, or along $x\pm y=j/(2t)$ for integers $j$. Thus each triangle has one polynomial formula of total degree at most $4T\le12$ for the product in (8), continuous up to the boundary.

For triangle vertices $A,B,C$ use
$$
 (x,y)=A+z(B-A)+(1-z)w(C-A),\qquad 0\le z,w\le1.
$$
The absolute Jacobian is $(1-z)/288$. Including it brings the degree to at most 13 in each variable separately. Integrate on the unit square by the product of two interpolatory rules with nodes $i/13$ for $0\le i\le13$. The program computes the weights by integrating the Lagrange basis and verifies every monomial moment from degree zero through 13. It bounds $\pi$ separately using Machin's formula and the alternating arctangent series to certify the strict decimal lower bound in the title.

For arbitrary $n$, choose the largest prime $p\le n+1$. By the [prime number theorem](https://dlmf.nist.gov/27.12) $(p-1)/n\to1$. Embed $\mathcal B_p$ in the first $p-1$ rows and columns and place the remaining rooks on the unused diagonal. All previous directions survive, and the additional pairs number at most $n(n-p+1)=o(n^2)$. This proves the stated limit for the padded boards and the lower bound on $M(n)$.

## References

1. S. W. Golomb, [Algebraic constructions for Costas arrays](https://doi.org/10.1016/0097-3165(84)90015-3), *Journal of Combinatorial Theory, Series A* **37** (1984), 13–21. The symmetric raw array is the Lempel construction.
2. R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., Cambridge University Press (1997), Theorem 5.41. See also the explicit distinct-root formulation of Weil's bound in L. Babai, A. Gál and A. Wigderson, [Superpolynomial Lower Bounds for Monotone Span Programs](https://people.cs.uchicago.edu/~laci/papers/span1.pdf), Theorem 3.7.
