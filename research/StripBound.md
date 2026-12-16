# A sharper upper bound from the parity of boundary rooks

Let $M(n)$ count the most distinct primitive directions of $n$ nonattacking rooks, identifying sign changes and coordinate swaps. Let $c$ be the limiting optimized gap bound of [HighGap.md](HighGap.md). We prove

$$
 \limsup_{n\to\infty}\frac{M(n)}{n^2}
 \le c-0.00000070 < 0.223614701.
$$

The gain comes from a conflict. Using nearly every large even gap forces a rigid parity pattern at the boundary. That pattern wastes many large odd gaps. The numerical estimates use only rational arithmetic in [check_strip.py](check_strip.py).

## Fix the cutoffs before examining the board

Fix a sufficiently large $P\ge1000$. Use the finite prime model from HighGap.md, with a random set $B$ including each prime $p\le P$ independently with probability $1/p$. Write $A(d)$ for the set of these primes dividing $d$ and $r_A=\prod_{p\in A}(1-1/p)$. The optimal cutoff vector satisfies

$$
  w_A=\tfrac12\mathbb E[\mathbf 1_{A\cap B=\varnothing}(1-w_B)],
  \qquad c_P=\mathbb E w_B.
$$

We may take $.223<c_P<.225$ since $c_P\to c$. Put $h_d=1-d/n$ and $D=\{1\le d<n:h_d<w_{A(d)}\}$. Every $d\in D$ exceeds $n/2$. With $P$ fixed, proportions of gaps in any interval with any specified prime pattern are given by interval length times pattern probability, up to $o(1)$ after normalization, by periodicity. This holds uniformly in the interval endpoints.

Form the relaxed bound $U$ by counting all row and column pairs at gaps in $D$ (called tokens), plus all unordered labels $(a,q)$ with $1\le a\le q<n$ outside $D$ on both coordinates and $A(a)\cap A(q)=\varnothing$. Then $U/n^2\to c_P$. Charge every present direction touching $D$ to one token of a witnessing rook pair. A gap in $D$ cannot be doubled on the board, so such a pair occurs at primitive scale. Each token receives at most one charge. The slack $W=U-\mathrm{score}$ counts unused tokens and missing outside labels, including those allowed by the relaxation but nonprimitive.

We show $W\ge 0.00000070 n^2$ for large $n$ at fixed $P$. Suppose the opposite along a subsequence. All estimates below apply along this subsequence.

## Two useful cutoff estimates

Write $w_0=w_{\varnothing}=(1-c_P)/2$, so $.3875<w_0<.389$. The cutoff decreases under inclusion. Conditional on $B$ avoiding $A$, its law is the law of $B\setminus A$. Thus

$$
 .305r_A\le w_A\le w_0r_A.
$$

Indeed $1-w_B\ge1-w_0$, and deleting primes can only decrease $1-w_B$. For $w_2=w_{\{2\}}$ the conditional mean of $r_B$ given $2\notin B$ is $\prod_{2<p\le P}(1-p^{-2})\in(.8,.812)$. Substitution gives $.171<w_2<.19$.

For even $d$, put $r'=\prod_{p\in A(d),\ p>2}(1-1/p)$. Conditioning in the same equation gives $w_{A(d)}\ge .15r'$. Alternatively, a union bound on the odd primes in $A(d)$ gives

$$
 w_{A(d)}\ge w_2-\tfrac14\sum_{p\in A(d),\ p>2}1/p .
$$

The factor $1/4$ includes the probability that $2\notin B$.

## Parity propagates out from a dense core

On either axis color every index by the parity of the rook's other coordinate. Use zero-based positions. The left and right strips consist of the first and last $\lfloor .162 n\rfloor$ positions. Their cores are the first and last $\lfloor .02 n\rfloor$ positions. For each axis join opposite-strip vertices when their gap is even and in $D$. Every monochromatic edge is an unused token, because both actual gaps are even. Both graphs together have at most $W$ such edges.

For each vertex in a core the opposite core has $(.01+o(1))n$ indices of matching parity. Their gaps have $h_d\le .04$ and the average of $1-r'$ is less than $.2$ for large $n$. Hence more than $.007n$ are neighbors by Markov's inequality and $w_{A(d)}\ge .15r'$.

Fix an axis and an index parity. The majority colors of the two cores on this parity must differ. Otherwise at least $(.005-o(1))n$ majority vertices on one side have at least $(.002-o(1))n$ monochromatic edges each, exceeding $W$. Each minority vertex has at least $(.002-o(1))n$ monochromatic edges to opposite majority vertices. Counting across both axes and both parities gives at most $(.00035+o(1))n$ core minority vertices in total. Substituting that bound for the number of opposite minority vertices improves the degree estimate to $(.007-.00035-o(1))n$, so there are fewer than $.00011n$ core minority vertices.

Every strip vertex has at least $.00049n$ neighbors in the opposite core. Indeed restrict the other endpoint to the outermost $\lfloor .005n\rfloor$ positions. Require $d$ even and avoid odd prime factors through 97. The density among these positions exceeds $.12$. Conditional on those tests the mean of $\sum_{97<p\le P,\ p\mid d}1/p$ is below $.0027$ for large $n$. A fraction at least $1-.0027/.016$ have this sum at most $.016$. For these, $w_{A(d)}>.167\ge h_d$.

Call a vertex an error if it differs from the core majority of its side, axis and parity. Each error has at least $(.00049-.00011)n$ monochromatic edges to opposite core majority vertices. These edges are counted only once, even for core errors. Thus the total error count $R$ satisfies

$$
 R < .00185n .
$$

Consequently, for odd gaps $q$ with $h_q\le .162$, apart from pairs meeting errors, each axis permits just one parity of the other gap. To see this, the two predicted colors on the left are some bits $b_0,b_1$ and those on the right are $1-b_0,1-b_1$. An odd gap joins opposite index parities, so the predicted colors agree exactly when $b_0\ne b_1$. At most $R$ pairs at any one $q$ across both axes meet errors, since $q>n/2$.

## A family of odd gaps with too few odd labels

Classify odd $q$ by the set $S$ of odd primes through 31 dividing $q$. Use classes with $r=\prod_{p\in S}(1-1/p)\le .55$. Require in addition $\sum_{31<p\le P,\ p\mid q}1/p\le .035$, giving $r_{A(q)}\ge .965r$. At least the fraction $1-.0071/.035$ of each class passes asymptotically by Markov's inequality, since $\sum_{p>31}p^{-2}<.0071$.

Define, for $j=2,3$,

$$
 T_j=\sum_{2<p\le1000,\ p\notin S} p^{-j}+1000^{1-j},
 \quad O=\tfrac r2(1-.3875(1-T_2)+T_3/4),
 \quad E=.405\cdot .965r.
$$

There are at most $(O+o(1))n$ odd labels $a<n$ avoiding $D$ and compatible with $q$ in the relaxed test. To prove this, deleting a prime $p$ from $B$ increases $w_B$ by at most $1/(2p)$ by the cutoff equation. Therefore for any $C$,

$$
 w_C=\tfrac12 r_C(1-\mathbb E w_{B\setminus C})
 \ge r_C\left(w_0-\tfrac14\sum_{p\in C}p^{-2}\right).
$$

Among odd $a$ avoiding $S$, of density $r/2$, the conditional mean of $r_{A(a)}$ is at least $1-T_2$ by a union bound, and that of $\sum_{p\in A(a)}p^{-2}$ is at most $T_3$. Averaging the outside interval lengths $1-w_{A(a)}$ proves the estimate. Here compatibility with primes beyond 31 can only shrink the count.

Conversely, for $h_q\le .162$ there are at least $(E-o(1))n$ compatible even labels below $q$ outside $D$, by counting those below $.81n$ since every even cutoff is below $.19$. Counting odd labels below $.5n$ gives at least $(.25\cdot .965r-o(1))n$ compatible odd labels below $q$ outside $D$.

## Integrating the losses

Take $Q$ to consist of these qualifying odd gaps with $O<h_q<\min(.162,E)$. Write $f_S(h)=\min(h-O,E-h)$ on that interval and zero elsewhere. We have $O>r/4$. For each $q\in Q$:

* If $q\notin D$, outside labels with larger coordinate $q$ require gap $q$ at scale one. When the axes permit opposite parities, at most $nh_q+R$ even labels can occur. If both allow the same parity, at most $R$ labels of the other parity occur. Either way at least $nf_S(h_q)-R-o(n)$ outside labels are missing, since $f_S\le (E-O)/2<.25\cdot .965r$.
* If $q\in D$, count tokens at gap $q$ not charged to a direction whose other gap is outside $D$. For opposite parity predictions the odd-permitting axis has at most $(O+o(1))n+R$ such outside charges. For equal predictions both axes together have at most $(r/2+o(1))n+R$ such charges by the density of compatible labels of the permitted parity. Since $2h_q-r/2\ge h_q-O$, at least $nf_S(h_q)-R-o(n)$ tokens are counted in both cases.

Choose charges so that whenever both coordinates belong to $D$ and only one belongs to $Q$, the other receives the charge. No two gaps in $Q$ are coprime. Indeed, if their small-prime sets were disjoint, the product of their two $r$ values would be at least $\prod_{2<p\le31}(1-1/p)>.55^2$, which is impossible. Thus every counted token is unused. The missing labels counted for different $q$ are disjoint. Therefore

$$
 W\ge n\sum_{q\in Q} f_{S(q)}(h_q)-R|Q|-o(n^2).
$$

Let $d_S=\frac12\prod_{p\in S}p^{-1}\prod_{2<p\le31,\ p\notin S}(1-1/p)$. Periodicity and the tail test give

$$
 \limsup |Q|/n\le\sum_S d_S[\min(.162,E)-O]_+<.00017,
$$

$$
 \liminf\frac1n\sum_{q\in Q}f_{S(q)}(h_q)
 \ge(1-.0071/.035)\sum_S d_S\int_0^{.162}f_S(h)\,dh > .00000104.
$$

The checker sums the 1,024 patterns, retaining $r\le.55$. The integral is the area of a triangle of slopes $1,-1$ truncated at $.162$. The resulting lower bound on $W/n^2$ is at least $.00000104-.00185\cdot .00017>.00000070$ in the limit, a contradiction. Finally take $P\to\infty$ to get the claimed bound for actual directions.
