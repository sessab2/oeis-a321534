# Which translations maximize the limiting Lempel score?

Consider the symmetric Lempel array of order $L=p-1$ for an odd prime $p$, given by $g^i+g^j=1$ in the field of $p$ elements. Translate the columns and rows cyclically by arbitrary integers $a_p,b_p$ and fill the missing row and column. Put $\delta_p=\operatorname{dist}((a_p-b_p)/L,\mathbb Z)$.

**Theorem.** Among all such translations the largest possible limiting score divided by $L^2$ is

```math
C=\frac{227049854737}{126978969600\,\pi^2}.
```

A sequence of these translated boards has normalized score tending to $C$ if and only if $\delta_p\to1/2$. The assertion concerns all translations of this construction as $p\to\infty$. It leaves optimality among arbitrary permutations open.

## The test for a single scale

We use the joint equidistribution and exact evaluation in the companion note on the shifted Lempel construction, [Golomb.md](Golomb.md). Pass to a subsequence along which the two normalized translations converge on the circle. Translate both raw coordinates by the same amount to absorb the first shift. This leaves the difference of the two coordinates unchanged and preserves the limiting uniform distributions. Transposing the board if necessary, we may take the remaining relative translation to be $-\delta$, where $0\le\delta\le1/2$ is the limit of $\delta_p$.

At normalized gaps $x,y$ and scale $t$ put $r=(1-tx)_+$ and $s=(1-ty)_+$. Write $I_u=[0,u)$ on the unit circle and $J_u=I_u+\delta$. The same two-orientation test as in the companion note uses

```math
R=(I_r\times J_s)\cup(J_r\times I_s).
```

The two signs have independent uniform starting points on diagonals of differences $d$ and $d+1/2$, for uniform $d$. Thus the probability of missing the direction at this scale is

```math
Q_\delta(r,s)=\int_0^1 q(d)q(d+1/2)\,dd,
\qquad q(d)=\int_0^1\mathbf 1_{R^c}(z,z-d)\,dz .
```

Varying endpoints converging to fixed ones cause no problem since their boundaries have measure zero. We prove $Q_\delta\ge Q_{1/2}$ pointwise in $r,s$.

## When at least one side is short

Suppose $\min(r,s)\le1/2$. Set $f(d)=|I_r\cap(I_s+d)|$. On the diagonal the two rectangles have lengths $f(d-\delta)$ and $f(d+\delta)$. Consequently

```math
q(d)\ge 1-f(d-\delta)-f(d+\delta)\ge0,
```

with equality in the first inequality for $\delta=1/2$, since the rectangles then have disjoint interiors. Insert these lower bounds for both factors of $Q_\delta$ and expand. The constant, linear terms and the two products with matching shifts are independent of $\delta$. The two cross terms are autocorrelations of $f$ at shifts $1/2\pm2\delta$. Both are smallest at shift $1/2$.

To see the last fact, the overlap length of two arcs is a nonincreasing function of the circular distance between their centers. This follows directly for lengths summing to at most one by sliding one arc away, and for larger sums by taking complements. Hence the superlevel sets of $f$ are concentric arcs. Write each factor of the autocorrelation as an integral of indicators of its superlevel sets. Every resulting arc intersection has minimum length at a half-turn. This proves the claim.

If $\delta<r,s<1/2$ the rectangles overlap on a set of positive area. The two lower bounds are strictly positive, so the integral inequality is strict.

## When both sides are long

Suppose $r,s\ge1/2$ and put $u=1-r$, $v=1-s$. On the diagonal of difference $d$ define the arcs $A=I_r^c$ and $B=I_s^c+d$. Also set $A'=A+\delta$ and $B'=B+\delta$. The missed portion of this diagonal is

```math
(A\cup B')\cap(A'\cup B)
=(A\cap B)\cup(A'\cap B')\cup(A\cap A')\cup(B\cap B').
```

Write $f=|A\cap B|$ and $g$ for the analogous length on the opposite diagonal $d+1/2$. At relative shift $1/2$ the last two sets are empty up to endpoints, and the first two are disjoint. The two miss lengths are therefore $2f,2g$. We prove their product $4fg$ is a lower bound at any shift.

When $fg=0$ this is immediate. Otherwise $f+g=u+v-1/2=:w\le1/2$. Indeed the two arcs have lengths at most $1/2$, and if both overlaps are positive, the distance between centers and its complement to $1/2$ are both below $(u+v)/2$. Both are therefore at least $|u-v|/2$. Subtracting these distances from $(u+v)/2$ gives the two lengths.

The first two sets in the union have total union length $2f-(f-\delta)_+$, because $A\cap B$ is an arc of length $f\le1/2$. The last two have union length $(u-\delta)_++(v-\delta)_+-(f-\delta)_+$, since the intersection of all four arcs has length $(f-\delta)_+$. These are two lower bounds on $q(d)$, and replacing $f$ by $g$ gives bounds for the opposite diagonal. Assume $f\ge g$ by interchanging the diagonals.

* If $\delta\ge f$, the first bounds give $2f,2g$ immediately.
* If $\delta<g$, the two bounds for either diagonal have sum $u+v$. Each miss length is at least $(u+v)/2\ge w\ge2\sqrt{fg}$.
* If $g\le\delta<f$, write $h=f-\delta\in(0,f-g]$. The first bound on the first diagonal gives $2f-h$. The second bound on the other gives at least $u+v-2\delta\ge 2w-2\delta=2g+2h$. Their product exceeds or equals $4fg$, since the difference is $2h(2f-g-h)\ge0$.

This proves the pointwise comparison.

## All scales and all translates

The equidistribution theorem gives independence between different scales for any fixed cutoff $T$. Thus the limiting fraction of the square covered by those scales is the integral of $1-\prod_{t=1}^T Q_\delta((1-tx)_+,(1-ty)_+)$. The preceding comparison maximizes this integral at the half-period. Scales above $T$ can add only directions with both coordinates at most $L/(T+1)$, so their contribution after normalization vanishes uniformly as $T$ grows. The primitive density and sorting factor are the same $3/\pi^2$ for every translate.

Strictness for $\delta<1/2$ survives the limit. Take $1/2<x,y<1-\delta$, a square of positive area. Only the first scale fits, and the short-side comparison is strict throughout this square. The companion calculation evaluates the half-period value as $C$. Compactness of the normalized translation parameters now gives both directions of the stated characterization.
