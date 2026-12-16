# Growing a rook board without moving its old rooks

Let $M(n)$ be the maximum number of directions and $B(n)$ the number of placements attaining it, for $n\ge1$. To get a direction, sort the absolute coordinate gaps of a pair of rooks and divide by their greatest common divisor. Use coordinates $0,\ldots,n-1$ before extending the board. Translating a whole board does not affect its directions.

## When can two consecutive maxima coincide?

We have $M(n+1)\ge M(n)$ by adjoining a corner rook. In fact,

* $M(n+2)\ge M(n)+1$ for every $n\ge1$.
* $M(n+1)>M(n)$ if $n=1$ or $n$ is a prime power.
* If $M(n+1)=M(n)$, then $B(n+1)\ge4B(n)$, and every boundary rook of every optimal order-$n$ board is at an edge position $k$ satisfying $\gcd(k,n)>1$ and $\gcd(k+1,n)>1$.

For the first assertion, add the two rooks $(-1,n)$ and $(n,n+1)$. Their direction $(1,n+1)$ is new since the old board spans only $n-1$ units.

For the other assertions, rotate or reflect a board to put a chosen boundary rook at $(0,k)$. Either of the two corner extensions $(n,-1)$ and $(n,n)$ would give a new primitive direction with larger coordinate $n$ if $k+1$ or $n-k$ respectively is coprime to $n$. A plateau therefore forces both gcd conditions since $\gcd(n-k,n)=\gcd(k,n)$. For a prime power this would make its prime divide two consecutive integers. The case $n=1$ is immediate.

A plateau also rules out every corner rook on an optimal order-$n$ board, since positions 0 and $n-1$ fail the conditions. Under the plateau assumption all four corner extensions of each optimum are optimal. Each extended board has exactly one corner rook, so deleting that rook and its row and column recovers the starting board and identifies the chosen corner. Thus the $4B(n)$ extensions are distinct.

There is also an explicit restriction on the number of optima at the start of a plateau. Put
$$
 t=n-2\varphi(n)+n\prod_{p\mid n,\ p\ \mathrm{prime}}(1-2/p).
$$
This is the number of available boundary positions. Indeed, discard both the residues $k$ coprime to $n$ and those with $k+1$ coprime to $n$. The overlap has the indicated product count by the Chinese remainder theorem. Since the four boundary rooks avoid the corners, choosing their positions on opposing edges and then filling the remaining rows and columns gives $B(n)\le t^2(t-1)^2(n-4)!$.

## What if adding a row and column at a prime order gains only one direction?

If $n$ is prime and $M(n+1)=M(n)+1$, every optimal board of order $n$ has a boundary invariant under both diagonal reflections. Moreover,
$$
 B(n+1)\ge2 B(n).
$$

Write $a,b$ for the rows occupied in the leftmost and rightmost columns, and $c,d$ for the columns occupied in the bottom and top rows. Suppose first that no corner is occupied. Extending at the upper right gives directions with gaps $(n-a,n)$ and $(n-c,n)$, both primitive since $n$ is prime. Both are new and there can be only one, so $a=c$. Extending at the upper left gives $n-b=c+1$, and at the lower right gives $a+1=n-d$. Hence $a=c$ and $b=d=n-1-a$. This is exactly the stated boundary symmetry. All four extensions attain the new maximum.

If a corner is occupied, rotate to put it at the lower left. Then $a=c=0$ and $b>0$. Extending at the upper left gives the two primitive directions $(n-b,n)$ and $(1,n)$. Thus $b=n-1$, so the opposite corner is occupied as well. Both extensions at the two previously unoccupied corners create $(1,n)$ and are optimal.

In either case there are at least two optimal extensions with just one corner rook. As before, deleting this rook uniquely identifies the original board and the choice of corner. This proves the count.

## A uniform quadratic increase over a block

For $3\le r\le 2n$ the following bound holds uniformly, with $H_m=\sum_{i=1}^m1/i$.

$$
 M(n+r)-M(n)\ \ge
 \frac{2}{\pi^2}r^2-r H_{r-1}-2r-1.
$$

In particular the lower bound is $(2/\pi^2-o(1))r^2$ as $r\to\infty$, independent of the starting order. There is a stronger exact integer bound below. The construction adds at least this many directions to *every* starting board, regardless of its score.

Pick $p$ of the same parity as $n$ within one of $r/2$, with $1\le p\le n$, and put $q=r-p$. Such a choice exists since the allowed integers are spaced by two, $r/2\ge1.5$ and $r/2\le n$. Add $p$ columns to the left, $q$ to the right and $r$ rows above. Put one new rook in each new row and column by using
$$
 (-i,n+i-1)\quad(1\le i\le p),\qquad
 (n-1+j,n+p+j-1)\quad(1\le j\le q).
$$
Across these two groups the horizontal and vertical gaps are
$$
 X=n-1+i+j,\qquad Y=p+j-i.
$$
We have $X\ge n+1$ and $X-Y=n-p-1+2i\ge1$. Every coprime pair $(X,Y)$ supplies a new direction. Two such pairs from different indices give different directions because $X+Y=n+p-1+2j$ recovers $j$ and $X-Y=n-p-1+2i$ recovers $i$.

Set $A_j=X+Y$ and $D_i=X-Y$. These are odd, hence $\gcd(X,Y)=\gcd(A_j,D_i)$. This gcd divides $Y\le r-1$. By inclusion-exclusion the number of new directions just obtained is exactly
$$
 G(n,p,q)=\sum_{\substack{d\le r-1\\ d\text{ odd}}}
 \mu(d)\,\#\{j:d\mid A_j\}\,\#\{i:d\mid D_i\},
$$
where $\mu$ denotes the Möbius function. Thus $M(n+r)\ge M(n)+G(n,p,q)$. The counts in this formula require just the number of terms in one residue class modulo $d$ in an interval, so no permutation search is necessary.

For each odd $d$ these two counts differ from $q/d,p/d$ by at most one, because the step two is invertible modulo $d$. Replacing the product by $pq/d^2$ costs at most $r/d+1$ in absolute value. Extending the main series to infinity costs at most $pq/(r-1)$. Its coefficient is
$$
 \sum_{d\text{ odd}}\frac{\mu(d)}{d^2}
 =\prod_{\ell\text{ odd prime}}(1-\ell^{-2})=\frac8{\pi^2}.
$$
Consequently $G\ge 8pq/\pi^2-rH_{r-1}-(r-1)-pq/(r-1)$. The displayed bound follows from $r^2/4-1\le pq\le r^2/4$.

These arguments allow isolated plateaux. They leave open strict growth at every step, the existence of a limit for $M(n)/n^2$, and simpler evaluations of the two counts.
