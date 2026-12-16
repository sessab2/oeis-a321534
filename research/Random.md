# Mean score under random permutations

A placement of $n$ nonattacking rooks is a permutation of $0,\ldots,n-1$. Its score $S$ counts distinct ordered pairs of positive integers $(a,b)$ obtained by sorting the absolute coordinate differences of two rooks and dividing both by their gcd.

**Theorem.** For a uniform random permutation,

$$
\frac{\mathbb E S}{n^2}\longrightarrow L(1)
=\frac{3}{\pi^2}\int_0^1\int_0^1
\left(1-\exp\left[-4\sum_{k\ge1}(1-ku)_+(1-kv)_+\right]\right)\,du\,dv,
$$

where $z_+=\max(z,0)$. The constant lies strictly between $0.157975128$ and $0.157976241$.

## A version for nonuniform placements

Let $f$ be a nonnegative rational step function on an equal $m\times m$ grid in the unit square, with both marginal densities identically one. Extend $f$ by zero off the square. For each admissible $n$ take the uniform random permutation with exactly $n f_{ij}/m^2$ rooks in block $(i,j)$, where $f_{ij}$ is the density on that block. Here $m$ divides $n$ and all counts are integers. Such sizes include every multiple of some fixed integer. These margins and counts are feasible by matching the prescribed numbers of columns and rows in each block.

Define

$$
C_f(u,v)=\iint f(x,y)f(x+u,y+v)\,dx\,dy,
$$

$$
\lambda_f(u,v)=\sum_{k\ge1}
\big[C_f(ku,kv)+C_f(ku,-kv)+C_f(kv,ku)+C_f(kv,-ku)\big].
$$

Along the admissible sizes,

$$
\frac{\mathbb E S}{n^2}\longrightarrow
L(f)=\frac{6}{\pi^2}\iint_{0<u<v<1}
\big(1-e^{-\lambda_f(u,v)}\big)\,du\,dv.
$$

The resulting lower bound on the maximum score extends to all sizes by adding at most a bounded number of diagonal rooks. The choice $m=1$ gives the uniform theorem by symmetry of the integrand.

## Proof by factorial moments

For fixed $s$ prescribed squares in distinct rows and columns let $s_{ij}$ count those in each block, and let $s_{i*},s_{*j}$ be their margins. With $(x)_r=x(x-1)\cdots(x-r+1)$, the probability of simultaneous occupancy is

$$
\frac{\prod_{i,j}(nf_{ij}/m^2)_{s_{ij}}}
{\prod_i(n/m)_{s_{i*}}\prod_j(n/m)_{s_{*j}}}
=n^{-s}\prod_{i,j} f_{ij}^{s_{ij}}+O_{s,f}(n^{-s-1}).
$$

Indeed, independently partition each group of columns and each group of rows according to the block counts, then choose uniform bijections within blocks. This gives every allowed permutation equal probability. A prescribed square in a zero-count block has probability zero.

Fix $\delta>0$ and coprime $1\le a<b<n$ with $b\ge\delta n$. Write $u=a/n,v=b/n$. Join two squares by an edge if their difference, ordered from left to right, is $(ka,\pm kb)$ or $(kb,\pm ka)$ for some $k\ge1$. This graph on $n^2$ squares has degree bounded in terms of $\delta$ alone. Let $X$ count edges whose two endpoints are occupied.

For an edge with endpoints $z,w$, give it weight $n^{-2} f(z/n) f(w/n)$, using half-open blocks. The sum of weights is exactly $\lambda_f(u,v)$, since all block boundaries and translations align with the grid. For each fixed $r\ge1$,

$$
\mathbb E(X)_r=\lambda_f(u,v)^r+O_{r,f,\delta}(n^{-1}).
$$

To see this, first count ordered tuples of $r$ edges using $2r$ distinct rows and $2r$ distinct columns. Their probabilities agree with the weight products up to $O(n^{-2r-1})$ per tuple. Removing tuples with a row or column collision from the unrestricted product sum costs $O(n^{-1})$, since the later colliding edge has $O(n)$ choices in place of $O(n^2)$.

In the factorial moment, a collision between distinct squares in a common row or column gives probability zero. For a tuple of distinct edges with a shared endpoint, let $c$ count its connected components and $s$ its distinct vertices. There are $O(n^{2c})$ such tuples by bounded degree, starting with one vertex per component. Their probabilities are $O(n^{-s})$ and $s\ge2c+1$. This proves the estimate.

The Bonferroni inequalities for $\Pr(X>0)$ now give $1-e^{-\lambda_f(u,v)}+o(1)$ uniformly in these $a,b$. First take any fixed pair of successive even and odd truncations, then increase their orders. The exponential series converges uniformly because the intensities are bounded for $v\ge\delta$.

Finally, coprime lattice points have density $1/\zeta(2)=6/\pi^2$ in the Riemann sum. This follows by inserting $\sum_{d\mid a,\,d\mid b}\mu(d)$ and bounding the normalized tail beyond $D$ by $\sum_{d>D}d^{-2}$. The integrand is continuous away from the origin. The omitted pairs with $b<\delta n$ contribute at most $\delta^2 n^2$ and the diagonal gives at most one direction. Let $\delta$ decrease to zero.

## Checking the uniform constant

The companion `uniform_check.py` uses integer and rational arithmetic. Keep the first seven terms of the intensity on the full square, subdivided into $420^2$ cells. All breakpoints $1/k$ for $1\le k\le7$ lie on the grid. On each cell the truncated intensity is bilinear, so $1-e^{-\lambda}$ is concave in each argument separately. Applying the one-dimensional chord and midpoint bounds in succession bounds its cell average below by the four-corner mean and above by the midpoint value. For the upper estimate replace the whole square $[0,1/7]^2$ by the bound one. Outside it all omitted terms vanish.

To enclose $e^{-z}$ for $0\le z\le28$, evaluate the alternating Taylor sums of degrees 13 and 12 at $-z/32$ with outward rounding, then square five times. Machin's identity $\pi=16\arctan(1/5)-4\arctan(1/239)$ and alternating series bound the remaining factor. The script reports the two endpoints rounded outwards to nine decimal places.
