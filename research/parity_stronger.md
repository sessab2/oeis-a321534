# A strict gap below the optimized two-coordinate bound

Write $S_n$ for the maximum number of sorted primitive directions of a permutation on $0,\ldots,n-1$. For any set $D\subseteq\{\lceil n/2\rceil,\ldots,n-1\}$ put
$$
 U_n(D)=2\sum_{d\in D}(n-d)
 +\#\{1\le a\le q<n:(a,q)=1,\ a,q\notin D\}.
$$
Here $(a,q)$ denotes the gcd in the counting condition. A direction is outside $D$ when both its coordinates are outside $D$.

**Theorem.** For all sufficiently large $n$,
$$
 S_n\le \min_D U_n(D)-10^{-10}n^2.
$$
The saving applies to odd and even boards. The [numerical audit](check_parity_stronger.py) checks the finite products and the margins in this argument using exact fractions.

## Counting slack

Fix a minimizing set $D$ and any permutation of score $S$. Each axis has $n-d$ pairs of indices at gap $d$. Call each such pair for $d\in D$ a token, recording the axis as well. Each direction touching $D$ must occur with its actual gaps equal to the primitive coordinates, since doubling a member of $D$ exceeds the largest gap. Select one realizing pair for each such direction present and charge one of its eligible tokens. The charges are injective. No pair of rooks receives two charges. Thus the slack $W=U_n(D)-S$ is exactly the number of unused tokens plus the number of missing primitive directions outside $D$.

In particular, every token with both actual gaps even is unused. Moreover the number of charged tokens whose other gap is also in $D$ is bounded by the number of unused tokens, by matching each charge to its unused counterpart on the other axis.

## Local optimality of the set of gaps

For $1\le d<n$ write $r_d=\varphi(d)/d$, $h_d=1-d/n$ and
$$
 N_d=\#\{1\le a<n:a\notin D,\ (a,d)=1\}.
$$
Toggling $d\ge n/2$ in the minimizing set shows that
$$
 d\in D\ \Rightarrow\ 2nh_d\le N_d,\qquad
 d\notin D\ \Rightarrow\ 2nh_d\ge N_d.
$$
The second implication also holds for $d<n/2$ by size. All error terms below are uniform. The count coprime to $d$ in any interval of length $L$ is $Lr_d+O(\sqrt n)$ by inclusion-exclusion, since the divisor count is at most $2\sqrt n$. For odd $d$, restricting this count to either parity gives $Lr_d/2+O(\sqrt n)$, by applying the count to the even numbers after division by two.

Consequently $d\in D$ implies $h_d\le r_d/2+o(1)$. In particular all even numbers below $(3/4-o(1))n$ are outside $D$. For odd $d\notin D$, count the coprime even numbers below that threshold and the coprime odd numbers below $n/2$. This gives
$$
 h_d\ge (5/16)r_d-o(1). \tag{1}
$$

We need one sharper consequence of (1). For every odd $d$, the number of odd $a<n$ coprime to $d$ and outside $D$, divided by $n$, is at most
$$
 \frac{r_d}2\left(1-\frac5{16}\prod_{p>2,\ p\nmid d}(1-p^{-2})\right)+o(1), \tag{2}
$$
where $p$ runs over primes. In fact (1) puts each such $a$ below the threshold $a/n\le1-(5/16)r_a+o(1)$. Truncate the product defining $r_a$ at a fixed integer $K$. The proportion of indices with error exceeding $\eta>0$ is at most $1/(K\eta)$, by summing the reciprocals of prime divisors above $K$ over multiples. Increase the threshold for the truncated product by $(5/16)\eta+o(1)$. On odd indices coprime to $d$, each odd prime $p\le K$ not dividing $d$ divides $a$ with frequency $1/p$, independently in the limiting count. More precisely for any subset of these primes with product $b$, counting multiples of $b$ up to $tn$ by division by $b$ gives $tnr_d/(2b)+O(\sqrt n)$, uniformly in $d$ and $0\le t\le1$. Inclusion-exclusion thus counts every fixed pattern of small prime factors with error $O_K(\sqrt n)$. The mean truncated product under these frequencies is $\prod_{2<p\le K,\ p\nmid d}(1-p^{-2})$. Averaging the thresholds over the patterns and then taking $K\to\infty$, $\eta\downarrow0$ proves (2) uniformly.

The product in (2) is at least $3/4$, since $\sum_{p>2}p^{-2}\le\sum_{j\ge1}1/((2j+1)^2-1)=1/4$. Adding at most $nr_d/2+o(n)$ even labels to (2), local optimality gives, for odd $d\in D$,
$$
 h_d\le\tfrac12(1-\tfrac12\cdot\tfrac5{16}\cdot\tfrac34)r_d+o(1)
 \le .442r_d+o(1). \tag{3}
$$

## A dense supply of charged gaps

For any positive integer $z<n$ define
$$
 T(z)=\sum_{p>100,\ p\mid z}1/p
$$
with $p$ always prime. We will use the following elementary uniform estimate. For a fixed union of residue classes modulo a fixed integer with all prime factors at most 100, in an interval of length proportional to $n$, the mean of $T(|x-b|)$ over the allowed $x$ is at most
$$
 \sum_{p>100}p^{-2}+o(1)\le 1/200+o(1)
$$
whenever $0<|x-b|<n$. Indeed the Chinese remainder theorem gives a proportion $1/p+O(1/n)$ in each class, uniformly in the shift. Summing the errors contributes $O(\log n/n)$. The displayed tail bound follows by summing $1/((2j+1)^2-1)$ for $j\ge50$.

Suppose $d>.8465n$ is even, has no odd prime factor up to 100, and satisfies $T(d)\le .02$. Then $d\in D$. To see this, put
$$
 b(a)=\prod_{p\mid a,\ 3\le p\le13}(1-1/p).
$$
Every odd $a$ with $a/n<1-.442b(a)$ is outside $D$ for large $n$. Indeed $r_a\le b(a)$, the initial coefficient in (3) is $.44140625$, and $b(a)$ is bounded away from zero. The number of these candidates divided by $n$, up to $o(1)$, is
$$
 \frac12-\frac{.442}2\prod_{3\le p\le13}(1-p^{-2})>.3178,
$$
by averaging over the finitely many residue classes. At most $.01n+o(n)$ of them share any odd prime with $d$, since the number of odd multiples of $p$ is at most $n/(2p)+1$. Hence $N_d/n>.3075$ for large $n$, whereas $2h_d<.307$.

On each axis take the left and right strips of indices $x<.15n$ and $x\ge.85n$, respectively. Join indices in opposite strips if their gap is even and belongs to $D$. Any two vertices of the same parity in the same strip, allowing repetition, have at least $\gamma n$ common neighbors, where $\gamma=32\cdot10^{-6}$. Indeed restrict the neighbor to the outermost $.0035n$ positions of the opposite strip, using $y>.9965n$ or $y<.0035n$. Its parity must match the two given vertices. Avoid the at most two forbidden residue classes for every odd prime up to 100 so that neither gap is divisible by one of these primes. The allowed density is at least
$$
 \frac12\prod_{3\le p\le100}(1-2/p)>.019.
$$
Among these candidates the mean of the sum of the two tails is at most $.01+o(1)$. At least a proportion $1/2-o(1)$ satisfy both tail tests. Their gaps exceed $.8465n$, proving the common-neighbor claim.

## Parity rigidity from small slack

Suppose now that $W<10^{-10}n^2$. Color the vertices on the column axis by their row parity and those on the row axis by their column parity. Any monochromatic edge of the graphs just defined gives an unused token with both gaps even. Call a vertex exceptional if incident to at least $\gamma n/3$ monochromatic edges. Across both graphs the number $R$ of exceptional vertices is bounded by
$$
 R\le 6W/(\gamma n)<.00002n.
$$
Any two nonexceptional vertices of the same parity in one strip have the same color, since they have a common neighbor with both edges bichromatic. The colors for a fixed parity on opposite strips are complementary. Indeed any nonexceptional vertex has at least $\gamma n$ neighbors, so some neighbor is nonexceptional and joined by a bichromatic edge since $R<2\gamma n/3$.

On each axis the two colors in the left strip, indexed by the parity of the vertex, are therefore either equal or different. In the first case every odd gap crossing the strips with nonexceptional endpoints has an odd gap on the other axis. In the second case each such gap has an even gap on the other axis. Each axis has a single fixed outcome for these odd gaps, independently of their length.

## An imbalance between even and odd available labels

Put $M=3\cdot5\cdot7\cdot11=1155$ and $r=\varphi(M)/M=480/1155$. Let $Q$ consist of the odd multiples $q$ of $M$ satisfying
$$
 .148\le h_q\le .150,\qquad
 p\nmid q\ (11<p\le100),\qquad T(q)\le.02.
$$
The residue calculation and the mean-tail estimate above give
$$
 |Q|/n\ge\frac{.002}{2M}
 \prod_{11<p\le100}(1-1/p)(3/4-o(1))>3\cdot10^{-7}.
$$
Every $q\in Q$ has $r_q\ge .98r$. The following statements are uniform in this set.

* More than $.1525n$ even labels $a<q$ are coprime to $q$ and outside $D$, by counting up to $(.75-o(1))n$, since $.375\cdot.98r>.1527$.
* More than $.09n$ odd labels $a<q$ are coprime to $q$ and outside $D$, by counting up to $n/2$.
* Fewer than $.208n$ labels of each parity in $[1,n)$ are coprime to $q$, since $r/2<.208$.
* Fewer than $.146n$ odd labels in $[1,n)$ are coprime to $q$ and outside $D$.

For the last assertion it suffices to count the odd labels outside $D$ coprime to $M$. By (2) with $d=M$, their upper density among all indices is at most
$$
 \frac r2\left(1-\frac5{16}\prod_{p>11}(1-p^{-2})\right)
 \le\frac r2\left(1-\frac5{16}\frac{23}{24}\right)<.146.
$$
The inequality follows by summing $1/((2j+1)^2-1)$ for $j\ge6$.

## Summing the forced losses

For a fixed $q\in Q$, all $n-q$ index pairs on either axis cross the strips. Across both axes at most $R$ of these pairs meet an exceptional vertex, since $q>n/2$. For all remaining pairs each axis permits just one parity of its other gap.

If $q\notin D$, every available label below $q$ would require an actual gap $q$, as $2q>n$. If the axes permit opposite parities, at most $.150n+R$ even labels can occur. If both axes permit the same parity, the opposite parity has at most $R$ realizations. Either way at least $.0015n-R$ directions outside $D$ with larger coordinate $q$ are missing.

If $q\in D$, count tokens at gap $q$ which are either unused or charged with their other gap also in $D$. If the axes permit opposite parities, the axis permitting odd labels has at least $.148n$ tokens but fewer than $.146n$ distinct eligible odd labels outside $D$. If both axes permit the same parity, the two axes together have at least $.296n$ tokens and fewer than $.208n$ distinct labels of that parity. In either case at least $.0015n-R$ tokens are of the counted types.

The missing directions are disjoint for distinct larger coordinates. The counted tokens are disjoint for distinct gaps. Matching the charges with their unused counterparts as above now gives
$$
 (.0015n-R)|Q|\le 2W.
$$
The left side exceeds $.00148\cdot3\cdot10^{-7}n^2$, whereas the right side is less than $2\cdot10^{-10}n^2$, a contradiction. This proves the theorem.
