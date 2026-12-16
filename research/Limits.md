# Does the normalized maximum converge?

Let $m_n=M(n)/n^2$ and write $\alpha=\liminf m_n$ and $\beta=\limsup m_n$. The results in these notes leave $\alpha=\beta$ undecided. They prove convergence of two other quantities. The first is the best upper bound $U_n$ obtained by choosing a set of large gaps. The second is the score of a specific sequence of boards. Both are divided by $n^2$.

## What a proof by extending boards would need

Every board extends from order $k$ to order $n\ge k$ by putting the extra rooks on the unused diagonal. Conversely, keep the first $k$ rows and columns of an optimal board of order $n$. This retains at least $s=\max(0,2k-n)$ rooks, since each discarded row or column removes at most one. Complete the remaining partial board by matching unused rows to unused columns. Every direction lost must have had a witnessing pair outside the retained set of pairs. Hence

$$
 0\le M(n)-M(k)\le \binom n2-\binom s2.
$$

In particular $|m_{n+1}-m_n|=O(1/n)$. The set of subsequential limits is the entire interval $[\alpha,\beta]$. If a number lies strictly between the endpoints, there are arbitrarily late crossings of that number and the step size at those crossings tends to zero.

There is a precise target for an extension argument. For any $\varepsilon>0$, list the orders satisfying $m_n>\beta-\varepsilon$ as $k_1<k_2<\cdots$. For $k_i\le n<k_{i+1}$ we have

$$
 m_n\ge m_{k_i}(k_i/n)^2\ge (\beta-\varepsilon)(k_i/k_{i+1})^2
$$

when $0<\varepsilon<\beta$. Thus convergence is equivalent to $k_{i+1}/k_i\to1$ for every such $\varepsilon$. Necessity follows because convergence makes every sufficiently large order qualify. The missing step is to control these gaps for near-optimal scores. The prime number theorem does this for the constructed family, whose optimality is unknown.

## An obstruction to scaling an order-19 board

Consider a larger board of order $N=19m$. A natural way to copy a permutation $\pi$ of order 19 is to require its larger permutation $\sigma$ to satisfy $\sigma(i)\equiv\pi(i\bmod19)\pmod{19}$. Within each residue class the rows may be assigned in any order. For any such boards we have

$$
 \limsup_{m\to\infty}\frac{\operatorname{score}(\sigma)}{N^2}
 \le c-\frac{3}{20\pi^2}\left(\frac12-\frac1{19}\right)
 <0.21683<\frac{80}{19^2},
$$

where $c$ is the constant in the next note. In particular no such extension preserves the normalized order-19 optimum.

To see this, choose positive integers $a<N/2$ and $N/19<b<N/2$ with $19\mid a$ and $\gcd(a,b)=1$. If a pair realizes this direction with gaps $ta,tb$, one actual gap is divisible by 19. The residue condition and bijectivity of $\pi$ force the other gap to be divisible by 19 as well. Since $19\nmid b$, this requires $19\mid t$, making $tb>N$. The direction is missing. Both components are too small to be charged to the selected gaps in any $U_N(H)$, so every such omission subtracts one from that upper bound.

There is no double counting after sorting, since exactly one component is divisible by 19. Among all lattice points in the indicated rectangle the limiting density is
$$
 \frac1{19}\left(1-\frac1{19}\right)\prod_{p\ne19}(1-p^{-2})
 =\frac6{20\pi^2}.
$$
The product runs over primes. This follows by imposing the conditions up to a fixed prime cutoff by the Chinese remainder theorem, then bounding the discarded density by the sum of the omitted $p^{-2}$. Multiplying by the rectangle's area gives the claimed loss. This obstruction concerns only extensions respecting the residue classes.
