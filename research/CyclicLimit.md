# How far can cyclic difference constructions go?

Write $S(P)$ for the number of distinct sorted primitive directions of the permutation board $P$ of order $n$. Treat both coordinates as residues modulo $n$ **only** for the following diagnostic. Form the $n(n-1)$ ordered differences $u-v$ of distinct rooks, and let $E(P)$ count the repetitions after the first occurrence of each residue vector.

**Theorem.** For any sequence of boards with $n$ tending to infinity and $E(P)=o(n^2)$,

```math
\limsup\frac{S(P)}{n^2}
\le C_{\rm cyc}=\frac3{\pi^2}\left(\frac{13}{16}-\frac{\log 4}{8}\right)
=0.194297515548686\ldots .
```

Consequently, for every $\varepsilon>0$ there are $\eta>0$ and $N$ such that every board of order $n\ge N$ scoring at least $(C_{\rm cyc}+\varepsilon)n^2$ has at least $\eta n^2$ repeated cyclic differences. Otherwise we could choose counterexamples with $n\ge j$ and $E(P)/n^2<1/j$ for each $j$.

This limits an entire class of potential constructions. It does not bound the unrestricted maximum by $C_{\rm cyc}$ or establish convergence of that maximum divided by $n^2$.

## 1. An exact inequality on every board

For positive gaps $a,b<n$ call the pair **long** if

```math
4(n-a)(n-b)<n^2.
```

In particular, at least one gap exceeds $n/2$. Let $D(n)$ count the coprime pairs $1\le a\le b<n$ that are not long. Let $L(P)$ count unordered pairs of rooks whose actual gaps are long and coprime. Then

```math
S(P)\le D(n)+L(P).
```

Indeed every long primitive direction must occur at scale one since doubling its larger coordinate takes it off the board. Count each such direction by one actual pair. All remaining directions belong to the set counted by $D(n)$.

The threshold comes from comparing the supply of pairs to the supply of labels. On a board distributed uniformly in space and in residues, the relative supply of pairs near normalized gaps $(x,y)$ is $4(1-x)(1-y)$. Use the pair count where this is below one.

## 2. A general bound assuming uniform distribution

Suppose that for every fixed modulus $m\ge1$, every fixed pair of residue classes $r,s$ modulo $m$ and every rectangle $R\subseteq[0,1]^2$, the fraction of rooks $(i,j)$ satisfying

```math
(i/n,j/n)\in R,\qquad (i,j)\equiv(r,s)\pmod m
```

tends to $|R|/m^2$. We prove the score bound under this hypothesis. Section 3 shows why few repeated cyclic differences suffice.

Put $H=\{(x,y)\in[0,1]^2:4(1-x)(1-y)<1\}$. Independently sampling two rooks gives two independent copies of the limiting distribution. Their normalized absolute gaps have joint density $4(1-x)(1-y)$ on the square. Indeed each coordinate is the absolute difference of two independent uniform numbers, with density $2(1-x)$, independently of the other coordinate. The boundary of $H$ has measure zero, so rectangle approximation permits this test as well.

Take $m$ to be the product of the primes up to a fixed cutoff $B$. The limiting probability that no such prime divides both gaps is $\prod_{p\le B}(1-p^{-2})$, independently of the geometric test, by uniformity modulo $m$ and the Chinese remainder theorem. This gives an upper bound using only finitely many primes. Divide by two to count unordered pairs and then let $B$ grow. Euler's product gives

```math
\limsup\frac{L(P)}{n^2}
\le\frac3{\pi^2}\int_H 4(1-x)(1-y)\,dx\,dy.
```

The same finite-prime upper bound on uniform lattice points, with the diagonal contributing at most $O(n)$ and the two coordinate orders having equal counts, gives

```math
\limsup\frac{D(n)}{n^2}\le\frac3{\pi^2}\int_{H^c}1\,dx\,dy.
```

Adding and putting $u=1-x,v=1-y$ yields the claimed constant, since

```math
\int_0^1\!\int_0^1\min(1,4uv)\,dv\,du
=\int_0^{1/4}2u\,du+\int_{1/4}^1\left(1-\frac1{8u}\right)du
=\frac{13}{16}-\frac{\log4}8.
```

## 3. From few cyclic repetitions to uniform distribution

For $z\in(\mathbb Z/n\mathbb Z)^2$, let $r(z)$ be the multiplicity of $z$ among the ordered differences, excluding pairs of a rook with itself. Then $\sum_z|r(z)-1|=n+2E(P)$, by counting missing vectors and repetitions. For any nonzero frequency $h$ modulo $n$, orthogonality gives

```math
\left|\sum_{u\in P}\exp(2\pi i h\cdot u/n)\right|^2
=n+\sum_z(r(z)-1)\exp(2\pi i h\cdot z/n)
\le 2n+2E(P).
```

Thus every nonconstant normalized Fourier coefficient tends to zero uniformly in the frequency.

Here is why this controls fixed residue classes even when $m$ does not divide $n$. Along any subsequence, pass to a further subsequence on which $n\bmod m$ is fixed and the empirical distribution of $(u/n,u\bmod m)$ converges weakly to a measure $\mu$ on the closed square times the finite residue space. Such a subsequence exists by compactness. Both spatial marginals are uniform since every row and column occurs once. In particular the boundary of the square has zero mass, so we may use Fourier uniqueness on the torus.

Choose $s\in\{0,\ldots,m-1\}^2$ and $k\in\mathbb Z^2$. Take $h=\lfloor ns/m\rfloor+k$ coordinatewise. Unless $s=k=0$, this is a nonzero frequency modulo $n$ for all sufficiently large $n$. The fractional part $\theta=\{ns/m\}$ is constant along the subsequence. The normalized Fourier estimate therefore yields

```math
\int \exp\big(2\pi i[(k-\theta)\cdot x+s\cdot r/m]\big)\,d\mu(x,r)=0.
```

For $s=0$ the equations with $k\ne0$ give uniform spatial distribution. For each $s\ne0$ all $k$ are allowed. Thus the complex measure

```math
e^{-2\pi i\theta\cdot x}\sum_r e^{2\pi i s\cdot r/m}\mu(dx,r)
```

has every Fourier coefficient zero. Fourier uniqueness gives the zero measure. Remove the nonvanishing phase and invert the finite Fourier transform in $r$. Each residue class has spatial measure $dx/m^2$. Every subsequential limit is the same, which proves the hypothesis of Section 2.

## 4. Application to the shifted Lempel construction

Let $p$ be an odd prime, $n=p-1$ and $g$ a primitive root modulo $p$. Take the $n-1$ points satisfying $g^i+g^j=1$. Their nonzero ordered cyclic differences never repeat. Indeed a displacement $(a,b)$ forces $X=g^i,Y=g^j$ to obey

```math
X+Y=1,\qquad g^a X+g^b Y=1.
```

The system has at most one solution unless $g^a=g^b$, when consistency requires $g^a=g^b=1$ and hence zero displacement. Any translation modulo $n$ preserves this property. Adding the missing rook creates at most $2(n-1)$ repetitions, proving the theorem applies. Padding by $o(n)$ additional rows and columns preserves the uniformity hypothesis of Section 2, since the added fraction and the rescaling error vanish.

The half-period translated construction has limiting score about $0.1811714184$ by the separate calculation in the research notes. The gap to $C_{\rm cyc}$ measures the room left by this upper bound for constructions with few cyclic repetitions.
