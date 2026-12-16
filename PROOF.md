# Every optimal rook placement has eight distinct images for $n\ge4$

[Four-rook example](problems/A321534.md) · [Short proof](docs/EightImages.pdf) · [Lean proof](A321534.lean)

Place one rook in each row and column of an $n\times n$ board. To find a pair’s **direction**, sort the absolute gaps and divide by their greatest common divisor. Gaps of $(6,4)$ and $(2,3)$ both give $(2,3)$. The **score** counts distinct directions. Write $S$ for the highest score at order $n$.

**Theorem.** For $n\ge4$, the eight symmetries of the square send each optimal placement to eight distinct optimal placements. Dividing the number of optima by eight therefore counts their symmetry classes.

```math
\mathrm{A321534}(n)=\frac{\mathrm{A321532}(n)}{8}.
```

**Why symmetry costs points.** A pair and its reflected or rotated copy score the same direction. When we exchange two rooks’ rows, an untouched copy keeps scoring. This limits the losses on a symmetric board. On an optimal board, gains cannot exceed losses. We count the gains across all eligible swaps of one rook.

| Symmetry | Loss per eligible swap | Consequence |
| --- | ---: | --- |
| Half-turn | At most 3 | For $n\ge54$ some swap improves the score. |
| Diagonal reflection | At most 1 for $n\ge6$ | For $n\ge800$ at most a sixth of the rooks could lie off the diagonal, too few to win. |

For smaller boards we compare upper bounds with explicit placements. Only orders 4 through 8 require exhaustive search. We follow the Lean proof, which replaces two estimates in the [original paper](docs/rook_symmetry.pdf).

## Two symmetries suffice

Write the rooks as $(i,\pi(i))$, where $\pi$ permutes $0,\dots,n-1$. The eight images come from reversing either, both or neither coordinate of $\pi$ and its transpose $\pi^{-1}$. These operations preserve directions. `RookBridge` identifies the scores and optima in Lean’s list and function representations.

If two images coincide, a nonidentity symmetry fixes the board. A horizontal or vertical reflection would put two rooks in one column or row. A quarter-turn implies a half-turn. Reversing one coordinate turns the other diagonal into the main diagonal. With $T(i)=n-1-i$, this leaves only the half-turn ($\pi T=T\pi$) and transposition ($\pi^2=\mathrm{id}$).

For $4\le n\le8$, `RookSmall.mem_boards` proves the enumeration covers exactly the legal placements. `RookSmall.small_asymmetry` checks every maximizer, including ties. The maxima are $4,6,8,11,14$. Assume $n\ge9$ from here on.

## Bounds from the larger gap

For a direction $(a,q)$ there are at most $\varphi(q)$ choices of $a$, where $\varphi(q)$ counts residues $0\le t<q$ coprime to $q$. At $q=1$ only $(1,1)$ occurs.

If $2q\ge n$, the larger gap before reduction must equal $q$, since no larger multiple fits. There are $n-q$ column pairs at distance $q$ and as many row pairs. A half-turn groups each list into $\lceil(n-q)/2\rceil$ reversal classes. Transposition lets us count only column pairs, since every row gap also occurs horizontally. For $2q<n$, we already have $\varphi(q)\le q<n-q$. Thus `RookScoreCaps` bounds the two scores by

```math
U_H(n)=\sum_{q=1}^{n-1}\min\left(\varphi(q),2\left\lceil\frac{n-q}{2}\right\rceil\right),
\qquad
U_D(n)=\sum_{q=1}^{n-1}\min(\varphi(q),n-q).
```

`RookWitnesses` checks the scores of 159 explicit permutations. Adding diagonal rooks extends each board without losing directions. These examples give $S>U_H(n)\ge U_D(n)$ for $9\le n\le53$ and $S>U_D(n)$ for $54\le n\le149$.

## What can a swap lose?

Suppose a symmetry fixes an optimal board. It sends the rook in column $i$ to column $g(i)$, with $g=T$ for a half-turn and $g=\pi$ for transposition. Either way, $g(g(i))=i$. A swap of rows in columns $u,v$ is **eligible** if $u,v,g(u),g(v)$ are distinct.

A direction disappears only if every pair realizing it meets $u$ or $v$. The pair $\lbrace u,v\rbrace$ keeps its direction. For any other affected pair, its image under $g$ preserves the direction unless that image also meets $u$ or $v$. The only possible losses therefore come from

```math
\lbrace u,g(u)\rbrace,\qquad \lbrace v,g(v)\rbrace,\qquad \lbrace u,g(v)\rbrace.
```

The fourth pair $\lbrace v,g(u)\rbrace$ duplicates the last direction. Under transposition the first two give $(1,1)$, which survives for $n\ge6$ because the remaining $n-4$ rooks contain a transposed pair or two fixed rooks. Thus optimality allows **at most three gains under a half-turn and one under transposition** (`RookSwap`, `RookGain`).

## Count gains one gap at a time

Fix column $u$ and a gap $q\ge2$ with $u+q<n$. Put $s=\pi(u+q)$. For each reduced residue $t$ modulo $q$, take row $y=s+t$, subtracting $q$ if $y\ge n$. These $\varphi(q)$ rows are distinct, with $0<|y-s|<q$ and $\gcd(|y-s|,q)=1$. If $s\ge\ell$ and $\ell+q\le n$, they all lie above or at $\ell$, since a wrapped row is at least $n-q$.

Swap the rook in column $u$ with the rook in row $y$. The rook in column $u+q$ stays put, giving direction $(|y-s|,q)$. Each old direction $(a,q)$ rules out at most two rows $s\pm a$, accounting also for $y=\pi(u)$ if it occurs. Discard ineligible rows. Each remaining row gives a different swap. Two swaps can gain the same direction, since we count gains per swap. For any single swap, different $q$ give different directions, so we can sum over $q$ (`RookRows`, `RookExchange`).

Write $[z]_+=\max(z,0)$.

### Half-turns

Assume $n\ge54$. Take $u=0$ and $n/2\le q<n$. Exclude the row of $T(u)$ and a possible central fixed row. At most $n-q+1$ old directions have this $q$. With at most $n-1$ partners, `RookSwap.Local.half_swap` gives

```math
H(n)=\sum_{n/2\le q \lt n}[\varphi(q)-2(n-q)-4]_+\le3(n-1). \qquad (1)
```

### Transposition

Assume $n\ge150$. Let $J=\lbrace i\mid\pi(i)\ne i\rbrace$ and $r=|J|$. The moved indices occur in pairs, so $r$ is even. Since the identity scores one and an extended order-four optimum scores at least four, $J$ is nonempty. Rotate the board by $180^\circ$ if necessary so that $\ell=\min J$ is at least as close to the left edge as $\max J$ is to the right. Put $B=n-1-\ell$. Then $J\subseteq[\ell,B]$ and $2\le r\le B+1\le n$.

Take $u=\ell$ and $B/2<q\le B$. Here $q>1$ since $B\ge(n-1)/2$. A pair giving a direction with this $q$ must involve a moved rook, whose two coordinates lie in $[\ell,B]$. Both gaps are therefore at most $B$, so the larger actual gap equals $q$. By transposition take it horizontally. In the pair of columns $(x,x+q)$, at least one endpoint is moved. Thus $x$ lies in $[0,B-q]$ or $[\ell,\ell+B-q]$, giving at most $2(B-q+1)$ old directions.

The row $s=\pi(\ell+q)$ lies in $[\ell,n-1]$. Exclude the $B+1-r$ fixed rows there and row $\ell$, occupied by the partner of $u$ under transposition. With $r-2$ eligible partners, `RookSwap.Local.diagonal_swap` gives

```math
D_B(r)=\sum_{B/2 \lt q\le B}[r-C_B(q)]_+\le r-2,
\qquad C_B(q)=B+2-\varphi(q)+4(B-q+1). \qquad (2)
```

### Why a long diagonal limits the score

Of the $\binom n2$ pairs, the $\binom{n-r}2$ pairs on the diagonal and the $r/2$ transposed pairs all give $(1,1)$. Every remaining pair has a distinct reflected copy pointing the same way. Hence these pairs contribute at most

```math
\frac12\left(\binom n2-\binom{n-r}2-\frac r2\right)
=\frac{r(2n-r-2)}4
```

directions. Including $(1,1)$ gives the bound proved in `RookScore.score_bound` by counting ordered pairs.

```math
S\le F(n,r)=1+\left\lfloor\frac{r(2n-r-2)}4\right\rfloor. \qquad (3)
```

## A finite table that works at every scale

The swap inequalities depend on finding large $q$ with $\varphi(q)$ close to $q$. A short list of primes suffices at every scale.

Given $x=m/125\ge3872$ with $m$ integral, choose an integer $a\ge0$ so $3872\le x/53^a<53\cdot3872=205216$. Put $y=\lfloor x/53^a\rfloor$. Start at $3872$ and follow the table of 545 primes to $205399$. Consecutive entries $b,p$ satisfy $b<p\le129b/128$. For $y\in[b,p)$ this gives $y<p\le129y/128$. Trial division through $500$ suffices to check primality.

Set $q=p \cdot 53^a$. Then $x<q\le129x/128$. A residue failing coprimality with $q$ is divisible by $p$ or $53$. Counting multiples gives

```math
1-\frac{\varphi(q)}q\le\frac1p+\frac1{53}+\frac2q
\le\frac3{3872}+\frac1{53}<\frac1{50}.
```

This proves `RookIntervals.short_intervals`. For every $B\ge4000$, taking $x=cB/125$ for $c=121,122,123,124$ yields four distinct integers $q_c$ in $(cB/125,(c+1)B/125]$ with $50\varphi(q_c)\ge49q_c$.

For a half-turn put $B=n-1$. Each of the four gaps exceeds $121B/125$, so its contribution to (1) exceeds

```math
\frac{49}{50}\frac{121B}{125}-2\left(\frac{4B}{125}+1\right)-4>\frac{3B}{4}.
```

Together they exceed $3B$, contradicting (1). `RookBounds.checkedHalf` verifies $H(n)>3(n-1)$ for $54\le n\le4000$, completing the half-turn case.

For transposition we need only the last two gaps. Substitution in (2) gives $C_B(q_{123})<103B/1000$ and $C_B(q_{124})<62B/1000$. Those two terms alone force $2r-165B/1000<r-2$, hence $6r<B+1$ whenever $B\ge4000$.

## An explicit lower bound for $n\ge800$

To contradict the upper bound on $r$, we construct a board scoring more than $1+n^2/12$.

Let $k=\lfloor n/4\rfloor\ge200$. Reverse the first $2k$ entries of the identity permutation. For $0\le i<k$ and $k\le j<3k$, columns $k-1-i$ and $k+j$ have rows $k+i$ and $k+j$. Their sorted gaps are $(j-i,i+j+1)$. The sum and difference recover $2j+1$ and $2i+1$. When those odd numbers are coprime the gaps are primitive, and distinct index pairs give distinct directions.

For $1\le l<k$, let $d=2l+1$ and let $u_l,v_l$ count indices in the two ranges for which $d$ divides the corresponding odd number. Every rejected pair has an odd common divisor between $3$ and $2k-1$. Thus $S\ge2k^2-L$ with $L=\sum_l u_lv_l$. Each divisibility condition picks one residue class modulo $d$, giving $du_l\le k+d$ and $dv_l\le2k+d$.

To bound the sum, use

```math
P_l=\left\lfloor\frac{10k^2}{l}\right\rfloor,\qquad
A_l=k+4k \cdot \mathbf{1}_{l\le32}+20k \cdot \mathbf{1}_{l\le8}.
```

The three ranges $l\le8$, $9\le l\le32$ and $l\ge33$ give $dA_l\ge60k$. Since $d^2\ge4l(l+1)$, rounding gives $d^2(P_l+1-P_{l+1})\ge40k^2$. Expanding $20(k+d)(2k+d)$ and applying both bounds yields

```math
20u_lv_l+P_{l+1}\le P_l+A_l+21.
```

The $P_l$ terms telescope. Using $P_1=10k^2$ and $\sum_l A_l\le k^2+(4\cdot32+20\cdot8)k$ gives $20L\le11k^2+309k$. With $n\le4k+3$ this implies

```math
12S-n^2-12\ge\frac{7k^2-1047k-105}{5}>0.
```

Combining this estimate (`RookFamily.optimum_lower`) with $12S\le12+6nr$ from (3) forces $n<6r$.

## Completing the transposition case

If $t\ge2$ and either $B+1<t$ or $D_B(t)>t-2$, then (2) forces $r<t$. Indeed, once one summand is positive it increases by one at each step, and all others are nondecreasing. `RookFinite` applies this test twice.

### Orders $150\le n\le799$

Let $R(n)$ be the even step function `RookBounds.cut`. For $n\le799$ use the first pair $(b,R)$ below with $n\le b$ and set $R(n)=R$.

```math
\begin{aligned}
&(178,72), (208,76), (219,80), (220,84), (304,90),\\
&(306,98), (336,100), (417,102), (418,106), (520,112),\\
&(540,114), (546,122), (640,128), (799,132).
\end{aligned}
```

For every $0\le B\le798$ the test succeeds at $t=R(B+1)+2$. Since $r$ is even, $r\le R(B+1)\le R(n)<n$. Since $F(n,r)$ is nondecreasing up to $n-1$, (3) contradicts the verified bound $S>F(n,R(n))$ from `RookWitnesses.opt_cut`.

At $n=257$, for example, $R(257)=90$ and $F(257,90)=9496$. A permutation of order $245$ already has $9497$ directions. Extending it by twelve diagonal rooks rules out a symmetric optimum without determining the exact maximum.

### Orders $n\ge800$

For every $0\le B<4000$ the test succeeds at $t=\max(134,\lfloor(B+1)/6\rfloor+1)$. Thus $r<134$ or $6r\le B+1$. Both contradict $n<6r$ and $B+1\le n$. For $B\ge4000$ the two-term estimate above already gives $6r<B+1$.

## Count the classes

`RookSwap.Diagonal.half_excluded` and `RookSwap.Diagonal.excluded` finish the two exclusions. Every optimum has eight distinct images, and every image has the same set of images (`RookSwap.Images.images_closed`). Choosing the lexicographically least member of each class counts each group of eight once (`RookSwap.Count.counts_eq`).

**Verification.** The theorems for every $n\ge4$ are `RookTheorem.eight_images`, `RookTheorem.count_relation` and `RookTheorem.oeis_A321534`. Lean uses `native_decide` for the finite enumeration, witness scores, arithmetic checks and prime table. These computations rely on the compiler and runtime, reflected in `Lean.ofReduceBool` and `Lean.trustCompiler` in the printed axiom dependencies.

[Return to rook directions](RookDirections.md) · [Verification guide](VERIFICATION.md)
