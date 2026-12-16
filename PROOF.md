# Every optimal rook placement has eight distinct images

Start with the [four-rook example](problems/A321534.md) or the [three-page proof](docs/EightImages.pdf). The argument below follows the estimates in [Lean](A321534.lean).

Place $n$ nonattacking rooks on an $n\times n$ board. For a pair of rooks, sort the absolute coordinate gaps as $x\le y$ and divide both by $\gcd(x,y)$. Call the resulting pair $(a,q)$ its **direction**. The score is the number of distinct directions. Let $S$ denote the maximum score at order $n$.

**Theorem.** For every $n\ge4$, each placement attaining $S$ has eight distinct images under the symmetries of the square. All eight are optimal. Consequently, if A321532 counts optimal placements and A321534 counts their symmetry classes, then

```math
\mathrm{A321534}(n)=\frac{\mathrm{A321532}(n)}{8}.
```

The final theorems in Lean are `RookTheorem.eight_images`, `RookTheorem.count_relation` and `RookTheorem.oeis_A321534`.

To see why symmetry costs points, consider a pair of rooks and its mirror image. Both give the same direction. If a swap destroys one copy, the other may still score. On a winning board the gains from a swap cannot exceed these small losses. We will count gains across **all eligible swaps** of a single rook.

| Symmetry | Maximum loss per eligible swap | What the gain count forces |
| --- | ---: | --- |
| Half-turn | 3 | From side 54 onward some swap improves the score. |
| Diagonal reflection | 1 for $n\ge6$ | From side 800 at most a sixth of the rooks can lie off the diagonal. Such a board scores too little to win. |

Smaller sizes use finite comparisons. Only sides 4 through 8 need exhaustive enumeration. Two elementary estimates replace those of the [original paper](docs/rook_symmetry.pdf) in the formal proof.

## Which symmetries need to be excluded?

Number rows and columns from $0$ through $n-1$. A placement is a permutation $\pi$ with a rook at $(i,\pi(i))$. Write $T(i)=n-1-i$. The eight images are the four choices of coordinate reversals applied to $\pi$ and to its transpose $\pi^{-1}$. These operations preserve every direction. `RookBridge` proves that the list and function representations of a placement give the same score and the same notion of optimality.

If two images coincide, a nonidentity symmetry fixes the placement. A horizontal or vertical reflection would force two rooks into the same column or row. A quarter-turn implies a half-turn. Reversing one coordinate takes the other diagonal reflection to transposition while preserving optimality. Thus it suffices to exclude a half-turn, $\pi T=T\pi$, and transposition, $\pi^2=\mathrm{id}$.

For $4\le n\le8$, `RookSmall.mem_boards` proves that the enumeration covers precisely the legal permutations. `RookSmall.small_asymmetry` checks all maximizers, including ties. The maximum scores in order are $4,6,8,11,14$. Assume henceforth that $n\ge9$.

## Bounds from the larger gap

Write $\varphi(q)$ for the number of residues $0\le t<q$ coprime to $q$. There are at most $\varphi(q)$ directions with larger component $q$, including the single possibility $(1,1)$ at $q=1$.

When $2q\ge n$, the larger **actual** gap must equal $q$, since $2q$ cannot fit. There are $n-q$ possible column pairs at distance $q$, and as many row pairs. Under a half-turn the column pairs fall into $\lceil(n-q)/2\rceil$ reversal classes, and likewise for rows. Under transposition every row gap can instead be realized as a column gap. For $2q<n$, the bound $\varphi(q)\le q$ already suffices. Thus `RookScoreCaps` gives the respective upper bounds

```math
U_H(n)=\sum_{q=1}^{n-1}\min\left(\varphi(q),2\left\lceil\frac{n-q}{2}\right\rceil\right),
\qquad
U_D(n)=\sum_{q=1}^{n-1}\min(\varphi(q),n-q).
```

`RookWitnesses` checks 159 explicit permutations, recomputing each score. A smaller board extends to any larger order by adding diagonal rooks, preserving all old directions. These witnesses give $S>U_H(n)\ge U_D(n)$ for $9\le n\le53$ and $S>U_D(n)$ for $54\le n\le149$. We still need to exclude half-turns from $54$ onward and transposition from $150$ onward.

## How many directions can a swap gain?

Suppose an optimal board has one of the two symmetries. Let $g(i)$ be the column of the image of the rook in column $i$. Thus $g=T$ for a half-turn and $g=\pi$ for transposition. In both cases $g(g(i))=i$. Call a swap of rows in columns $u,v$ **eligible** if $u,v,g(u),g(v)$ are all distinct.

A direction disappears only if every pair realizing it meets $u$ or $v$. The pair $\lbrace u,v\rbrace$ keeps its direction. For any other affected pair, its image under $g$ preserves the direction unless that image also meets $u$ or $v$. The only possible losses therefore come from

```math
\lbrace u,g(u)\rbrace,\qquad \lbrace v,g(v)\rbrace,\qquad \lbrace u,g(v)\rbrace.
```

The remaining pair $\lbrace v,g(u)\rbrace$ has the same direction as the last pair. For transposition, the first two directions are both $(1,1)$. When $n\ge6$ this direction survives among the remaining $n-4$ rooks, which contain either a transposed pair or two fixed rooks. Optimality bounds gains by losses. A swap therefore gains at most three directions under a half-turn and at most one under transposition (`RookSwap` and `RookGain`).

### Count gains by looking at one gap at a time

Fix $u$ and consider $q\ge2$ with $u+q<n$. Let $s=\pi(u+q)$. For each reduced residue $t$ modulo $q$, choose the target row $y=s+t$ if it fits, and $y=s+t-q$ otherwise. These $\varphi(q)$ rows are distinct. They satisfy $0<|y-s|<q$ and $\gcd(|y-s|,q)=1$. If $s\ge\ell$ and $\ell+q\le n$, all lie in $[\ell,n-1]$. Indeed, we subtract $q$ only from a number at least $n$, leaving at least $n-q\ge\ell$.

Swap the rook in column $u$ with the rook in row $y$. The new pair with the rook in column $u+q$ gives $(|y-s|,q)$, since the rook at row $s$ stays put. Each old direction $(a,q)$ rules out at most two rows $s\pm a$. This already accounts for $y=\pi(u)$ whenever it occurs. After excluding other ineligible rows, every remaining row supplies a distinct partner gaining a direction with this $q$. Summing over $q$ counts at most the total gains over all partners, since different $q$ give different directions. This is the double count in `RookRows` and `RookExchange`.

Write $[z]_+=\max(z,0)$.

### Half-turns

Assume $n\ge54$. Take $u=0$ and $n/2\le q<n$. Exclude the row of $T(u)$ and a possible central fixed row. At most $n-q+1$ old directions have this $q$. With at most $n-1$ partners, `RookSwap.Local.half_swap` gives

```math
H(n)=\sum_{n/2\le q \lt n}[\varphi(q)-2(n-q)-4]_+\le3(n-1). \qquad (1)
```

### Transposition

Assume $n\ge150$. Let $J=\lbrace i\mid\pi(i)\ne i\rbrace$ and $r=|J|$. The moved indices occur in pairs, so $r$ is even. The identity scores only one, whereas even an extended order-four optimum scores at least four. Thus $J$ is nonempty. Rotate the board by $180^\circ$ if necessary so that $\ell=\min J$ is at least as close to the left edge as $\max J$ is to the right. Put $B=n-1-\ell$. Then $J\subseteq[\ell,B]$ and $2\le r\le B+1\le n$.

Take $u=\ell$ and $B/2<q\le B$. Since $\ell\le B$, we have $B\ge(n-1)/2$, so $q>1$. A pair giving a direction with this $q$ must involve a moved rook, whose two coordinates lie in $[\ell,B]$. Both gaps are therefore at most $B$, so the larger actual gap equals $q$. By transposition take it horizontally. In the pair of columns $(x,x+q)$, at least one endpoint is moved. Thus $x$ lies in $[0,B-q]$ or $[\ell,\ell+B-q]$, giving at most $2(B-q+1)$ old directions.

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

directions. Adding one for $(1,1)$ gives the following bound. `RookScore.score_bound` counts ordered pairs, so it divides by four instead of two.

```math
S\le F(n,r)=1+\left\lfloor\frac{r(2n-r-2)}4\right\rfloor. \qquad (3)
```

## A finite table that works at every scale

For $x=m/125\ge3872$ with integral $m$, choose an integer $a\ge0$ so that $3872\le x/53^a<205216=53\cdot3872$. Write $y=\lfloor x/53^a\rfloor$. A chain of 545 primes starting after $3872$ and ending at $205399$ supplies $y<p\le129y/128$. For consecutive endpoints $b,p$, starting with $b=3872$, the check gives $b<p\le129b/128$. This covers every $y$ in $[b,p)$. Trial division through $500$ suffices since the entries are at most $250000$.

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

The swap count puts an upper bound on $r$. To get a conflicting lower bound, we exhibit a board scoring more than $1+n^2/12$. This board need not be optimal.

Let $k=\lfloor n/4\rfloor\ge200$. Reverse the first $2k$ entries of the identity permutation. For $0\le i<k$ and $k\le j<3k$, columns $k-1-i$ and $k+j$ have rows $k+i$ and $k+j$. Their sorted gaps are $(j-i,i+j+1)$. The sum and difference recover $2j+1$ and $2i+1$. When those odd numbers are coprime the gaps are primitive, and distinct index pairs give distinct directions.

For $1\le l<k$, let $d=2l+1$ and let $u_l,v_l$ count indices in the two ranges for which $d$ divides the corresponding odd number. Every rejected pair has an odd common divisor between $3$ and $2k-1$. Thus $S\ge2k^2-L$ with $L=\sum_l u_lv_l$. Each divisibility condition picks one residue class modulo $d$, giving $du_l\le k+d$ and $dv_l\le2k+d$.

To bound the sum, use

```math
P_l=\left\lfloor\frac{10k^2}{l}\right\rfloor,\qquad
A_l=k+4k \cdot \mathbf{1}_{l\le32}+20k \cdot \mathbf{1}_{l\le8}.
```

The sum below telescopes because the bound for each $l$ uses $P_l-P_{l+1}$. The three ranges of $l$ give $dA_l\ge60k$. Since $d^2\ge4l(l+1)$, rounding gives $d^2(P_l+1-P_{l+1})\ge40k^2$. Expanding $20(k+d)(2k+d)$ and applying both bounds yields

```math
20u_lv_l+P_{l+1}\le P_l+A_l+21.
```

Summing uses $P_1=10k^2$ and $\sum_l A_l\le k^2+(4\cdot32+20\cdot8)k$, giving $20L\le11k^2+309k$. With $n\le4k+3$ this implies

```math
12S-n^2-12\ge\frac{7k^2-1047k-105}{5}>0.
```

This is `RookFamily.optimum_lower` in `RookGoodList`, using `RookFamily` and `RookLoss`. Together with (3) it forces $n<6r$, since $12S\le12+6nr$.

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

For every $0\le B\le798$ the test succeeds at $t=R(B+1)+2$. The checks also give $R(B+1)\le R(n)<n$ for $B<n$. By parity, $r\le R(n)$. Since $F(n,r)$ is nondecreasing up to $n-1$, (3) contradicts the verified bound $S>F(n,R(n))$ from `RookWitnesses.opt_cut`.

At $n=257$, for example, $R(257)=90$ and $F(257,90)=9496$. A permutation of order $245$ already has $9497$ directions. Extending it by twelve diagonal rooks rules out a symmetric optimum without determining the exact maximum.

### Orders $n\ge800$

For every $0\le B<4000$ the test succeeds at $t=\max(134,\lfloor(B+1)/6\rfloor+1)$. Thus $r<134$ or $6r\le B+1$. Both contradict $n<6r$ and $B+1\le n$. For $B\ge4000$ the two-term estimate above already gives $6r<B+1$.

The two exclusions are `RookSwap.Diagonal.half_excluded` and `RookSwap.Diagonal.excluded`. Every optimum now has eight distinct images. `RookSwap.Images.images_closed` shows that every image has the same set of images. Selecting the lexicographically least placement in each class therefore partitions all optima into groups of eight, proving the count identity in `RookSwap.Count.counts_eq`.

**Verification scope.** The proof uses exhaustive placement enumeration only for $4\le n\le8$. The witness, arithmetic and prime-table checks are finite certificates within the all-orders proof. Lean's `native_decide` uses the compiler and runtime for these computations, as reflected in `Lean.ofReduceBool` and `Lean.trustCompiler` in the printed axiom dependencies.

[Return to rook directions](RookDirections.md) · [Verification guide](VERIFICATION.md)
