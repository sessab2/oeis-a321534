# A finite parity correction for arbitrary board sizes

Here is an optional correction to any gap-set bound $U_n(D)$ from [HighGap.md](HighGap.md). It needs no limiting statements. Take $D$ among the gaps $d\ge n/2$, and put $W=U_n(D)-\mathrm{score}$. Keep the token and charge definitions from [StripBound.md](StripBound.md), now using genuine coprimality.

Choose integers $2\le b\le s<n/2$. At each end of an axis call the outermost $s$ positions a strip and the outermost $b$ positions its core. Join opposite strips at even gaps in $D$. Write $u$ for the smallest degree from a core vertex to the opposite core and $v$ for the smallest degree from any strip vertex to the opposite core. Set

$$
 L=u-\left\lfloor\lceil b/2\rceil/2\right\rfloor,\qquad
 J=\left\lceil\lfloor b/2\rfloor/2\right\rceil.
$$

Assume $L>0$. Choose $0<t\le LJ$ with $z=v-t/L>0$. Otherwise the uncorrected bound remains available.

Take any set $Q$ of odd gaps $q\ge n-s$. For each $q$ let $k=n-q$. Count odd and even positive integers $a<n$ outside $D$ and coprime to $q$, getting $N_1$ and $N_0$ respectively. If $q\notin D$ restrict those counts further to $a<q$. Define

$$
 f(q)=\begin{cases}
 \max\{0,\min(k-\min(N_0,N_1),2k-\max(N_0,N_1))\},&q\in D,\\
 \max\{0,\min(\max(N_0,N_1)-k,\min(N_0,N_1))\},&q\notin D.
 \end{cases}
$$

Let $C$ be the number of coprime unordered distinct pairs in $Q\cap D$. Then for every board

$$
 W\ \ge\ \min\left\{t,\ \frac{\sum_{q\in Q}f(q)-C}{1+|Q|/z}\right\}.
$$

Round a positive right side up to the next integer before subtracting from $U_n(D)$.

**Proof.** Suppose $W<t$. As in the strip argument, for each axis and index parity, core majority colors must be opposite. Equal majorities would give at least $JL$ monochromatic edges, since every vertex has at most $\lfloor\lceil b/2\rceil/2\rfloor$ neighbors in an opposite core minority. Across all four graphs there are at most $W/L$ minority vertices in cores. Any strip vertex disagreeing with its core majority then contributes at least $v-W/L\ge z$ monochromatic edges to opposite core majority vertices. Hence there are at most $R=W/z$ errors.

Each axis now predicts a fixed parity for the other gap of a pair at $q$, with at most $R$ exceptions across both axes. If $q\in D$, count tokens failing to supply distinct labels with the other coordinate outside $D$. Opposite predictions give a deficit of at least $k-\min(N_0,N_1)-R$, equal predictions at least $2k-\max(N_0,N_1)-R$. If $q\notin D$, count missing outside labels with larger coordinate $q$. Now opposite predictions give at least $\max(N_0,N_1)-k-R$ missing and equal predictions at least $\min(N_0,N_1)-R$. These counts are nonnegative. Prefer charging outside $Q$ whenever possible. At most $C$ counted tokens can be charged. Consequently $W\ge\sum f(q)-|Q|W/z-C$, proving the bound.
