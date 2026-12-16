# Recovering the score counts by interpolation

[coefficient.py](coefficient.py) computes the same score polynomial as the signed sum in [AnyOrder.pdf](AnyOrder.pdf). It provides a separate way to check the answer using polynomial arithmetic. The arrays have $n^n$ entries, so this is only useful at small orders.

Let $x_i$ be the row chosen in column $i$. Reduce each variable modulo $g(X)=\prod_{j=0}^{n-1}(X-j)$ and call the result $\operatorname{red}$. Reduction preserves values on the entire grid $\{0,\ldots,n-1\}^n$. Two reduced polynomials agreeing on the grid coincide by interpolation in one variable at a time.

## Enforcing the row and direction conditions

The signed squared Vandermonde vanishes whenever a row repeats.

$$
 V(x)=(-1)^{\binom n2}\prod_{i<j}(x_i-x_j)^2.
$$

For $1\le h<n$, define

$$
 L_h(u)=\prod_{\substack{1\le s<n\\s\ne h}}\frac{u-s^2}{h^2-s^2}.
$$

On a legal board $L_h((x_i-x_j)^2)$ indicates a row gap of exactly $h$. Write $\delta(a,b)$ for the sorted gaps divided by their gcd. For each possible primitive direction $d$ form

$$
 A_d(x)=\prod_{\substack{0\le i<j<n,\ 1\le h<n\\ \delta(j-i,h)=d}}
 \big(1-L_h((x_i-x_j)^2)\big).
$$

On legal boards $A_d=1$ if direction $d$ is missing and $A_d=0$ if it occurs. Thus $z+(1-z)A_d$ contributes a single factor of $z$ for each direction present.

## Extracting one coefficient

The desired polynomial is

$$
 H_n(z)=[x_0^{n-1}\cdots x_{n-1}^{n-1}]
 \operatorname{red}\left(V(x)\prod_d\big[z+(1-z)A_d(x)\big]\right).
$$

To see this, associate to each permutation $p$ the reduced polynomial

$$
 E_p(x)=\prod_{i=0}^{n-1}\ \prod_{\substack{0\le r<n\\r\ne p_i}}(x_i-r).
$$

On the grid it vanishes everywhere except at $p$, where it equals $V(p)$. Each pair $i<j$ contributes $(p_i-p_j)(p_j-p_i)$. Thus the reduced product in the coefficient formula equals $\sum_p z^{S(p)} E_p(x)$, where $S(p)$ is the score of $p$. Each $E_p$ has the specified coefficient equal to one. This proves the formula, including $n=1$ by empty products.

## Exact integer arithmetic

The program evaluates at $z=n!+1$, so the base-$z$ digits are the counts. It stores polynomials in the falling factorial basis $f_j(X)=\prod_{i=0}^{j-1}(X-i)$. Multiplication uses $X f_j=f_{j+1}+j f_j$ with $f_n=0$ after reduction. The coefficient of the highest basis element is unchanged because every basis polynomial is monic.

During the gap tests, any intermediate projection retains an integer linear combination of the $E_p$, up to the single global sign. Each $E_p$ has integer coefficients in the falling factorial basis by the multiplication rule. This explains why the rational denominators in the interpolation formula divide exactly. The program checks every division.
