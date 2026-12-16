# Counting completions by selected directions

The recurrence below computes an exact histogram of the numbers of selected directions attained by completions of a partial permutation. Keeping all directions on the empty board gives A321531 as the largest occupied bin and A321532 as the size of that bin. Selecting only long directions gives a useful bound at internal search nodes.

Let $P$ be the fixed rooks, $X,Y$ the free columns and rows, and $W$ any chosen set of primitive directions. Set $K=W\cap D(P)$, where $D$ denotes the direction set. Label each free cell $z$ by
$$
 L(z)=\{d(z,p):p\in P\}\cap (W\setminus K).
$$
Join two compatible free cells by an edge labeled $d$ whenever their direction $d$ belongs to $W\setminus K$ and neither endpoint already has that label.

For a perfect matching of free columns to free rows, the desired set is $K$ together with all labels on its selected cells and on edges between those cells. Use monomials $e_A$ indexed by sets of labels, with $e_A e_B=e_{A\cup B}$. The coefficient of $e_A$ counts completions whose new labels are exactly $A$.

**Recurrence.** When no edges remain the polynomial is the ordinary permanent over these monomials with entries $e_{L(z)}$ for allowed cells and zero otherwise. Evaluate it by the usual subset recurrence on remaining rows. Otherwise choose any cell $z$ incident to an edge.

* In the exclusion branch delete $z$ and its incident edges.
* In the inclusion branch remove its row and column. Add each incident edge label to the other endpoint if retained. Forget edges whose labels are already supplied by $z$ or by an endpoint. Multiply the resulting polynomial by $e_{L(z)}$.

Add the two branches. This is exact since every completion follows precisely one branch and preserves its label union. Bin $e_A$ at $|K|+|A|$. Equivalently, if $F(U)$ is the number of completions whose new labels are all in $U$, the coefficient at $e_A$ is $\sum_{U\subseteq A}(-1)^{|A|-|U|}F(U)$ by inclusion-exclusion. When no edges remain, each $F(U)$ is the ordinary zero-one permanent allowing only cells with $L(z)\subseteq U$.

**Structural constraint.** If all larger components in $W$ exceed $\max(\operatorname{diam}X,\operatorname{diam}Y)$, no two free rooks can supply such a direction. There are no edges. Choose numbers $0\le w_d\le1$ for $d\in W\setminus K$ and row and column potentials satisfying
$$
 \alpha_x+\beta_y\ge \sum_{d\in L(x,y)}w_d.
$$
Every completion has at most
$$
 |K|+\sum_{d\in W\setminus K}(1-w_d)+\sum_{x\in X}\alpha_x+\sum_{y\in Y}\beta_y
$$
directions in $W$. Indeed, charge $1-w_d$ once for each realized new label and charge its remaining weight to any one cell carrying it. The potentials sum independently of the chosen matching. Taking every weight equal to one already improves some gap bounds.

For any valid outside bound $U$ on directions not in $W$, and any known score $M$, the number of completions scoring at least $M$ is at most the total of projected bins with index at least $M-U$. In particular the count of optimal completions is bounded this way whenever $M$ is an attained score.

## A finite example at order 18

Fix columns $0,\ldots,6$ to rows $(0,2,15,1,17,14,16)$. The free columns are $7,\ldots,17$ and free rows $3,\ldots,13$. Select larger components $q\ge13$. There are 46 possible directions outside this selection and seven selected directions already present.

For $q\ge9$, each new direction requires a different unresolved row or column pair at gap $q$. Capping by the number of possible directions for each $q$, the separate upper bounds at $q=13,14,15,16,17$ are $10,6,4,3,2$. All smaller components retain their full allowances. This gives 71, so this test alone permits a tie with the known score 71.

With all weights equal to one, the following potentials in increasing coordinate order satisfy the 121 inequalities.
$$
 \alpha=(0,0,0,0,0,0,1,2,3,3,4),\qquad
 \beta=(2,1,0,0,0,0,0,0,0,0,1).
$$
They give $46+7+13+4=70$, excluding all $11!$ completions. The exact projected histogram strengthens the upper bound to $46+22=68$. Precisely 1,242 completions attain 22 selected directions. This last count concerns the projection alone.

Run `python3 projected_counts.py` to verify the example. The program also checks the full score distributions for orders 3 through 7 against direct enumeration. For the example it computes one permanent using 2,048 subset states, with multiple label sets possible per state.
