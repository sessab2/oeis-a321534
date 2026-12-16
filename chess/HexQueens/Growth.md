# More ways to grow a hexagon

[OEIS A309746](https://oeis.org/A309746) asks how many ways we can put one safe queen in every row of a hexagon. A full board with $m$ queens has side $(m+1)/2$.

**Start at 79 queens.** At every step, choose either rule.

$$
m \longmapsto 343m
\qquad\text{or}\qquad
m \longmapsto 343m+24.
$$

The first step takes side 40 to **13,549 or 13,561**. Both rules preserve symmetry under a 60° turn. After $k$ steps we reach exactly $2^k$ sizes. To recover the choices, read the remainder modulo 343, subtract it and divide by 343. Repeat until you reach 79.

An optional final step $m\mapsto49m+4$ gives up the symmetry requirement. Applied directly to the starting board, it gives side **1,938**.

The [seven-queen construction](HexQueens.pdf) gives side lengths congruent to 4 modulo 7. Adding 24 queens reaches remainder 2, and adding 4 reaches remainder 6. Existence for all sides from 12 onward remains open here.

## More solutions at the same size

Replace each queen $p$ by a copy of the seven-cell pattern $Q$ around $7p$. We can flip any copy by swapping $x$ and $y$. The flip preserves the set of labels on each axis, so every choice is safe.

How do we know the boards differ? Round each coordinate to the nearest multiple of seven and divide by seven to recover its parent. Each group of seven then reveals its orientation. The offset $(1,2,-3)$ occurs only in the original pattern. Thus each of the $2n-1$ queens contributes an independent choice. Writing $A(n)$ for the count at side $n$, we get

$$
A(7n-3)\ge 2^{2n-1} A(n)\qquad(n\ge1).
$$

For instance, each of the two side-four solutions gives $2^7=128$ distinct boards of side 25. [Lean verifies this inequality](../lean/HexQueens/Independent.lean).

## Why the two growth rules work

Write $r$ for the radius, one less than the side length, so $m=2r+1$. Each cell has three integer coordinates $(x,y,z)$ with sum zero, all between $-r$ and $r$. For the queens to be safe each of the six labels

$$
x,\quad y,\quad z,\quad x-y,\quad y-z,\quad z-x
$$

must take distinct values. We call the last three the differences.

Each step must preserve safety and sixfold symmetry, keep the center occupied and leave gaps at difference magnitudes **1, $r$ and $r+1$**. We use those gaps in step 3. The 79-queen [starting position](check_growth.py) satisfies all these conditions.

### 1. Make larger copies

Begin with the center and the six rotations of $(1,2,-3)$. Call this seven-cell pattern $Q$. Each coordinate on it takes all the values from $-3$ to $3$. Each difference takes the values $0,\pm1,\pm4,\pm5$. Either list gives every remainder modulo 7 exactly once.

Form $T$ from all sums $49u+7v+w$ with $u,v,w$ in $Q$. Along each axis the 343 points give distinct remainders modulo 343. To see this, reduce a label modulo 7 to identify $w$, subtract that digit, divide by 7 and repeat. In particular, each coordinate covers $-171$ through $171$ exactly once. The differences have magnitude at most $5(49+7+1)=285$.

Replace each **noncentral** old queen $p$ by the 343 queens $343p+T$. Equal labels would first identify the same point of $T$ by their remainders, then the same parent queen by safety. Every coordinate now covers all magnitudes from 172 through $343r+171$, with both signs. Since a difference on a noncentral queen had magnitude at least 2, the new differences have magnitude at least $2\cdot343-285=401$.

### 2. Choose the center

For **$343m$**, fill the hole with the 343-queen pattern **FULL**. Its coordinates each run from $-171$ through $171$. Its differences avoid $\pm1$ and have magnitude at most 342. This completes a board of radius $R=343r+171$.

For **$343m+24$**, set $R=343r+183$. We need twelve extra rows on each side. Fill the center with **PATCH**, which leaves out magnitudes $1,2,3,6,7,9$ in each coordinate. Its differences obey the same restrictions as FULL.

To fill the missing rows, add the six rotations of each point

$$
(R-i,\ j-R,\ i-j)
$$

for the six pairs $(i,j)$ in the table. The rotations of a triple are its three cyclic orders and their negatives.

| $i$ | $j$ | $j-i$ | $i+j$ | $j-2i$ | $i-2j$ |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 0 | 3 | 3 | 3 | 3 | −6 |
| 1 | 8 | 7 | 9 | 6 | −15 |
| 2 | 11 | 9 | 13 | 7 | −20 |
| 4 | 10 | 6 | 14 | 2 | −16 |
| 5 | 6 | 1 | 11 | −4 | −7 |
| 7 | 9 | 2 | 16 | −5 | −11 |

The first two columns use each number from 0 to 11 once. They supply the twelve outer magnitudes. The third column supplies precisely the six gaps in PATCH. Each magnitude occurs with both signs in each coordinate.

### 3. Check the differences

For both rules, a difference coming from a larger copy has the form $343d+s$, where $d$ was an old difference and $|s|\le285$. Since $|d|$ avoids $r,r+1$, its new magnitude is **at most $343r-58$ or at least $343r+401$**. In particular the copies miss $R,R+1$. The center patterns miss these values too.

For the second rule each added group gives both signs of

$$
2R-(i+j),\qquad R+(j-2i),\qquad R+(i-2j)
$$

in each difference. The six largest magnitudes are distinct by the fourth column. They exceed $686r+285$, the largest possible magnitude in the copies. The remaining twelve lie in the empty interval around $R$ and are distinct by the final two columns. None equals $R$ or $R+1$. All exceed 342, since $r\ge39$.

Both rules preserve safety and the gaps, include the center and respect a 60° turn. We can repeat either rule indefinitely.

## An optional last step

Use the smaller tile $7u+v$ with $u,v$ in $Q$. Replace each noncentral queen $p$ by $49p$ plus this tile. The same digit argument gives coordinates of magnitudes 25 through $49r+24$. The differences have magnitudes from 58 to $98r+40$ and avoid the open interval $(49r-9,49r+58)$.

Choose $R=49r+26$. The 47-queen pattern **FINAL** covers $-24$ through $24$ except $\pm1$ in each coordinate. Its differences have magnitudes at most 48. Add the six rotations of $(R,1-R,-1)$. They fill the missing magnitudes $1,R-1,R$ and supply differences of magnitudes $R-2,R+1,2R-1$. The first two fit in the gap and the third exceeds $98r+40$. This completes a safe board.

## Checking the fixed patterns

The [self-contained checker](check_growth.py) lists every fixed pattern. A pair $(a,b)$ stands for the six rotations of $(a,b,-a-b)$, with the center included once per pattern. For FINAL the list gives the second coordinate in order of the first. The script checks every required label set and constructs all three examples. Run it with Python 3.9 or newer.

~~~sh
python3 -B check_growth.py
~~~

The two growth rules and final step use the written proof above with finite certificates. [Lean covers the seven-cell construction](../lean/HexQueens/README.md).
