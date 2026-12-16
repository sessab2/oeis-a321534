# Verification of the nine tour identities

Start with the [illustrated proof](../../Tours/README.md). From the root of this repository use Lean 4.24.0 and Python 3.9 or newer.

~~~sh
python3 -B chess/verify.py Tours
python3 -B chess/lean/Tours/check_counts.py
~~~

The first command builds all five modules in an empty temporary directory, treats warnings as errors, and checks each axiom report against its recorded output. The second independently constructs the moves, enumerates self-avoiding paths by a depth-first traversal and compares the resulting quadratics, initial terms and numerator coefficients to the Lean source.

## Reading the formalization

1. [Walks.lean](Walks.lean) defines legal ordered routes and their starting positions. Paths are stored with the latest square first. The theorem **Walks.count_exact** proves that the board list contains every legal path exactly once and has the stated count for every duplicate-free set of moves.
2. [Polynomial.lean](Polynomial.lean) proves the quadratic and the finite criterion for a generating function. **Knight.GF** is the coefficient identity after multiplication by $(1-X)^3$. Degree zero is included. Negative indices have value zero.
3. [Counts.lean](Counts.lean) defines the two move sets and nine piecewise answers. The first coordinate increases to the right and the second downward. The theorem **Walks.A187173**, for example, equates the board count for two jumps with the piecewise formula at every side. The other eight theorem names follow the same convention. The largest case enumerates 706,880 paths from the origin. The proof uses a verified running sum to keep the stack small.
4. [Series.lean](Series.lean) contains **every_row**, **every_recurrence** and **every_series** in namespace Walks. For the specific identities, **gf187173** through **gf187177** and **gf187851** through **gf187854** give the expanded numerators in ascending degree.
5. [Sharp.lean](Sharp.lean) proves the exact threshold for both pieces at every length of at least two moves, and the degree and sign of the final numerator coefficient. The extra closed expressions for the last coefficient in the paper have written proofs.

The general results use only propext, Classical.choice and Quot.sound or subsets thereof. The specific enumerations for A187852, A187853 and A187854 use native_decide. Their proofs also trust the Lean compiler. See the [count audit](counts-axioms.txt), [series audit](series-audit.txt) and [cutoff audit](sharp-audit.txt).

For a quick evaluation of a large case use the proven closed form such as `#eval Walks.f187854 10`. Directly evaluating the reference list sum can exceed Lean's interpreter stack. The verified computation in Counts.lean avoids this.

AI-assisted work for independent review. No priority or external acceptance is claimed.
