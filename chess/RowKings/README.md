# Kings in each row of a square board

![A seven by seven board with alternating rows and an eight by eight board with column pairs labeled A, A, B, B. Green kings occupy odd rows and orange kings occupy even rows.](../../problems/figures/A390419.svg)

[From six boards to 1,550](../../problems/A390419.md) · [All problems](../../README.md)

[RowKings.pdf](RowKings.pdf) proves two formulas and a growth rate near the boundary of [OEIS A390419](https://oeis.org/A390419) by Hamidreza Maleki Tirabadi. The prescribed count applies to every row. There is no column requirement. The argument labels placements on the board, so a reflection is counted separately whenever it gives a different set of occupied squares.

The entry gives a general transfer matrix on all admissible row configurations. The note specializes to widths $4k-1$ and $4k$. At the first width, a choice of $k$ among $2k$ odd columns determines the entire board. At the second, the sum over balanced words uses a tree with only $2k+2$ vertices for each word. All three results in the note are mathematical proofs for arbitrary positive $k$. The programs check finite counts independently of the asymptotic argument.

[RowKings.csv](RowKings.csv) lists the two exact counts for each $1\le k\le14$. The fixed parameter is $k$ and the side lengths are $4k-1$ and $4k$. These are diagonals through the triangle.

The [Lean proofs](../lean/RowKings/README.md) cover both exact formulas. The [support theorem](../lean/RowKings/Support.md) establishes the precise range of positive counts and strict growth after the threshold.

## Asymptotic supplement

[RowKingsAsymptotic.pdf](RowKingsAsymptotic.pdf) proves the sharper equivalent using the tree from the first note. Its [source](RowKingsAsymptotic.tex) also needs two passes of pdfLaTeX. The asymptotic result is a written argument for independent mathematical review. It has no claimed numerical accuracy at the small sizes tabulated here.

Run `python3 -B check_asymptotic.py` to check the finite marked-run sum by brute force through $k=9$ and reproduce the approximations in [asymptotic-checks.txt](asymptotic-checks.txt). The large-order values in that output refer only to the auxiliary sum. The proof compares the two quantities in the limit.

## Reproduce the counts

Run the commands below from the directory containing this file. Use Python 3.9 or newer and a C++17 compiler with 128-bit integer support, such as Clang or GCC.

~~~sh
python3 -B check_row_kings.py --through 11 > py-output.txt
diff counts.txt py-output.txt
c++ -O3 -std=c++17 walks.cpp -o walks
c++ -O3 -std=c++17 threshold.cpp -o threshold
./walks 14 > from-walks.txt
./threshold 14 > from-thresholds.txt
diff walks.txt from-walks.txt
diff thresholds.txt from-thresholds.txt
diff from-walks.txt from-thresholds.txt
~~~

The Python output ends with a floating-point approximation. Its last digit may vary. All board counts use exact integers. Both C++ programs detect overflow and stop if it occurs. The default smaller runs work without arguments.

1. [check_row_kings.py](check_row_kings.py) counts walks directly on the edges and also computes both widths by ordinary row transitions for $k=1,2,3,4$. It compares selected values with the OEIS triangle and the columns [A390782](https://oeis.org/A390782), [A390920](https://oeis.org/A390920) and [A390984](https://oeis.org/A390984).
2. [walks.cpp](walks.cpp) counts vertex walks by finding the consecutive interval of allowed neighbors of each vertex. For a fixed number of A letters in a prefix, the possible numbers of B letters form just such an interval.
3. [threshold.cpp](threshold.cpp) keeps a count for each possible prefix length at the current pair of rows. Two consecutive lengths are compatible when the intervening letters all belong to the unshared row parity. Thus, on the transition through an even row, the thresholds along each run of A letters can be chosen interchangeably. During a transition through an odd row use the B runs. The inclusive interval of thresholds for a run of length $l$ has $l+1$ members. Replace every count in each interval by the old interval sum.

All three implementations use the same word representation and double the counts for words starting in A. Complementing each letter and reversing the row order gives a bijection to words starting in B. The uncompressed row checks use no such reduction.

## Rebuild the paper

Run pdfLaTeX twice on [RowKings.tex](RowKings.tex) with REVTeX 4.2 and TikZ installed. All figures are drawn in the source.

AI-assisted work for independent review. No claim of priority or external acceptance.
