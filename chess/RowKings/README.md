# Kings in each row of a square board

![A seven by seven board with alternating rows and an eight by eight board with column pairs labeled A, A, B, B. Green kings occupy odd rows and orange kings occupy even rows.](../../problems/figures/A390419.svg)

[From six boards to 1,550](../../problems/A390419.md) · [Earlier work](../../literature/kings.md) · [All problems](../../README.md)

[OEIS A390419](https://oeis.org/A390419), by Hamidreza Maleki Tirabadi, counts ways to put $k$ nonattacking kings in each row. Different sets of occupied squares count separately, even when one is a reflection of another. Prescribing the column counts too leads to the [balanced kings problem](../BalancedKings/README.md).

## Counting near the smallest board

For $k>0$ and at least two rows, the [paper](RowKings.pdf) counts the two smallest board sizes that work.

| Side | Counting idea | Example for $k=2$ |
| --- | --- | --- |
| $4k-1$ | Choose $k$ of the $2k$ odd columns for row one. Every later row is forced. | 6 boards |
| $4k$ | Label each column pair A for odd rows or B for even rows. Each word gives a tree of $2k+2$ vertices. Its walks count boards. | 1,550 boards |

The [table](RowKings.csv) gives both counts for $1\le k\le14$. The [Lean proofs](../lean/RowKings/README.md) establish both formulas for every positive $k$. The [support theorem](../lean/RowKings/Support.md) gives the exact existence criterion and proves that the count strictly increases as the board grows from side $4k-1$ onward.

## Asymptotic supplement

At side $4k$, the paper replaces the general OEIS transfer matrix with these trees to estimate growth as $k$ increases. [RowKingsAsymptotic.pdf](RowKingsAsymptotic.pdf) sharpens the estimate in a written proof.

Run `python3 -B check_asymptotic.py` to check the marked-run sum by brute force through $k=9$ and reproduce [asymptotic-checks.txt](asymptotic-checks.txt). The large values there describe the auxiliary sum. The proof relates it to the board count in the limit.

## Reproduce the counts

Run these commands here with Python 3.9+ and a C++17 compiler supporting 128-bit integers, such as Clang or GCC.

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

All counts use exact integers. Both C++ programs stop on overflow. Python’s final approximation may vary in the last digit.

1. [check_row_kings.py](check_row_kings.py) counts edge walks and checks both widths independently by row transitions through $k=4$. It compares selected values with the OEIS triangle and [A390782](https://oeis.org/A390782), [A390920](https://oeis.org/A390920) and [A390984](https://oeis.org/A390984).
2. [walks.cpp](walks.cpp) counts vertex walks. For a fixed number of A’s in a prefix, the possible numbers of B’s form an interval of neighbors.
3. [threshold.cpp](threshold.cpp) tracks prefix lengths. When two consecutive row pairs share an even row, only A’s can lie between their cuts. Each run of $l$ A’s gives $l+1$ interchangeable cuts. Replace each count in that interval by the old interval sum. For a shared odd row, use B’s.

The three word counts double the contribution from words starting in A. Reversing the rows swaps A and B, pairing each such board with one whose word starts in B. The independent row checks skip this shortcut.

## Rebuild the paper

Run pdfLaTeX twice each on [RowKings.tex](RowKings.tex) and [RowKingsAsymptotic.tex](RowKingsAsymptotic.tex) with REVTeX 4.2 and TikZ installed.

AI-assisted work for independent review. No claim of priority or external acceptance.
