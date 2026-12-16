"""Compile the Lean proof and compare independent exact counts. Standard library only."""
from ast import literal_eval, parse
from itertools import combinations, product
import os
from pathlib import Path
import shutil
from subprocess import check_output
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
TOOLCHAIN = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]


def run(lean, *args, **kwargs):
    return check_output([lean, *args], cwd=ROOT, text=True, **kwargs)


def stirling(m):
    """Counts of permutations on m letters by number of cycles."""
    values = [1]
    for r in range(m):
        values = [x + r*y for x, y in zip([0] + values, values + [0])]
    return values


def parity_count(n, c):
    """A permutation preserving parity is a pair on the n even and n+1 odd letters."""
    evens, odds = stirling(n), stirling(n+1)
    return sum(v*odds[c-j] for j, v in enumerate(evens) if 0 <= c-j <= n+1)


def direct_boards(n, k):
    squares = product(range(n), repeat=2)
    return sum(len({i+j for i, j in board}) == k for board in combinations(squares, k))


def main():
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    exe = shutil.which(os.environ.get("LEAN", "lean"))
    if not exe:
        raise SystemExit(f"Put Lean {TOOLCHAIN} on PATH or set LEAN to the executable.")
    lean = os.path.abspath(exe)
    assert f"version {TOOLCHAIN}," in run(lean, "--version")
    with TemporaryDirectory() as tmp:
        log = run(lean, "-DwarningAsError=true", "-o", str(Path(tmp)/"Semibishops.olean"),
                  "Semibishops.lean")
        assert log.strip() == (ROOT/"build.txt").read_text().strip()
        for name in ["placements_and_cycles", "oeis_A187235", "count_all",
                     "oeis_count", "eval_correct"]:
            assert (f"'Semibishops.{name}' depends on axioms: "
                    "[propext, Classical.choice, Quot.sound]") in log
        print(log, end="")
        output = run(lean, "-DwarningAsError=true", "Examples.lean",
                     env={**os.environ, "LEAN_PATH": tmp})
    actual = [literal_eval(item.value) for item in parse(output).body]
    reference = [literal_eval(item.value) for item in parse((ROOT/"examples.txt").read_text()).body]
    assert actual == reference
    cells, perm, row3, terms = actual
    assert cells == [(0, 0), (1, 0), (1, 2)]
    assert perm == [2, 5, 4, 3, 0, 1, 6]
    assert row3 == [1, 9, 31, 51, 40, 12]
    assert len(terms) == 100
    for n, value in enumerate(terms, start=1):
        assert value == parity_count(n, n+1), n
    print("Lean agrees with unsigned Stirling counts at all orders 1 through 100.")
    for n in range(1, 5):
        for k in range(2*n):
            assert direct_boards(n, k) == parity_count(n, 2*n+1-k)
    print("Direct square-set enumeration agrees for all piece counts through order 4.")


if __name__ == "__main__":
    main()
