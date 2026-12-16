#!/usr/bin/env python3
"""Recheck the A321534 proof and its supporting computations from source."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ENUM = ROOT / "enumeration"
AXIOMS = {"propext", "Classical.choice", "Quot.sound",
          "Lean.ofReduceBool", "Lean.trustCompiler"}


def require(condition, message):
    if not condition:
        sys.exit("FAILED — " + message)


def run(*args, show=True):
    print("+", *args, flush=True)
    result = subprocess.run(args, cwd=ROOT, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, encoding="utf-8")
    if show or result.returncode:
        print(result.stdout, end="", flush=True)
    result.check_returncode()
    return result.stdout


def check_proof(lean, modules):
    version = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    require(f"version {version}," in run(lean, "--version"),
            f"expected Lean {version}, as pinned in lean-toolchain")
    generated = run(sys.executable, "lean/check_lean.py", "--merge", show=False)
    require(generated == (ROOT / "A321534.lean").read_text(encoding="utf-8"),
            "standalone source differs from the merged modules")
    log = run(lean, "-DwarningAsError=true", "A321534.lean")
    for theorem in ("asymmetric", "eight_images", "count_relation", "oeis_A321534"):
        name = "RookTheorem." + theorem
        match = re.search(re.escape("'" + name + "' depends on axioms: ") + r"\[([^\]]*)\]", log)
        require(match, "missing axiom audit for " + name)
        found = {x.strip() for x in match[1].split(",")}
        require(found == AXIOMS, f"unexpected axioms for {name} — {sorted(found)}")
    require("sorryAx" not in log, "an admitted proof was found")
    if modules:
        run(sys.executable, "lean/check_lean.py", "--lean", lean)
    print("Lean accepted the proof. Finite evaluations rely on the Lean compiler.")


def check_enumeration(full):
    cxx = os.environ.get("CXX", "c++")
    require(shutil.which(cxx), "install GCC or Clang, or set CXX to its executable")
    with tempfile.TemporaryDirectory(prefix="rook-enum-") as tmp:
        binary = str(Path(tmp) / "rooks")
        run(cxx, "-std=c++17", "-O3", "enumeration/enumerate_rooks.cpp", "-o", binary)
        rows = (ENUM / "representatives.txt").read_text().splitlines(keepends=True)
        pos = 0
        last = 18 if full else 12
        for n in range(4, last+1):
            result = run(binary, str(n), show=False).splitlines(keepends=True)
            require(result and result[-1].startswith(f"n={n} "), f"bad summary at n={n}")
            require(result == rows[pos:pos+len(result)], f"search mismatch at n={n}")
            print(result[-1], end="", flush=True)
            pos += len(result)
        if full:
            require(pos == len(rows), "extra records in representatives.txt")
        print(f"Exhaustive search matches every listed representative through n={last}.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--modules", action="store_true",
                        help="also compile all 25 Lean modules individually")
    parser.add_argument("--exhaustive", action="store_true",
                        help="repeat the entire C++ search through order 18")
    parser.add_argument("--smoke", action="store_true",
                        help="compile the C++ search and compare orders 4 through 12")
    args = parser.parse_args()
    lean = shutil.which(os.environ.get("LEAN", "lean"))
    require(lean, "put Lean 4.24.0 on PATH or set LEAN to the executable")
    require(not os.environ.get("PYTHONOPTIMIZE") and __debug__,
            "run Python without optimization to keep all assertions enabled")
    check_proof(os.path.abspath(lean), args.modules)
    run(sys.executable, "lean/finite_lean_crosscheck.py")
    run(sys.executable, "lean/cutoff_audit.py")
    run(sys.executable, "docs/verify_symmetry.py")
    report = run(sys.executable, "enumeration/check_representatives.py")
    require(report == (ENUM / "exact_counts.txt").read_text(), "count table mismatch")
    if args.exhaustive or args.smoke:
        check_enumeration(args.exhaustive)
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
