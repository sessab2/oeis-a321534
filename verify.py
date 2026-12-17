#!/usr/bin/env python3
"""Recheck the rook and chessboard proofs and their supporting computations."""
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


def audit_axioms(log, namespace, theorems):
    require("sorryAx" not in log, "an admitted proof was found")
    for theorem in theorems:
        name = f"{namespace}.{theorem}"
        match = re.search(re.escape("'" + name + "' depends on axioms: ") + r"\[([^\]]*)\]", log)
        require(match, "missing axiom audit for " + name)
        found = {x.strip() for x in match[1].split(",")}
        require(found == AXIOMS, f"unexpected axioms for {name} — {sorted(found)}")


def check_proof(lean, modules):
    version = (ROOT / "lean-toolchain").read_text().strip().split(":v")[-1]
    require(f"version {version}," in run(lean, "--version"),
            f"expected Lean {version}, as pinned in lean-toolchain")
    generated = run(sys.executable, "lean/check_lean.py", "--merge", show=False)
    require(generated == (ROOT / "A321534.lean").read_text(encoding="utf-8"),
            "standalone source differs from the merged modules")
    log = run(lean, "-DwarningAsError=true", "A321534.lean")
    audit_axioms(log, "RookTheorem", ("asymmetric", "eight_images", "count_relation", "oeis_A321534"))
    witnesses = run(lean, "-DwarningAsError=true", "order19/Witnesses19.lean")
    audit_axioms(witnesses, "RookSmall", ("twenty_four", "lower_bound"))
    if modules:
        run(sys.executable, "lean/check_lean.py", "--lean", lean)
    print("Lean accepted the proof. Finite evaluations rely on the Lean compiler.")


def check_enumeration(full):
    cxx = os.environ.get("CXX", "c++")
    require(shutil.which(cxx), "install GCC or Clang, or set CXX to its executable")
    with tempfile.TemporaryDirectory(prefix="rook-enum-") as tmp:
        binary = str(Path(tmp) / "rooks")
        runners = str(Path(tmp) / "runners")
        run(cxx, "-std=c++17", "-O3", "chess/Moves/runner_count.cpp", "-o", runners)
        run(runners)
        ten = str(Path(tmp) / "ten")
        run(cxx, "-std=c++17", "-O3", "chess/Uncrossed/ten.cpp", "-o", ten)
        require(run(ten) + run(ten, "--late") + run(ten, "--control")
                == (ROOT / "chess/Uncrossed/ten.txt").read_text(), "knight search mismatch")
        if full:
            require(run(ten, "--classify") == (ROOT / "chess/Uncrossed/classify.txt").read_text(),
                    "knight classification mismatch")
        run(cxx, "-std=c++17", "-O3", "enumeration/enumerate_rooks.cpp", "-o", binary)
        near = str(Path(tmp) / "near")
        run(cxx, "-std=c++17", "-O3", "chess/Diagonals/near.cpp", "-o", near)
        require(run(near).strip() == "All three arithmetic bounds passed for 32 <= n <= 262144.",
                "near-diagonal inequality check failed")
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
    run(sys.executable, "-B", "problems/check_pages.py")
    check_proof(os.path.abspath(lean), args.modules)
    run(sys.executable, "-B", "any-order/verify.py", "--lean")
    run(sys.executable, "check_paper.py")
    run(sys.executable, "order19/check19.py")
    run(sys.executable, "lean/finite_lean_crosscheck.py")
    run(sys.executable, "lean/cutoff_audit.py")
    run(sys.executable, "docs/verify_symmetry.py")
    report = run(sys.executable, "enumeration/check_representatives.py")
    require(report == (ENUM / "exact_counts.txt").read_text(), "count table mismatch")
    summary = ["n,A321531,A321532,A321534"]
    for line in report.splitlines() + [(ROOT / "order19/representatives19.txt").read_text().splitlines()[-1]]:
        summary.append(",".join(part.split("=")[1] for part in line.split()))
    require(summary == (ROOT / "order19/counts4-19.csv").read_text().splitlines(), "CSV mismatch")
    if args.exhaustive or args.smoke:
        check_enumeration(args.exhaustive)
    run(sys.executable, "-B", "chess/verify.py")
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
