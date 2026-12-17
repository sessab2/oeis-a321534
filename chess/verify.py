#!/usr/bin/env python3
"""Rebuild the chess proofs from source in isolated temporary directories."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
COMPILER = {"Lean.ofReduceBool", "Lean.trustCompiler"}
# Ordered by imports. The file after the module name records its expected output.
PROOFS = {
    "Uncrossed": [("Uncrossed", "audit.txt"), ("Ten", "ten-audit.txt"),
                  ("Dense", "dense-audit.txt"), ("Upper", "upper-audit.txt")],
    "Tours": [("Walks", "Walks.audit.txt"), ("Polynomial", "polynomial-audit.txt"),
              ("Counts", "counts-axioms.txt"), ("Series", "series-audit.txt"),
              ("Sharp", "sharp-audit.txt")],
    "Border": [("BorderFull", "full-audit.txt"), ("RunnerUp", "runnerup-audit.txt"),
               ("RunnerOne", "runnerone-audit.txt"), ("RunnerCert", "runnercert-audit.txt"),
               ("RunnerAll", "runnerall-audit.txt")],
    "RookMoves": [("RooksComplete", "complete-check.txt"), ("RookCounts", "counts-axioms.txt"),
                  ("RookSmall", "small-axioms.txt"), ("RookOrbits", "orbit-check.txt"),
                  ("FixedBound", "checks/fixed-axioms.txt"),
                  ("FixedMax", "checks/fixed-max-axioms.txt"),
                  ("FixedLines", "checks/fixed-lines-axioms.txt"),
                  ("FixedEdges", "checks/fixed-edges-axioms.txt"),
                  ("FixedCorners", "checks/fixed-corners-axioms.txt"),
                  ("FixedTotals", "checks/fixed-totals-axioms.txt"),
                  ("FixedSplit", "checks/fixed-split-axioms.txt"),
                  ("FixedBalanced", "checks/fixed-balanced-axioms.txt"),
                  ("FixedBonus", "checks/fixed-bonus-axioms.txt"),
                  ("Fixed", "checks/fixed-theorem-axioms.txt")],
    "MonoQueens": [("Telescope", "checks/telescope.txt"), ("Weights", "checks/weights.txt"),
                   ("MonoQueens", "checks/monoqueens.txt"), ("Board", "checks/board.txt"),
                   ("Sharp", "checks/sharp.txt"), ("Witnesses", "checks/witnesses.txt")],
    "RowKings": [("RowKings", "audit.txt"), ("Support", "support-audit.txt"),
                 ("Examples", "examples.txt")],
    "Diagonal": [("Diagonals", "build.txt"), ("Swaps", "swaps-check.txt"),
                 ("SwapExamples", "swap-examples.txt"), ("Examples", "examples.txt")],
    "HexQueens": [("HexQueens", "build.txt"), ("HexSymmetry", "symmetry.txt"),
                  ("HexWitness", None), ("Placements", None),
                  ("Independent", "independent.txt"), ("Strips", None), ("NearFull", None)],
}
CHECKS = [
    ("lean/Tours", "check_counts.py", "count-values.txt"),
    ("lean/Border", "check_credits.py", None),
    ("Moves", "fixed_rooks.py", None),
    ("Moves", "count_rooks.py", "rook_counts.txt"),
    ("Moves", "check_rooks.py", "rooks.txt"),
    ("Moves", "check_chess.py", "checks.txt"),
    ("Moves", "gap.py", "gap.txt"),
    ("Diagonals", "check.py", "checks.txt"),
    ("HexQueens", "check_hex.py", "checks.txt"),
    ("HexQueens", "check_witnesses.py", None),
    ("HexQueens", "check_growth.py", None),
    ("lean/HexQueens", "check_strips.py", None),
    ("RowKings", "check_row_kings.py", "counts.txt", "--through", "11"),
    ("RowKings", "check_asymptotic.py", "asymptotic-checks.txt")
]


def run(folder, args, env, reference=None):
    print("+", folder.relative_to(ROOT), *args, flush=True)
    proc = subprocess.run(args, cwd=folder, env=env, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    out = proc.stdout
    if proc.returncode:
        print(out)
        proc.check_returncode()
    if reference and out.split() != (folder / reference).read_text().split():
        print(out)
        raise SystemExit(f"Output differs from {folder.name}/{reference}")
    return out


def prove(name, modules, env):
    folder = ROOT / "lean" / name
    with tempfile.TemporaryDirectory(prefix="chess-lean-") as tmp:
        for module, audit in modules:
            source = module + ".lean"
            code = (folder / source).read_text()
            if re.search(r"(?m)^\s*(?:axiom|sorry|admit)\b", code):
                raise SystemExit(f"Check {source} for assumptions")
            out = run(folder, [env["LEAN"], "-DwarningAsError=true",
                               "-o", str(Path(tmp)/(module + ".olean")), source],
                      dict(env, LEAN_PATH=tmp), audit)
            if module.endswith("Examples"):
                continue
            allowed = STANDARD | (COMPILER if name in {"Border", "Diagonal", "Tours"} else set())
            audits = re.findall(r"depends on axioms:\s*\[([^\]]*)\]", out)
            if not audits or "sorryAx" in out:
                raise SystemExit(f"Missing or invalid proof audit in {source}")
            for names in audits:
                extra = {ax.strip() for ax in names.split(",")} - allowed
                if extra:
                    raise SystemExit(f"Unexpected dependencies for {source}: {extra}")
            print(out, end="", flush=True)


def main():
    choices = [*PROOFS, "BalancedKings", "SemiBishops", "computations"]
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("parts", nargs="*", help="Default is all. Select from " + ", ".join(choices))
    parts = parser.parse_args().parts or choices
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        parser.error("Use Python without optimization")
    env = os.environ.copy()
    env.pop("LEAN_PATH", None)
    if set(parts) - {"computations"}:
        exe = shutil.which(env.get("LEAN", "lean"))
        if not exe:
            parser.error("Put Lean on PATH or set LEAN to the executable")
        env["LEAN"] = os.path.abspath(exe)
        env["PATH"] = os.path.dirname(env["LEAN"]) + os.pathsep + env["PATH"]
        if "version 4.24.0," not in run(ROOT, [env["LEAN"], "--version"], env):
            parser.error("Install Lean 4.24.0 with its bundled tools")
    for part in parts:
        if part in PROOFS:
            prove(part, PROOFS[part], env)
        elif part in ("BalancedKings", "SemiBishops"):
            folder = ROOT / part if part == "BalancedKings" else ROOT / "lean" / part
            print(run(folder, [sys.executable, "-B", "verify.py"], env), end="")
        elif part == "computations":
            for folder, script, reference, *args in CHECKS:
                run(ROOT / folder, [sys.executable, "-B", script, *args], env, reference)
        else:
            parser.error(f"Unknown selection {part}")
        print(f"Passed {part}", flush=True)


if __name__ == "__main__":
    main()
