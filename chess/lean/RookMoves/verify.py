"""Rebuild the rook proofs and compare the axiom reports. Python 3.9+."""
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

root = Path(__file__).resolve().parent
modules = [
    ("RooksComplete", "complete-check.txt", ["oeis_A278211", "exactly_4096"]),
    ("RookSmall", "small-axioms.txt", ["Small.all_orders"]),
    ("RookCounts", "counts-axioms.txt", ["arrangement_count"]),
    ("RookOrbits", "orbit-check.txt", ["Orbits.exactly_610", "Orbits.piece_counts"]),
]


def main():
    lean = shutil.which(os.environ.get("LEAN", "lean"))
    if not lean:
        raise SystemExit("Put Lean 4.24.0 on PATH or set LEAN to its executable")
    lean = os.path.abspath(lean)
    version = subprocess.check_output([lean, "--version"], cwd=root, text=True)
    if "version 4.24.0," not in version:
        raise SystemExit("Expected Lean 4.24.0")
    with TemporaryDirectory() as tmp:
        for name, report, targets in modules:
            print("Checking", name, flush=True)
            args = [lean, "-DwarningAsError=true", "-o", str(Path(tmp)/(name+".olean")),
                    name+".lean"]
            result = subprocess.run(args, cwd=root, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, env={**os.environ, "LEAN_PATH": tmp})
            print(result.stdout, end="", flush=True)
            result.check_returncode()
            if result.stdout.strip() != (root/report).read_text().strip():
                raise SystemExit("Axiom report differs from " + report)
            for target in targets:
                expected = ("'RookMoves." + target + "' depends on axioms: "
                            "[propext, Classical.choice, Quot.sound]")
                if expected not in result.stdout:
                    raise SystemExit("Unexpected axiom list for " + target)
    print("All rook proofs checked.")


if __name__ == "__main__":
    main()
