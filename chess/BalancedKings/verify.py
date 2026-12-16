"""Recheck the balanced-kings proofs, constructions and examples. Python 3.9+."""
import ast
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

from check_constructions import witness, check

root = Path(__file__).resolve().parent


def checked(output_file, *args, **kwargs):
    raw = subprocess.check_output(args, cwd=root, text=True, **kwargs)
    if raw.strip() != (root / output_file).read_text().strip():
        raise RuntimeError("Output mismatch for " + output_file + "\n" + raw)
    print(raw, end="", flush=True)
    return raw


def main():
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise SystemExit("Enable Python assertions.")
    lean = shutil.which(os.environ.get("LEAN", "lean"))
    if not lean:
        raise SystemExit("Put Lean 4.24.0 on PATH or set LEAN to its executable.")
    lean = os.path.abspath(lean)
    assert "version 4.24.0," in subprocess.check_output(
        [lean, "--version"], cwd=root, text=True)
    with TemporaryDirectory() as tmp:
        audit = checked("complete-check.txt", lean, "-DwarningAsError=true",
                        "-o", str(Path(tmp)/"KingsComplete.olean"), "KingsComplete.lean")
        for key in ["existence_iff", "exactly_two"]:
            assert ("'Kings." + key + "' depends on axioms: "
                    "[propext, Classical.choice, Quot.sound]") in audit
        assert not any(s in audit for s in ["sorryAx", "trustCompiler"])
        text = checked("examples.txt", lean, "-DwarningAsError=true", "Examples.lean",
                       env={**os.environ, "LEAN_PATH": tmp})
    rows = [ast.literal_eval(s) for s in text.splitlines()]
    assert len(rows) == 3
    for n, layout in enumerate(rows, start=8):
        board = {(i, j) for i, columns in enumerate(layout) for j in columns}
        check(n, 2, board)
        expected = witness(n, 2)
        # Odd boards in the checker start at offset zero instead of offset one.
        if n % 2:
            expected = {(i, (j+1) % n) for i, j in expected}
        assert board == expected
    print("Python and Lean constructions agree at n=8,9,10 after the stated cyclic shift.")
    checked("checks.txt", sys.executable, "-B", "check_constructions.py")
    checked("growth.txt", sys.executable, "-B", "check_growth.py")
    print("All checks passed.")


if __name__ == "__main__":
    main()
