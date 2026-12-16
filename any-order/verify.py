#!/usr/bin/env python3
"""Rerun the packaged checks. Only --lean requires another installation."""
import argparse
import ast
import os
from pathlib import Path
import shutil
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent


def run(*args, **kw):
    print("Running", Path(args[0]).name, Path(args[-1]).name, flush=True)
    return subprocess.check_output(args, cwd=ROOT, text=True, **kw)


def check_lean():
    path = shutil.which(os.environ.get("LEAN", "lean"))
    if path is None:
        raise SystemExit("Supply Lean 4.24.0 via PATH or LEAN.")
    lean = str(Path(path).absolute())
    assert "version 4.24.0," in run(lean, "--version")
    with TemporaryDirectory() as tmp:
        audit = run(lean, "-DwarningAsError=true", "-o",
                    str(Path(tmp)/"AnyOrder.olean"), "AnyOrder.lean")
        assert audit.strip() == (ROOT/"build.txt").read_text().strip()
        assert "sorryAx" not in audit and "trustCompiler" not in audit
        for t in ("solve_correct", "exists_first", "repeat_solution", "repeat_bin"):
            assert f"'RookRecurrence.{t}' depends on axioms: [propext, Classical.choice, Quot.sound]" in audit
        print(audit, end="")
        examples = run(lean, "-DwarningAsError=true", "Examples.lean",
                       env={**os.environ, "LEAN_PATH": tmp})
        assert examples.strip() == (ROOT/"examples-check.txt").read_text().strip()
        from coefficient import histogram
        from rook_all import solve
        values, tail, r4, r6 = map(ast.literal_eval, examples.splitlines())
        assert values == [(0, 1)] + [solve(n) for n in range(1, 9)]
        h = histogram(6)
        assert tail == [sum(h[t:]) for t in range(16)]
        assert r4 == [0, 0, 8, 12, 22, 24, 24]
        assert r6 == tail[::-1]
        assert [cur - prev for prev, cur in zip([0]+r4, r4)][::-1][:5] == histogram(4)
        print("Lean and Python agree on the examples, thresholds and repeat counts.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--long", action="store_true",
                   help="include order 7 for the coefficient and 13–14 for the solver")
    p.add_argument("--lean", action="store_true", help="check the proof and examples")
    p.add_argument("--notes", action="store_true", help="check supplementary arithmetic")
    a = p.parse_args()
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        raise SystemExit("Run without Python optimization.")
    for name, log in [("test_formula.py", "polynomial-test.txt"), ("check_all.py", "solver-test.txt")]:
        result = run(sys.executable, "-B", name, *(["--long"] if a.long else []))
        if a.long:
            assert result.strip() == (ROOT/log).read_text().strip()
        print(result, end="")
    if a.lean:
        check_lean()
    if a.notes:
        print(run(sys.executable, "-B", str(ROOT.parent/"research"/"check.py")), end="")
    print("All requested checks passed. See README.md for their scope.")


if __name__ == "__main__":
    main()
