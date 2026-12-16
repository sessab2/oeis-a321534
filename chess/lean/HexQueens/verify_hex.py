"""Check both Lean modules in a clean temporary directory (Python 3.9+)."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent


def main():
    lean = shutil.which(os.environ.get("LEAN", "lean"))
    if lean is None:
        raise SystemExit("Put Lean 4.24.0 on PATH or set LEAN to its executable.")
    lean = os.path.abspath(lean)
    version = subprocess.check_output([lean, "--version"], text=True, cwd=ROOT)
    if "version 4.24.0," not in version:
        raise SystemExit("Expected Lean 4.24.0")
    with tempfile.TemporaryDirectory() as tmp:
        env = {**os.environ, "LEAN_PATH": tmp}
        for name, log in [("HexQueens", "build.txt"), ("HexSymmetry", "symmetry.txt")]:
            run = subprocess.run([lean, "-DwarningAsError=true", "-o",
                                  str(Path(tmp)/(name + ".olean")), name + ".lean"],
                                 cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE,
                                 stderr=subprocess.STDOUT)
            print(run.stdout, end="", flush=True)
            run.check_returncode()
            if run.stdout.strip() != (ROOT/log).read_text().strip():
                raise SystemExit(f"Unexpected audit output from {name}.lean")
            if "sorryAx" in run.stdout or "trustCompiler" in run.stdout:
                raise SystemExit(f"Unexpected axiom in {name}.lean")
    print("Both hexagonal queen proofs passed.")


if __name__ == "__main__":
    main()
