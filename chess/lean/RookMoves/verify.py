"""Check every rook proof against the shared module list and axiom reports."""
from pathlib import Path
import subprocess
import sys

if __name__ == "__main__":
    verifier = Path(__file__).resolve().parents[2] / "verify.py"
    subprocess.run([sys.executable, "-B", str(verifier), "RookMoves"], check=True)
