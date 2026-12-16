"""Reproduce the finite calculations in the research notes."""
import argparse
from fractions import Fraction
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def run(name, *args):
    print(f"\nChecking {name}", flush=True)
    subprocess.run([sys.executable, "-B", name, *args], cwd=HERE, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--large", action="store_true",
                        help="score the larger constructed boards through order 4000")
    args = parser.parse_args()
    if not __debug__ or os.environ.get("PYTHONOPTIMIZE"):
        parser.error("Run with Python assertions enabled.")
    for script in ("finite_bounds", "check_upper", "check_parity_stronger",
                   "golomb_constant", "uniform_check", "projected_counts",
                   "welch_check", "welch_constant", "check_cyclic", "check_extensions",
                   "check_translations", "check_strip"):
        run(script + ".py")
    run("examples.py", *(["--large"] if args.large else []))
    # Concentration exponent, parity saving and the order-19 residue construction.
    assert (Fraction("0.1811") - Fraction("0.158")) ** 2 / 2 > Fraction(1, 3800)
    upper = Fraction("0.22361540095904")
    assert upper - Fraction(1, 10**10) == Fraction("0.22361540085904")
    loss = Fraction(3, 20) * (Fraction(1, 2) - Fraction(1, 19)) / Fraction(22, 7)**2
    assert upper - loss < Fraction(".21683") < Fraction(80, 361)
    print("Finite checks passed. The limiting arguments require separate review.")


if __name__ == "__main__":
    main()
