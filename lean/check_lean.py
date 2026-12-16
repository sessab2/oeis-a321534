#!/usr/bin/env python3
"""Compile all Rook*.lean modules from source with a fresh output directory.

Usage
  python3 check_lean.py
  python3 check_lean.py --lean /path/to/lean
  python3 check_lean.py --plan
  python3 check_lean.py --merge > proof.lean
The plan only reads imports. It is not proof verification.
"""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent

def module_order():
    modules = {src.stem: src for src in sorted(ROOT.glob('Rook*.lean'))}
    if not modules:
        sys.exit('No Rook*.lean sources found.')
    done, active, deps = [], set(), {}
    def include(name):
        if name in done:
            return
        if name in active:
            sys.exit(f'Cyclic import near {name}.')
        if name not in modules:
            sys.exit(f'Missing {name}.lean.')
        active.add(name)
        src = modules[name].read_text(encoding='utf-8')
        deps[name] = re.findall(r'^import\s+(Rook\w+)\s*$', src, flags=re.M)
        for dep in deps[name]:
            include(dep)
        active.remove(name)
        done.append(name)
    for name in modules:
        include(name)
    return done, deps

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean', default=os.environ.get('LEAN', 'lean'))
    parser.add_argument('--plan', action='store_true')
    parser.add_argument('--merge', action='store_true', help='Print standalone Lean source without checking it.')
    args = parser.parse_args()
    order, deps = module_order()
    if args.plan:
        print('Planned order only. No Lean code executed.')
        print(*order, sep='\n')
        return
    if args.merge:
        print('import Std')
        print("""
/-!
# Eight images of optimal rook placements

Formalization of Peter Kagey's conjecture on OEIS A321534.
Lean 4.24.0 with Std. Run `lean A321534.lean` to check the proof.

See the RookSmall section for the board, score, eight symmetries and counts.
See the RookTheorem section at the end for the unconditional results
at each natural number n ≥ 4, including all ties for the optimum.

The counts are defined independently. The orbit count is obtained by
selecting the lexicographically least member, without dividing by eight.
Finite certificates use native_decide, which trusts the Lean compiler.
The final commands print the statements and audit their axiom dependencies.
-/""")
        for name in order:
            text = (ROOT / (name+'.lean')).read_text(encoding='utf-8')
            print(f'\n/- {name}.lean -/')
            print(re.sub(r'^import\s+(?:Rook\w+|Std)\s*$', '', text, flags=re.M).strip())
        return
    compiler = shutil.which(args.lean)
    if compiler is None:
        sys.exit('Lean executable unavailable. Use --lean to specify the Lean 4 binary.')
    compiler = os.path.abspath(compiler)
    subprocess.run([compiler, '--version'], cwd=ROOT, check=True)
    failed, skipped = set(), set()
    with tempfile.TemporaryDirectory(prefix='rook-proof-') as out:
        env = dict(os.environ, LEAN_PATH=out)
        for index, name in enumerate(order, start=1):
            print(f'[{index}/{len(order)}] {name}.lean', flush=True)
            missing = sorted(set(deps[name]) & (failed | skipped))
            if missing:
                skipped.add(name)
                print('  Skipped due to missing dependencies:', ', '.join(missing), flush=True)
                continue
            result = subprocess.run(
                [compiler, '-o', str(Path(out) / (name+'.olean')), name+'.lean'],
                cwd=ROOT, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
            print(result.stdout, end='', flush=True)
            if result.returncode or 'sorryAx' in result.stdout or "uses 'sorry'" in result.stdout:
                failed.add(name)
    if failed or skipped:
        print('Failed:', ', '.join(sorted(failed)))
        print('Skipped:', ', '.join(sorted(skipped)) or 'none')
        sys.exit(1)
    print(f'Lean accepted all {len(order)} modules. The native_decide checks trust the compiler.')

if __name__ == '__main__':
    main()
