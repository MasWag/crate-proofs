#!/usr/bin/env python3
"""Regenerate one profile's Lean model with the pinned Charon/Aeneas and compare it.

Usage: check-extraction.py <profile> [--output DIR]

Reads aeneas/profiles/<profile>/extraction.json. Runs Charon in the configured
source directory (the version root for `default`, the derived `.work/adapted`
tree for `adapted`) with the aeneas preset, the default sysroot, optimized MIR
and stripped local debug names, then Aeneas with the configured recursion
limit. Rejects partial output, `sorry`/`admit`, and `axiom`/`opaque`
declarations other than the configured standard-library axioms (none are
configured), checks required definitions, and compares every generated file
byte for byte with the maintained copy under
proofs/Generated/aarch64-apple-darwin/. Without AENEAS_RUN_DIR and --output it
only prints the comparison. Extraction does not prove anything.
"""
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
TARGET = 'aarch64-apple-darwin'


def main():
    profile_name = sys.argv[1]
    profile = ROOT / 'aeneas/profiles' / profile_name
    config = json.loads((profile / 'extraction.json').read_text())
    lock = json.loads((profile / 'toolchain.lock.json').read_text())
    if '--output' in sys.argv:
        output = Path(sys.argv[sys.argv.index('--output') + 1]).resolve()
    else:
        output = Path(os.environ['AENEAS_RUN_DIR']) / f'generated-{profile_name}'
    output.mkdir(parents=True, exist_ok=False)
    source = ROOT / config['cwd']
    llbc = output / config['llbc']
    env = dict(os.environ, RUSTUP_TOOLCHAIN=lock['extraction_rust'],
               CARGO_TARGET_DIR=str(ROOT / '.work/build' / f'charon-{profile_name}'))
    commands = [
        ('charon', [
            'charon', 'cargo', '--preset=aeneas', '--sysroot=default', '--mir=optimized',
            '--rustc-arg=-Zmir-strip-debuginfo=all-locals', '--remove-unused-clauses',
            *[arg for entry in config['entries'] for arg in ('--start-from', entry)],
            '--dest-file', str(llbc), '--', *config['cargo_args'],
        ]),
        ('aeneas', ['aeneas', '-backend', 'lean', '-max-recdepth', str(config['max_recdepth']),
                    '-dest', str(output), str(llbc)]),
    ]
    for name, command in commands:
        with (output / f'{name}.log').open('w') as log:
            print(command, file=log, flush=True)
            subprocess.run(command, cwd=source, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
    actual = {path.relative_to(output).as_posix() for path in output.rglob('*.lean')}
    expected = set(config['models'])
    if actual != expected:
        raise ValueError(f'Generated files {actual} differ from maintained inventory {expected}')
    log = (output / 'aeneas.log').read_text(errors='replace')
    if 'Generated the partial file' in log or re.search(r'\[\S*Error', log):
        raise ValueError('Aeneas reported errors or a partial model')
    for name in sorted(actual):
        model = (output / name).read_bytes()
        text = model.decode('utf-8')
        if re.search(r'(?m)^\s*(?:axiom|opaque|partial\s+def)\b|\b(?:sorry|admit)\b', text):
            raise ValueError(f'Generated model contains an unchecked declaration: {name}')
        for definition in config['models'][name]:
            if not re.search(rf'(?m)^\s*def\s+{re.escape(definition)}(?=\s|\(|:)', text):
                raise ValueError(f'Generated model is missing {definition} in {name}')
        maintained = profile / 'proofs/Generated' / TARGET / name
        if not maintained.exists() or model != maintained.read_bytes():
            raise ValueError(f'Generated model differs from maintained {maintained.relative_to(ROOT)}')
    print(f'{profile_name}: regenerated model equals the maintained copy (extraction only, not proof)')


if __name__ == '__main__':
    main()
