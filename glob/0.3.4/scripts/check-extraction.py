#!/usr/bin/env python3
"""Regenerate one glob 0.3.4 profile model with the pinned Charon/Aeneas binaries.

Usage: check-extraction.py PROFILE [--output DIR] [--promote]

PROFILE is `default` (release bodies compiled from .work/source through the
outer Cargo manifest) or `adapted` (the derived tree .work/adapted, see
aeneas/profiles/adapted/scripts/prepare-source.py). The options are those of
aeneas/profiles/<PROFILE>/extraction.json. The script rejects partial models,
axioms, opaque/partial definitions and `sorry`, checks required definitions and,
unless --promote is given, compares the model byte for byte with the maintained
copy under proofs/Generated/aarch64-apple-darwin. --promote copies a freshly
generated, checked model to that location (used only when the Rust input or
tool pins change; never edit generated Lean by hand). Extraction proves nothing.
"""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

TARGET = 'aarch64-apple-darwin'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('profile', choices=['default', 'adapted'])
    parser.add_argument('--output', type=Path)
    parser.add_argument('--promote', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parent.parent
    profile = root / 'aeneas/profiles' / args.profile
    source = root if args.profile == 'default' else root / '.work/adapted'
    config = json.loads((profile / 'extraction.json').read_text())
    lock = json.loads((profile / 'toolchain.lock.json').read_text())
    if args.output is not None:
        output = args.output.resolve()
    elif 'AENEAS_RUN_DIR' in os.environ:
        output = Path(os.environ['AENEAS_RUN_DIR']) / ('generated-' + args.profile)
    else:
        raise SystemExit('Give --output or run under the managed verifier (AENEAS_RUN_DIR)')
    output.mkdir(parents=True)
    llbc = output / config['llbc']
    env = dict(os.environ, RUSTUP_TOOLCHAIN=lock['extraction_rust'])
    if 'CARGO_TARGET_DIR' not in env:
        env['CARGO_TARGET_DIR'] = str(root / '.work/build/extract' / args.profile)
    commands = [
        ('charon', [
            'charon', 'cargo', '--preset=aeneas', '--sysroot=default', '--mir=optimized',
            '--rustc-arg=-Zmir-strip-debuginfo=all-locals', '--opaque', 'crate',
            '--remove-unused-clauses',
            *[arg for entry in config['entries'] for arg in ('--start-from', entry)],
            *[arg for entry in config['entries'] + config['include'] for arg in ('--include', entry)],
            '--dest-file', str(llbc), '--', *config['cargo_args'],
        ]),
        ('aeneas', ['aeneas', '-backend', 'lean', '-dest', str(output), str(llbc)]),
    ]
    for name, command in commands:
        with (output / f'{name}.log').open('w') as log:
            print(command, file=log, flush=True)
            subprocess.run(command, cwd=source, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
    log = (output / 'aeneas.log').read_text(errors='replace')
    if 'Generated the partial file' in log or re.search(r'Error\b', log):
        raise ValueError('Aeneas reported errors or a partial model')
    actual = {path.relative_to(output).as_posix() for path in output.rglob('*.lean')}
    expected = set(config['models'])
    if actual != expected:
        raise ValueError(f'Generated files {actual} differ from maintained inventory {expected}')
    for name in sorted(actual):
        model = (output / name).read_bytes()
        text = model.decode('utf-8')
        if re.search(r'(?m)^\s*(?:axiom|opaque|partial\s+def)\b|\b(?:sorry|admit)\b', text):
            raise ValueError(f'Generated model contains an unchecked declaration: {name}')
        for definition in config['models'][name]:
            if not re.search(rf'(?m)^\s*def\s+{re.escape(definition)}(?=\s|\(|:|$)', text):
                raise ValueError(f'Generated model is missing {definition} in {name}')
        maintained = profile / 'proofs/Generated' / TARGET / name
        if args.promote:
            maintained.parent.mkdir(parents=True, exist_ok=True)
            maintained.write_bytes(model)
        elif model != maintained.read_bytes():
            raise ValueError(f'Generated model differs from maintained {name}')
    print(f'{args.profile}: regenerated {sorted(actual)}; '
          + ('promoted' if args.promote else 'identical to maintained copies'))


if __name__ == '__main__':
    main()
