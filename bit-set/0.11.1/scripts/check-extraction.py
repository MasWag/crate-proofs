#!/usr/bin/env python3
"""Regenerate a bit-set Aeneas model with the pinned tool binaries.

Usage: check-extraction.py <profile-name> [--output DIR] [--no-compare]

The profile's extraction.json selects the Cargo source tree (`source`, relative
to the version root: `.work/source` for unchanged release bodies, `.work/adapted`
for the disclosed adapted copy), Charon start/include selectors (crate-local and
bit-vec dependency bodies) and the exact inventory of generated Lean files and
required definitions. The model is rejected if Aeneas reports an error or a
partial file, if any generated file contains axiom/opaque/partial def/sorry/admit,
or (unless --no-compare is given for exploration) if it differs byte for byte
from the maintained copy under proofs/Generated/<target>/. Extraction alone
proves nothing.
"""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess

TARGET = 'aarch64-apple-darwin'


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('profile')
    parser.add_argument('--output', type=Path)
    parser.add_argument('--no-compare', action='store_true')
    args = parser.parse_args()
    root = Path(__file__).resolve().parent.parent
    profile = root / 'aeneas/profiles' / args.profile
    config = json.loads((profile / 'extraction.json').read_text())
    lock = json.loads((profile / 'toolchain.lock.json').read_text())
    output = args.output or Path(os.environ['AENEAS_RUN_DIR']) / f'generated-{args.profile}'
    output = output.resolve()
    output.mkdir(parents=True)
    source = (root / config['source']).resolve()
    if source != root and not source.is_relative_to(root / '.work'):
        raise ValueError('Extraction source must be the version root or a restored tree under .work')
    llbc = output / config['llbc']
    env = dict(os.environ, RUSTUP_TOOLCHAIN=lock['extraction_rust'])
    env['CARGO_TARGET_DIR'] = str(root / '.work/build/extraction' / args.profile)
    commands = [
        ('charon', [
            'charon', 'cargo', '--preset=aeneas', '--sysroot=default', '--mir=optimized',
            '--rustc-arg=-Zmir-strip-debuginfo=all-locals', '--opaque', 'crate',
            '--remove-unused-clauses',
            *[arg for entry in config['entries'] for arg in ('--start-from', entry)],
            *[arg for entry in config['include'] for arg in ('--include', entry)],
            *[arg for entry in config.get('opaque', []) for arg in ('--opaque', entry)],
            *[arg for entry in config.get('exclude', []) for arg in ('--exclude', entry)],
            '--dest-file', str(llbc), '--', *config['cargo_args'],
        ]),
        ('aeneas', ['aeneas', '-backend', 'lean', *config.get('aeneas_args', []),
                    '-dest', str(output), str(llbc)]),
    ]
    for name, command in commands:
        with (output / f'{name}.log').open('w') as log:
            print(command, file=log, flush=True)
            subprocess.run(command, cwd=source, env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
    log = (output / 'aeneas.log').read_text(errors='replace')
    if 'Generated the partial file' in log or re.search(r'\[\S*Error', log):
        raise ValueError('Aeneas reported errors or a partial model')
    actual = {path.relative_to(output).as_posix() for path in output.rglob('*.lean')}
    expected = set(config['models'])
    if actual != expected:
        raise ValueError(f'Generated files {sorted(actual)} differ from maintained inventory {sorted(expected)}')
    for name in sorted(actual):
        model = (output / name).read_bytes()
        text = model.decode('utf-8')
        if re.search(r'(?m)^\s*(?:axiom|opaque|partial\s+def)\b|\b(?:sorry|admit)\b', text):
            raise ValueError(f'Generated model contains an unchecked declaration: {name}')
        for definition in config['models'][name]:
            if not re.search(rf'(?m)^\s*(?:noncomputable\s+)?def\s+{re.escape(definition)}(?=\s|\(|:)', text):
                raise ValueError(f'Generated model is missing {definition} in {name}')
        if args.no_compare:
            continue
        maintained = profile / 'proofs/Generated' / TARGET / name
        if model != maintained.read_bytes():
            raise ValueError(f'Generated model differs from maintained {name}')
    print(f'Extraction of profile {args.profile} matches its maintained inventory (not a proof).')


if __name__ == '__main__':
    main()
