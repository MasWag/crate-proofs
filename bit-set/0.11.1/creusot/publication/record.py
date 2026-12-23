#!/usr/bin/env python3.11
"""Record an explicit subset, excluding open refinements and conditional bodies."""
import json
import os
from pathlib import Path
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def selection():
    targets = json.loads((HERE.parent / 'evidence/run-hpay5hhp/targets.json').read_text())
    # Leave both clone_from bodies out because their trait refinements are open.
    # The report predates the C4 proof. Reproduce its original selection.
    excluded = {'clone_from', 'from_bytes', 'from_bytes_general'}
    return {k: roots for k, roots in targets['closed'].items()
            if k.rsplit('/', 1)[-1] not in excluded}


def command():
    return ['cargo', 'creusot', '--no-cache', '--why3session', '-j', '4',
            *(f'verif/bit_set_rlib/{k}.coma' for k in selection())]


if __name__ == '__main__':
    subprocess.run([sys.executable, HERE / 'check.py'], check=True)
    os.chdir(HERE / 'crate')
    os.execvp('cargo', ['cargo', 'proofs', 'run', '--', *command()])
