"""Native observations on the locked library without any extra Rust modules."""
import json
import os
from pathlib import Path
import subprocess

out = Path(os.environ['AENEAS_RUN_DIR']) / 'census'
out.mkdir()
ref = json.loads(Path('reference/xid-ranges.json').read_text())
flags = bytearray(0x110000)
for bit, prop in enumerate(('XID_Start', 'XID_Continue')):
    for low, high in ref[prop]:
        for n in range(low, high + 1):
            flags[n] |= 1 << bit
(out / 'flags.bin').write_bytes(flags)
for mode, args in [('debug', []), ('release', ['-O'])]:
    library = out / f'libunicode_xid_{mode}.rlib'
    binary = out / mode
    subprocess.run(['rustc', '--crate-name', 'unicode_xid', '--crate-type', 'rlib',
                    '--cfg', 'feature="default"', '.work/source/src/lib.rs', '-o', library,
                    *args], check=True)
    subprocess.run(['rustc', '--edition=2021', Path(__file__).with_suffix('.rs'),
                    '--extern', f'unicode_xid={library}', '-o', binary, *args], check=True)
    subprocess.run([binary, out / 'flags.bin'], check=True)

