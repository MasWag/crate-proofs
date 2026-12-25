"""Select concrete calls to derived Clone and the default Clone::clone_from."""
from pathlib import Path
import os
import shutil
import subprocess
import sys

ROOT = Path(os.environ['CRC_ROOT']).resolve()
PROFILE = ROOT / 'aeneas/profiles/default'
sys.path.insert(0, str(PROFILE / 'adapter'))
from source_coordinates import canonicalize

def cases():
    for width in (8, 16, 32, 64, 128):
        for lane in (0, 1, 16):
            for tag, prefix in [('C', 'Crc<'), ('D', "Digest<'static, ")]:
                yield f'{tag}{width}L{lane}', f'{prefix}u{width}, Table<{lane}>>'


def extract(run):
    harness = run / 'harness'
    raw = run / 'raw'
    raw.mkdir()
    (harness / 'src').mkdir(parents=True)
    shutil.copyfile(PROFILE / 'capture/mono-harness/Cargo.lock', harness / 'Cargo.lock')
    (harness / 'Cargo.toml').write_text("""[package]
name="crc-mono-anchors"
version="0.0.0"
edition="2021"
publish=false
[dependencies]
crc={path="../../../../"}
[workspace]
""")
    assert (harness / '../../../..').resolve() == ROOT
    anchors = 'use crc::{Crc, Digest, Table};\n'
    for key, ty in cases():
        anchors += f'pub fn {key.lower()}(dst: &mut {ty}, src: &{ty}) {{ dst.clone_from(src) }}\n'
    (harness / 'src/lib.rs').write_text(anchors)
    for key, _ in cases():
        path = raw / (key + '.llbc')
        with (run / (key + '.log')).open('w') as log:
            subprocess.run(['charon', 'cargo', '--preset=aeneas', '--monomorphize',
                            '--start-from', 'crate::' + key.lower(), '--include', 'crc',
                            '--include', 'core::clone::Clone::clone_from',
                            '--include', 'core::clone::impls', '--dest-file', str(path),
                            '--', '--lib', '--locked', '--offline'],
                           cwd=harness, check=True, stdout=log, stderr=subprocess.STDOUT)
        canonicalize(path, ROOT, harness)
        path.with_suffix('.raw.llbc').rename(run / (key + '.raw.llbc'))
        path.with_suffix('.source-coordinates.json').rename(run / (key + '.coordinates.json'))
