"""Replay the separate, static-reference Clone specialization experiment."""
from pathlib import Path
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

from extract import ROOT, PROFILE, extract

HERE = Path(__file__).parent.resolve()
TOOLS = ROOT / '.work/selected-tools'
BASE = ROOT / '.work/build/stage2/aarch64-apple-darwin/proofs'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def dump(path, data):
    path.write_text(json.dumps(data, sort_keys=True, indent=2) + '\n')


def snapshot():
    src = json.loads((ROOT / 'source.lock.json').read_text())['files']
    for name, spec in src.items():
        assert sha(ROOT / 'upstream' / name) == spec['sha256'], name
    receipt = json.loads((TOOLS / 'receipt.json').read_text())
    lock = json.loads((PROFILE.parent / 'stage2/toolchain.lock.json').read_text())
    assert receipt['inputs'] == lock and receipt['identity'] == TOOLS.resolve().name
    assert os.environ['RUSTUP_TOOLCHAIN'] == lock['native_rust']
    assert os.environ['ELAN_TOOLCHAIN'] == lock['lean']
    for name in ('charon', 'charon-driver', 'aeneas'):
        assert sha(Path(shutil.which(name))) == receipt['binaries'][name]
    paths = [ROOT / name for name in ('source.lock.json', 'Cargo.toml', 'Cargo.lock',
                                      'tests/crc.rs', 'scripts/env.sh')]
    paths += [PROFILE / 'capture/mono-harness/Cargo.lock', PROFILE / 'adapter/source_coordinates.py',
              PROFILE.parent / 'stage2/toolchain.lock.json']
    paths += [HERE / name for name in ('extract.py', 'generate.py', 'replay.py', 'verify.sh', 'specification.md')]
    return {'inputs': {str(p.relative_to(ROOT)): sha(p) for p in paths},
            'tools': receipt['binaries'], 'tool_cache': TOOLS.resolve().name}


def project(dst):
    # Reuse dependencies only. Every model and theorem is built in a fresh package.
    (dst / '.lake').mkdir()
    (dst / '.lake/packages').symlink_to((BASE / '.lake/packages').resolve())
    manifest = json.loads((BASE / 'lake-manifest.json').read_text())
    manifest['packages'] = [p for p in manifest['packages'] if p['name'] != '«crc-proofs»']
    manifest['name'] = 'CloneChecks'
    path = (TOOLS / 'aeneas/backends/lean').resolve()
    assert [p['dir'] for p in manifest['packages'] if p['name'] == 'aeneas'] == [str(path)]
    dump(dst / 'lake-manifest.json', manifest)
    shutil.copyfile(BASE / 'lean-toolchain', dst / 'lean-toolchain')
    (dst / 'lakefile.toml').write_text(f"""name = "CloneChecks"
defaultTargets = ["CloneProofs"]
[[lean_lib]]
name = "CloneProofs"
[[require]]
name = "aeneas"
path = "{path}"
""")


def checked(cmd, cwd, log):
    print(log.name, flush=True)
    with log.open('w') as stream:
        subprocess.run(cmd, cwd=cwd, stdout=stream, stderr=subprocess.STDOUT, check=True)


def audit(dst, run):
    rows = json.loads((dst / 'mappings.json').read_text())
    expected = {(kind, w, lane, method) for kind in ('Crc', 'Digest')
                for w in (8, 16, 32, 64, 128) for lane in (0, 1, 16)
                for method in ('clone', 'clone_from')}
    assert {(r['type'], r['width'], r['lanes'], r['method']) for r in rows} == expected
    names = [r['theorem'] for r in rows]
    assert len(set(names)) == len(names) == 60
    assert all(re.fullmatch(r'[a-zA-Z0-9_.]+', n) for n in names)
    (dst / 'Audit.lean').write_text('import CloneProofs\n' + ''.join(
        f'#print axioms {name}\n' for name in names))
    log = run / 'audit.log'
    checked(['lake', 'env', 'lean', 'Audit.lean'], dst, log)
    text = log.read_text()
    for name in names:
        matches = re.findall(r"'" + re.escape(name) + r"' (does not depend on any axioms|depends on axioms: \[[^\]]*\])", text)
        assert len(matches) == 1, name
        if '[' in matches[0]:
            deps = set(re.split(r',\s*', matches[0].split('[')[1][:-1]))
            assert deps <= {'propext', 'Classical.choice', 'Quot.sound'}, deps
    return rows


def main():
    if not __debug__:
        raise RuntimeError('Python assertions required')
    run = Path(tempfile.mkdtemp(prefix='cloning-', dir=ROOT / '.work/runs'))
    print(run, flush=True)
    os.environ['CARGO_TARGET_DIR'] = str(run / 'target')
    before = snapshot()
    dump(run / 'inputs-before.json', before)
    extract(run)
    dst = run / 'proofs'
    checked([sys.executable, '-B', HERE / 'generate.py', '--input', run / 'raw', '--output', dst],
            ROOT, run / 'generate.log')
    project(dst)
    checked(['lake', 'build', 'CloneProofs'], dst, run / 'build.log')
    rows = audit(dst, run)
    checked(['cargo', 'test', '--test', 'crc', '--locked', '--offline'], ROOT, run / 'native.log')
    after = snapshot()
    dump(run / 'inputs-after.json', after)
    assert before == after
    generated = {str(p.relative_to(dst)): sha(p) for p in dst.rglob('*.lean')
                 if '.lake' not in p.parts}
    dump(run / 'generated.json', generated)
    dump(run / 'summary.json', dict(before, run=run.name, theorem_count=len(rows),
         native='passed', mappings=sha(dst / 'mappings.json'), generated=sha(run / 'generated.json'),
         audit=sha(run / 'audit.log')))
    print('Checked', len(rows), 'roots and native regression suite')


if __name__ == '__main__':
    main()
