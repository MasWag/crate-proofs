"""Use the original independent workspace runner with a separate annotation set."""
from pathlib import Path
import json
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROFILE = HERE.parent
sys.path.insert(0, str(PROFILE / 'scripts'))
import verify as runner


def main():
    # Keep the version's locked release and dependency cache in their normal
    # locations. The shared runner independently isolates Cargo in /private/tmp.
    files = [HERE / f for f in ('verify.py', 'annotate.py', 'model.rs', 'check_counts.rs',
                                 'specification.md', 'targets.json')]
    files += [PROFILE / 'scripts' / f for f in ('verify.py', 'annotate.py', 'blocks.rs')]
    if '--inventory' in sys.argv:
        files.remove(HERE / 'targets.json')

    def inputs():
        return {str(f.relative_to(PROFILE)): runner.digest(f) for f in files}

    before = inputs()
    with tempfile.TemporaryDirectory(dir=PROFILE.parent, prefix='.population-') as name:
        root = Path(name)
        (root / 'scripts').mkdir()
        (root / 'src').mkdir()
        runs = HERE / '.work' / root.name
        runs.mkdir(parents=True)
        (root / '.work').symlink_to(runs, target_is_directory=True)
        for f in ('Cargo.toml', 'Cargo.lock', 'why3find.json', 'toolchain.lock.json',
                  'AGENTS.md', 'README.md', 'api-inventory.md'):
            shutil.copy2(PROFILE / f, root / f)
        for f in ('specification.md', 'targets.json'):
            if f != 'targets.json' or '--inventory' not in sys.argv:
                shutil.copy2(HERE / f, root / f)
        for f in ('blocks.rs', 'verify.py'):
            shutil.copy2(PROFILE / 'scripts' / f, root / 'scripts' / f)
        shutil.copy2(PROFILE / 'scripts/annotate.py', root / 'scripts/base.py')
        for f in ('annotate.py', 'model.rs'):
            shutil.copy2(HERE / f, root / 'scripts' / f)
        shutil.copy2(__file__, root / 'scripts/driver.py')
        subprocess.run([sys.executable, '-B', root / 'scripts/annotate.py'], check=True)
        runner.ROOT = root
        status = runner.main()
        run, = (runs / 'runs').glob('run-*')
        print('Retained evidence', run)
        if status or '--inventory' in sys.argv:
            return status
        result = json.loads((run / 'result.json').read_text())
        if (result['prove_exit'] or result['open_unclaimed']
                or result['closed_root_count'] != result['root_count']):
            raise ValueError('Incomplete proof run')
        workspace = Path((run / 'workspace-path.txt').read_text().strip())
        lib = workspace / 'native-target/debug'
        channel = json.loads((root / 'toolchain.lock.json').read_text())['native_rust_toolchain']
        subprocess.run(['rustc', '+' + channel, '--edition=2021', HERE / 'check_counts.rs',
                        '--extern', f'bit_vec={lib}/libbit_vec.rlib', '-L', f'dependency={lib}/deps',
                        '-o', run / 'check_counts'], cwd=workspace, check=True)
        subprocess.run([run / 'check_counts'], cwd=workspace, check=True)
        if inputs() != before:
            raise ValueError('Population inputs changed')
        summary = dict(run=run.name, target=result['target'], claimed_modules=len(result['claimed']),
                       claimed_roots=sum(len(result['targets'][m]['roots']) for m in result['claimed']),
                       all_modules=len(result['targets']), closed_roots=result['closed_root_count'],
                       native_oracle='passed', inputs=before,
                       source_lock=runner.digest(PROFILE.parent / 'source.lock.json'),
                       result_sha256=runner.digest(run / 'result.json'))
        runner.write_json(run / 'summary.json', summary)
        print('Native count oracle passed')
        return 0


if __name__ == '__main__':
    sys.exit(main())
