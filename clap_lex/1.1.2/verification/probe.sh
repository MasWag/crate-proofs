#!/bin/bash
# Probe omitted release methods individually. No generated file here enters a proof.
set -euo pipefail
cd "$(dirname "$0")/.."
source scripts/environment.sh
export PATH="$PWD/.work/selected-tools/aeneas/bin:$PWD/.work/selected-tools/aeneas/charon/bin:$PATH"
export CARGO_HOME="$PWD/.work/cargo-home" CARGO_NET_OFFLINE=true CARGO_TARGET_DIR="$PWD/.work/probe-target"
python3.11 ../../scripts/aeneas-manage.py check-source .
python3.11 -u - <<'PY'
from pathlib import Path
import json, subprocess, tempfile, re
out = Path(tempfile.mkdtemp(dir='.work', prefix='boundaries-'))
print(out)
base = json.loads(Path('aeneas/profiles/default/extraction.json').read_text())
base['dependency_include'] = ['std::ffi::os_str::OsString', 'std::ffi::os_str::OsStr',
                              'std::sys::os_str::bytes::Buf', 'std::sys::os_str::bytes::Slice']
methods = {
    'RawArgs': 'from_args new next next_os peek peek_os remaining insert is_end',
    'ParsedArg': 'is_empty is_stdio is_escape is_negative_number to_long is_long to_short is_short to_value display',
    'ShortFlags': 'advance_by is_empty is_negative_number next_flag next_value_os',
    'OsStrExt': 'try_str contains find strip_prefix starts_with split split_once',
    'Split': 'next', 'ShortIterator': 'next', 'From': 'from',
}
for owner,names in methods.items():
    for name in names.split():
        entry = owner + '.' + name
        cfg = {k:base[k] for k in ('dependency_include','remove_unused_clauses','llbc','cargo_args')}
        cfg.update(entries=[],models={'ClapLex.lean':[entry]})
        if owner=='OsStrExt':
            cfg['impl_entries']=['{impl crate::ext::OsStrExt for std::ffi::os_str::OsStr}::'+name]
        elif owner in ('Split','ShortIterator','From'):
            ty = {'Split':'ext::Split','ShortIterator':'ShortFlags','From':'RawArgs'}[owner]
            trait = 'core::convert::From' if owner=='From' else 'core::iter::traits::iterator::Iterator'
            cfg['foreign_impl_entries']=['{impl '+trait+' for crate::'+ty+'}::'+name]
        else:
            cfg['entries']=['crate::'+owner+'::'+name]
        config=out/(entry+'.json')
        config.write_text(json.dumps(cfg,indent=2))
        dst=out/entry
        with (out/(entry+'.log')).open('w') as log:
            rc=subprocess.call(['python3.11','../../scripts/aeneas-extract.py','.', '--config',str(config),'--output',str(dst)],stdout=log,stderr=subprocess.STDOUT)
        lean=dst/'ClapLex.lean'
        if not (dst/'ClapLex.llbc').exists():
            print(entry,'inspect Charon/config')
        elif not lean.exists() or 'CalledProcessError' in (out/(entry+'.log')).read_text():
            print(entry,'inspect translation')
        else:
            axioms=re.findall(r'^axiom\s+(\S+)',lean.read_text(),re.M)
            print(entry,', '.join(axioms[:3]) or ('inspect names' if rc else 'extracted only'))
PY
