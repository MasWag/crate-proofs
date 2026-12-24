"""Replay Charon on untouched Rust, lower only char values/types, then run Aeneas."""
from collections import Counter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess

HERE = Path(__file__).resolve().parent
TARGET = 'aarch64-apple-darwin'
DECLS = ('type_decls', 'fun_decls', 'global_decls', 'trait_impls')
CHAR = {'Scalar': 'Char'}
WORD = {'Scalar': {'Integer': {'Unsigned': 'U32'}}}
EXTERNAL = 'eab36a5cbdd51bc73c1f3dc24ee5278e3fa7ba81ea44d896a89875b9f4432971'


def require(test, reason):
    if not test:
        raise ValueError(reason)


def scalarize(x):
    if isinstance(x, list):
        return [scalarize(i) for i in x]
    if not isinstance(x, dict):
        return x
    if x == CHAR:
        return WORD
    if set(x) == {'Char'}:
        return {'Integer': {'Unsigned': ['U32', str(ord(x['Char']))]}}
    return {key: scalarize(value) for key, value in x.items()}


def compare(before, after, stats):
    """Independent structural comparison of the original and serialized output."""
    if before == CHAR:
        require(after == WORD, 'wrong scalar type')
        stats['types'] += 1
    elif isinstance(before, dict) and set(before) == {'Char'}:
        kind, value = after['Integer']['Unsigned']
        require(kind == 'U32' and chr(int(value)) == before['Char'], 'changed char')
        require(after == {'Integer': {'Unsigned': [kind, value]}}, 'extra literal data')
        stats['literals'] += 1
    elif isinstance(before, list):
        require(isinstance(after, list) and len(before) == len(after), 'changed list')
        for a, b in zip(before, after):
            compare(a, b, stats)
    elif isinstance(before, dict):
        require(isinstance(after, dict) and before.keys() == after.keys(), 'changed fields')
        if 'BinaryOp' in before:
            stats[before['BinaryOp'][0]] += 1
        for key in before:
            compare(before[key], after[key], stats)
    else:
        require(type(before) is type(after) and before == after, 'unexpected leaf change')


def check_input(t):
    require(t['crate_name'] == 'unicode_xid' and
            [a['key'] for a in t['target_information']] == [TARGET], 'wrong crate/host')
    for kind in DECLS:
        require('"U32"' not in json.dumps(t[kind]), 'unexpected preexisting u32')
    statics = [g for g in t['global_decls'] if g and g['item_meta']['is_local']
               and isinstance(g['global_kind'], dict)]
    require(sorted(g['item_meta']['name'][-1]['Ident'][0] for g in statics) ==
            ['XID_Continue_table', 'XID_Start_table'], 'changed tables')
    for g in statics:
        require(g['global_kind'] == {'Static': {'is_mut': False, 'is_safe': True,
                                                'is_thread_local': False}}, 'changed storage')
    local = [f for f in t['fun_decls'] if f and f['item_meta']['is_local']]
    require(len(local) == 11 and all('Structured' in f['body'] for f in local),
            'missing classifier, helper, closure or initializer')
    for f in local:
        meta = f['item_meta']
        file_id = meta['span']['Untagged']['data']['file_id']
        require(t['files'][file_id]['name']['Local'] in
                ['.work/source/src/lib.rs', '.work/source/src/tables.rs'], 'unexpected source')
        if meta['name'][-1].get('Ident', [''])[0] in ('is_xid_start', 'is_xid_continue'):
            require(f['signature']['inputs'] == [{'Untagged': CHAR}], 'expected char method')


def run():
    directory = Path(os.environ['AENEAS_RUN_DIR']) / 'scalar'
    directory.mkdir()
    env = dict(os.environ, RUSTUP_TOOLCHAIN=os.environ['AENEAS_EXTRACT_RUST'])
    raw = directory / 'Release.llbc'
    lowered = directory / 'Scalar.llbc'
    commands = [
        ['charon', 'cargo', '--preset=aeneas', '--no-dedup-serialized-ast',
         '--start-from', '{impl crate::UnicodeXID for _}::is_xid_start',
         '--start-from', '{impl crate::UnicodeXID for _}::is_xid_continue',
         '--dest-file', str(raw), '--', '--lib', '--locked', '--offline'],
        ['aeneas', '-backend', 'lean', '-namespace', 'Release', '-split-files',
         '-max-recdepth', '20000', '-dest', str(directory), str(lowered)]
    ]
    with (directory / 'charon.log').open('w') as log:
        subprocess.run(commands[0], env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
    tree = json.loads(raw.read_text())
    check_input(tree['translated'])
    for key in DECLS:
        tree['translated'][key] = scalarize(tree['translated'][key])
    lowered.write_text(json.dumps(tree, ensure_ascii=False))
    stats = Counter()
    compare(json.loads(raw.read_text()), json.loads(lowered.read_text()), stats)
    require(stats == dict(types=15282, literals=3003, Le=18, Gt=10, Eq=8, Lt=1),
            f'unexpected scalar operations {stats}')
    with (directory / 'aeneas.log').open('w') as log:
        subprocess.run(commands[1], env=env, stdout=log, stderr=subprocess.STDOUT, check=True)
    require({p.name for p in directory.glob('*.lean')} ==
            {'Types.lean', 'Funs.lean', 'FunsExternal_Template.lean'}, 'changed extraction scope')
    require(sha256((directory / 'FunsExternal_Template.lean').read_bytes()).hexdigest()
            == EXTERNAL, 'only the reviewed binary_search_by template is allowed')
    for name in ('Types.lean', 'Funs.lean'):
        p = directory / name
        require(not re.search(r'\b(sorry|admit|axiom|opaque)\b', p.read_text()), 'partial model')
        for proofs in (HERE / 'proofs', Path(os.environ['AENEAS_PROOF_DIR'])):
            require((proofs / 'Generated' / TARGET / 'Scalar' / name).read_bytes() == p.read_bytes(),
                    'model mismatch ' + name)
    receipt = {'commands': commands, 'counts': dict(stats),
               'files': {p.name: sha256(p.read_bytes()).hexdigest() for p in directory.iterdir()}}
    (directory / 'receipt.json').write_text(json.dumps(receipt, indent=2) + '\n')
    print('PASS release extraction, scalar normalization checks and model comparison', stats)


if __name__ == '__main__':
    run()

