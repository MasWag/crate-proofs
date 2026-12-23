#!/usr/bin/env python3
"""Derive proofs/Spec/Model.lean from the frozen spec-draft/SpecModel.lean.

The derived module is the draft with every `sorry` sanity-obligation theorem
removed (definitions, examples and #guard test vectors are kept byte for byte).
Each removed statement is written to spec-draft/obligations.json. With --check,
the maintained Spec/Model.lean must equal the derivation and every obligation
must be restated verbatim (same name and statement) in some proofs/Proofs/*.lean
module or listed in theorems.json "open_spec_obligations".
"""
import json
import re
import sys
from pathlib import Path

profile = Path(__file__).resolve().parents[1]
draft = (profile / 'spec-draft/SpecModel.lean').read_text()


def split(text):
    lines = text.split('\n')
    out, obligations, i = [], [], 0
    while i < len(lines):
        line = lines[i]
        if re.match(r'^theorem \w+', line):
            j = i
            while 'sorry' not in lines[j] and not (j > i and (lines[j] == '' or re.match(r'^(theorem|def|example|#guard|/-)', lines[j]))):
                j += 1
            if 'sorry' in lines[j]:
                block = '\n'.join(lines[i:j + 1])
                name = re.match(r'^theorem (\w+)', line).group(1)
                stmt = re.sub(r':=\s*by\s*sorry\s*$', '', block.strip(), flags=re.S).strip()
                obligations.append({'name': name, 'statement': stmt})
                # drop a directly preceding doc comment belonging to the theorem
                if out and out[-1].rstrip().endswith('-/'):
                    k = len(out) - 1
                    while k >= 0 and not out[k].startswith('/-'):
                        k -= 1
                    if k >= 0 and out[k].startswith('/--'):
                        del out[k:]
                i = j + 1
                continue
        out.append(line)
        i += 1
    return '\n'.join(out), obligations


model, obligations = split(draft)
target = profile / 'proofs/Spec/Model.lean'
if '--check' in sys.argv:
    if target.read_text() != model:
        raise SystemExit('Spec/Model.lean differs from the frozen draft minus obligations')
    sanity = '\n'.join(p.read_text() for p in sorted((profile / 'proofs/Proofs').glob('*.lean')))
    norm = lambda s: re.sub(r'\s+', ' ', s)
    missing = [o['name'] for o in obligations if norm(o['statement']) not in norm(sanity)]
    inventory = json.loads((profile / 'theorems.json').read_text())
    open_ = set(inventory.get('open_spec_obligations', [])) | set(inventory.get('refuted_spec_obligations', {}))
    unexplained = [m for m in missing if m not in open_]
    if unexplained:
        raise SystemExit(f'spec obligations neither restated nor recorded open: {unexplained}')
    print(f'Spec model derived from the frozen draft; {len(obligations) - len(missing)} obligations restated, {len(missing)} recorded open.')
else:
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(model)
    (profile / 'spec-draft/obligations.json').write_text(json.dumps(obligations, indent=1, ensure_ascii=False) + '\n')
    print(f'wrote {target} and {len(obligations)} obligations')
