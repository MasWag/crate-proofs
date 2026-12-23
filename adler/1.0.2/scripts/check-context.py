#!/usr/bin/env python3.11
"""Check execution roots and ancestor/user Cargo configs without editing them."""
import hashlib,json,os
from pathlib import Path
r=Path(__file__).resolve().parents[1]
assert Path.cwd().resolve()==r, 'context checker must run at version root'
paths=set()
for start in [r,r/'verification/harness',r/'verification/extensions']:
 for parent in [start,*start.parents]:
  for name in ['config','config.toml']:paths.add(parent/'.cargo'/name)
home=Path(os.environ.get('CARGO_HOME',str(Path.home()/'.cargo')))
for name in ['config','config.toml']:paths.add(home/name)
actual={'execution_roots':[str(r),str(r/'verification/harness'),str(r/'verification/extensions')],'cargo_home':str(home),'configs':{str(p):hashlib.sha256(p.read_bytes()).hexdigest() for p in sorted(paths) if p.is_file()}}
expected=json.loads((r/'verification/build-context.json').read_text())
assert actual==expected, 'Cargo context changed; review execution roots and inherited configs'
print(json.dumps(actual,sort_keys=True))
