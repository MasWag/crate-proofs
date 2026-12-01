#!/usr/bin/env python3.11
"""Regenerate the actual generic Rust Hasher::write_u8 body, compare exact bytes.

The shared extractor only accepts local application roots. This standalone
standard-library root has no concrete dictionary, preventing emission of
unsupported extra fields in the frozen backend's builtin Hasher record.
"""
import argparse, hashlib, json, os, re, subprocess, tempfile
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--profile',required=True);p.add_argument('--no-default-features',action='store_true');a=p.parse_args()
r=Path(__file__).resolve().parents[1]
out=Path(tempfile.mkdtemp(prefix='byte-default-',dir=Path(os.environ.get('AENEAS_RUN_DIR',str(r/'.work')))))
cmd=['charon','cargo','--preset=aeneas','--start-from','core::hash::Hasher::write_u8','--include','core::hash::Hasher::write_u8','--dest-file',str(out/'adler.llbc'),'--','--lib','--locked','--offline']
if a.no_default_features:cmd.append('--no-default-features')
for args in [cmd,['aeneas','-backend','lean','-namespace','HasherDefaults','-dest',str(out),str(out/'adler.llbc')]]:
 print(repr(args),flush=True)
 env=os.environ.copy();env['RUSTUP_TOOLCHAIN']=os.environ['AENEAS_EXTRACT_RUST']
 name='charon' if args[0]=='charon' else 'aeneas'
 completed=subprocess.run(args,cwd=r/'verification/extensions',env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 (out/(name+'.log')).write_bytes(completed.stdout);print(completed.stdout.decode(errors='replace'),flush=True);completed.check_returncode()
(out/'compiler.txt').write_bytes(subprocess.check_output(['rustup','run',os.environ['AENEAS_EXTRACT_RUST'],'rustc','-vV']))
(out/'commands.json').write_text(json.dumps({'extraction_rust':os.environ['AENEAS_EXTRACT_RUST'],'charon':cmd,'aeneas':['aeneas','-backend','lean','-namespace','HasherDefaults','-dest',str(out),str(out/'adler.llbc')]},indent=2)+'\n')
actual=(out/'Adler.lean').read_bytes()
assert not re.search(rb'(?m)^\s*(?:axiom|opaque|partial\s+def)\b|\b(?:sorry|admit)\b',actual), 'incomplete default model'
assert b'def core.hash.Hasher.write_u8.default' in actual
maintained=r/'aeneas/profiles'/a.profile/'proofs/Generated/aarch64-apple-darwin/HasherDefaults.lean'
assert actual==maintained.read_bytes(), 'actual standard default regeneration differs'
print('Exact generic Hasher::write_u8 regenerated SHA256',hashlib.sha256(actual).hexdigest())
