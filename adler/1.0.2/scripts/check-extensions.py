#!/usr/bin/env python3.11
"""Materialize/check additive calls to unchanged Rust trait default bodies."""
import argparse
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--prepare',action='store_true');a=p.parse_args()
r=Path(__file__).resolve().parents[1];dst=r/'.work/extensions'
expected={'lib.rs':(r/'.work/adapted/lib.rs').read_bytes()+(r/'verification/extensions/wrappers.rs').read_bytes(),'algo.rs':(r/'.work/adapted/algo.rs').read_bytes()}
if a.prepare:
 dst.mkdir(exist_ok=True)
 for name,data in expected.items():(dst/name).write_bytes(data)
for name,data in expected.items():assert (dst/name).read_bytes()==data, 'additive wrapper materialization changed'
print('Exact adapted source plus maintained trait default-call wrappers; no replaced default body')
