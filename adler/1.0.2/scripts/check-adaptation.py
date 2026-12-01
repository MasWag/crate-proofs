#!/usr/bin/env python3.11
"""Check/materialize only fixed-four-lane helper unrolling; core unchanged."""
import argparse
from pathlib import Path
p=argparse.ArgumentParser();p.add_argument('--prepare',action='store_true');a=p.parse_args()
r=Path(__file__).resolve().parents[1]; src=r/'.work/source/src'; dst=r/'.work/adapted'
text=(src/'algo.rs').read_text()
repls=[('        for (s, o) in self.0.iter_mut().zip(other.0.iter()) {\n            *s += o;\n        }', '\n'.join(f'        self.0[{i}] += other.0[{i}];' for i in range(4))),
('        for s in self.0.iter_mut() {\n            *s %= quotient;\n        }', '\n'.join(f'        self.0[{i}] %= quotient;' for i in range(4))),
('        for s in self.0.iter_mut() {\n            *s *= rhs;\n        }', '\n'.join(f'        self.0[{i}] *= rhs;' for i in range(4)))]
for old,new in repls:
    assert text.count(old)==1, 'release helper changed'
    text=text.replace(old,new)
expected={'algo.rs':text,'lib.rs':(src/'lib.rs').read_text()}
if a.prepare:
    dst.mkdir(parents=True,exist_ok=True)
    for name,text in expected.items(): (dst/name).write_text(text)
for name,text in expected.items(): assert (dst/name).read_text()==text, 'adaptation mismatch '+name
print('Only three fixed-four-lane loops unrolled; full compute and public lib bytes unchanged')
