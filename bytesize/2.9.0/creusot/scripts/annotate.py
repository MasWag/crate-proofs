"""Select exact source ranges and attach contracts for the integer API."""
import hashlib
import json
from pathlib import Path
import sys

root = Path(__file__).resolve().parents[1]
lock = json.loads((root.parent / 'source.lock.json').read_text())


def lines(module):
    name = 'src/' + module + '.rs'
    data = (root.parent / '.work/source' / name).read_bytes()
    if hashlib.sha256(data).hexdigest() != lock['files'][name]['sha256']:
        raise ValueError(name)
    return [''] + data.decode().splitlines(keepends=True)


lib, parse = lines('lib'), lines('parse')
out = ['use creusot_std::prelude::{check, ensures, requires};\n',
       '#[cfg(creusot)]\nuse creusot_std::std::ops::FnOnceExt as _;\n']


def select(start, stop, post=None, pre=None, module=lib, total=True):
    pad = '    ' if module[start].startswith('    ') else ''
    if post:
        if total:
            out.append(pad + '#[check(terminates)]\n')
        if pre:
            out.append(pad + '#[requires(' + pre + ')]\n')
        out.append(pad + '#[ensures(' + post + ')]\n')
    out.extend(module[start:stop+1])
    out.append('\n')


select(72, 95)
units = ['Byte', 'KiloByte', 'MegaByte', 'GigaByte', 'TeraByte', 'PetaByte', 'ExaByte',
         'KibiByte', 'MebiByte', 'GibiByte', 'TebiByte', 'PebiByte', 'ExbiByte']
weights = [1] + [base**i for base in (1000, 1024) for i in range(1, 7)]


def cases(arg, values):
    return 'match ' + arg + ' { ' + ', '.join(
        f'Unit::{key} => {val}' for key, val in zip(units, values, strict=True)) + ' }'


out.append('mod parse {\nuse super::*;\n#[non_exhaustive]\n#[derive(Clone, Copy)]\n')
select(103, 146, module=parse)
select(147, 165, 'result@ == ' + cases('*self', weights), module=parse)
select(175, 177, 'result@ == ' + cases('self', weights), module=parse)
symbols = ['B', 'kB', 'MB', 'GB', 'TB', 'PB', 'EB', 'KiB', 'MiB', 'GiB', 'TiB', 'PiB', 'EiB']
for name, symbol in zip(units, symbols, strict=True):
    out.append(f'#[cfg(creusot)]\nconst {name.upper()}: &str = "{symbol}";\n')
select(187, 203, 'result == ' + cases('self', ['Self::' + key.upper() for key in units]), module=parse)
out.append('}\n}\npub use parse::Unit;\n')

factors = [base**i for i in range(1, 7) for base in (1000, 1024)]
for i, scale in enumerate(factors):
    fn = 'Into::<u64>::into'
    relation = fn + '.postcondition_once((size,), n)'
    select(114 + i*5, 116 + i*5,
           f'exists<n: u64> {relation} && result@ == n@ * {scale}',
           f'{fn}.precondition((size,)) && (forall<n: u64> {relation} ==> n@ * {scale} <= u64::MAX@)',
           total=False)

out.append('#[derive(Copy, Clone)]\n')
select(175, 182)
select(192, 194, 'result == (self.0@ == 0)')
select(198, 200, 'result.0 == size')
for i, scale in enumerate(factors):
    select(204 + i*6, 206 + i*6, f'result.0@ == size@ * {scale}', f'size@ * {scale} <= u64::MAX@')


def checked(start, value, domain):
    select(start, start+5, f'match result {{ Some(v) => ({domain}) && v.0@ == {value}, None => !({domain}) }}')


product = 'count@ * (' + cases('unit', weights) + ')'
checked(285, product, product + ' <= u64::MAX@')
select(294, 296, 'result == self.0')
for start, sat, expr, valid, clamp in (
    (412, 477, 'self.0@ + rhs.0@', 'self.0@ + rhs.0@ <= u64::MAX@', 'u64::MAX@'),
    (428, 491, 'self.0@ - rhs.0@', 'self.0@ >= rhs.0@', '0'),
    (444, 505, 'self.0@ * rhs@', 'self.0@ * rhs@ <= u64::MAX@', 'u64::MAX@'),
):
    checked(start, expr, valid)
    select(sat, sat+2, f'result.0@ == if {valid} {{ {expr} }} else {{ {clamp} }}')
checked(460, 'self.0@ / rhs@', 'rhs@ != 0')
select(508, 508)
out.append("""#[cfg(creusot)]
#[allow(dead_code)]
#[creusot_std::prelude::logic]
#[ensures(<u64 as Into<u64>>::into.precondition((n,)))]
#[ensures(forall<y: u64> <u64 as Into<u64>>::into.postcondition_once((n,), y) ==> y == n)]
fn conversion_domain(n: u64) {}
""")
target = root / 'src/lib.rs'
data = ''.join(out).encode()
if '--check' in sys.argv:
    if target.read_bytes() != data:
        raise ValueError(target)
else:
    target.write_bytes(data)
