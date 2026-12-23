"""Generate a proof overlay by insertion only."""
import json
import hashlib
import sys
from pathlib import Path

root = Path(__file__).resolve().parents[1]
lock = json.loads((root.parent / 'source.lock.json').read_text())
for module in ('no_panic', 'input', 'lib', 'reader'):
    path = 'src/' + module + '.rs'
    data = (root.parent / '.work/source' / path).read_bytes()
    assert hashlib.sha256(data).hexdigest() == lock['files'][path]['sha256']
    source = data.decode()

    def insert(marker, annotation):
        global source
        assert source.count(marker) == 1, marker
        source = source.replace(marker, annotation + '\n' + marker)

    def contract(name, *posts, pre=None):
        marker = next(line for line in source.splitlines() if ' fn ' + name in line)
        partial = ('read_all<', 'read_all_optional<', 'read_partial<', 'get(', 'subslice(',
                   'from(value: &', 'peek(', 'read_byte(', 'read_bytes(', 'read_bytes_to_end(',
                   'skip_to_end(')
        attrs = [] if name in partial else ['#[check(terminates)]']
        if pre:
            attrs.append('#[requires(' + pre + ')]')
        attrs.extend('#[ensures(' + p + ')]' for p in posts)
        insert(marker, '\n'.join('    ' + attr for attr in attrs))

    if module != 'lib':
        source = '#[allow(unused_imports)]\nuse creusot_std::prelude::{logic, check, ensures, requires, Seq};\n' + source
    if module in ('reader', 'input', 'lib'):
        insert('mod input;' if module == 'lib' else 'use crate::{', '#[cfg(creusot)]\nuse creusot_std::std::ops::FnOnceExt as _;')
    if module in ('input', 'lib'):
        initial = 'r.pos()@ == 0 && r.data() == x.data()'
        outcome = 'match y { Err(e) => result == Err(e), Ok(v) => if (^r).pos()@ == (^r).data().len() { result == Ok(v) } else { result == Err(incomplete_read) } }'
        arg = 'Some(r)' if module == 'lib' else 'r'
        pre = f'forall<r: &mut Reader> {initial} ==> read.precondition(({arg},))'
        post = f'exists<r: &mut Reader, y: Result<R, E>> {initial} && read.postcondition_once(({arg},), y) && {outcome}'
        if module == 'lib':
            insert('mod input;', '#[allow(unused_imports)]\nuse creusot_std::prelude::{ensures, requires};')
            contract('read_all_optional<', 'match input { None => read.postcondition_once((None,), result), Some(x) => ' + post + ' }',
                     pre='match input { None => read.precondition((None,)), Some(x) => ' + pre + ' }')
        else:
            contract('read_all<', post.replace('x.data()', 'self.data()'), pre=pre.replace('x.data()', 'self.data()'))
    if module == 'no_panic':
        insert("impl<'a> Slice", """impl<'a> Slice<'a> {
    #[logic]
    #[ensures(result.len() <= usize::MAX@)]
    pub(crate) fn data(self) -> Seq<u8> { pearlite! { self.bytes@ } }
}""")
        contract('new(', 'result.data() == bytes@')
        contract('get(', 'match result { Some(b) => i@ < self.data().len() && *b == self.data()[i@], None => i@ >= self.data().len() }')
        contract('subslice(', 'match result { Some(s) => r.start@ <= r.end@ && r.end@ <= self.data().len() && s.data() == self.data().subsequence(r.start@, r.end@), None => r.start@ > r.end@ || r.end@ > self.data().len() }')
    if module in ('input', 'no_panic'):
        contract('is_empty(', 'result == (self.data().len() == 0)')
        contract('len(', 'result@ == self.data().len()')
        contract('as_slice_less_safe(', 'result@ == self.data()')
    if module == 'input':
        insert("impl<'a> Input", """impl<'a> Input<'a> {
    #[logic]
    pub(crate) fn data(self) -> Seq<u8> { self.value.data() }
}""")
        contract('from(bytes', 'result.data() == bytes@')
        contract('from(value: &', 'result.data() == value@')
        contract('from(value: no', 'result.data() == value.data()')
        contract('into_value(', 'result.data() == self.data()')
    if module == 'reader':
        insert('use crate::{', '#[cfg(creusot)]\nuse creusot_std::prelude::PartialEq;')
        insert('#[derive(Clone, Copy, Debug', '#[derive(creusot_std::prelude::DeepModel)]')
        insert("impl<'a> Reader", """impl<'a> Reader<'a> {
    #[logic]
    pub(crate) fn pos(&self) -> usize { self.i }
    #[logic]
    pub(crate) fn data(&self) -> Seq<u8> { self.input.data() }
}""")
        contract('new(', 'result.pos()@ == 0 && result.data() == input.data()')
        contract('at_end(', 'result == (self.pos()@ == self.data().len())')
        contract('peek(', 'result == (self.i@ < self.input.data().len() && self.input.data()[self.i@] == b)')
        preserve = '(^self).input == self.input'
        contract('read_byte(', preserve, 'match result { Ok(b) => self.i@ < self.input.data().len() && b == self.input.data()[self.i@] && (^self).i@ == self.i@ + 1, Err(_) => self.i@ >= self.input.data().len() && ^self == *self }')
        valid = 'self.i@ <= self.input.data().len()'
        transition = 'self.i@ + num_bytes@ <= self.input.data().len() && (^self).i@ == self.i@ + num_bytes@'
        fail = 'self.i@ + num_bytes@ > self.input.data().len() && ^self == *self'
        contract('read_bytes(', preserve, f'match result {{ Ok(s) => {transition} && s.data() == self.input.data().subsequence(self.i@, (^self).i@), Err(_) => {fail} }}')
        end = '(^self).i@ == self.input.data().len()'
        contract('read_bytes_to_end(', preserve, end, 'result.data() == self.input.data().subsequence(self.i@, self.input.data().len())', pre=valid)
        contract('read_partial<',
                 'exists<r: &mut Reader, y: Result<R, E>> *r == *self && ^r == ^self && read.postcondition_once((r,), y) && match y { Err(e) => result == Err(e), Ok(v) => match result { Ok((s,w)) => v == w && s.data() == (^self).data().subsequence(self.i@, (^self).i@), Err(_) => false } }',
                 pre='(forall<r: &mut Reader> *r == *self ==> read.precondition((r,))) && (forall<r: &mut Reader, v: R> *r == *self && read.postcondition_once((r,), Ok(v)) ==> self.i@ <= (^r).i@ && (^r).i@ <= (^r).data().len())')
        contract('skip_to_end(', preserve, end, pre=valid)

    if module in ('input', 'reader'):
        insert("impl core::fmt::Debug", "#[cfg(not(creusot))]")
    if module == 'reader':
        insert("    pub fn skip(", "    #[cfg(not(creusot))]")
    out = root / path
    if '--check' in sys.argv:
        if out.read_bytes() != source.encode():
            raise ValueError(path)
    else:
        out.write_bytes(source.encode())
