#!/usr/bin/env python3
"""Derive the annotated Creusot copy src/lib.rs from the locked release lib.rs.

Every change is an inserted line ending in the marker `// creusot-annotation`,
except the primitive-impl macro, whose tuples gain a third literal width argument
used only by the `#[ensures]` contract (also marked).  `--check` verifies that
src/lib.rs equals this derivation and that removing the marked lines and the
macro width argument gives back the release bytes exactly.
"""
import re
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RELEASE = ROOT.parent / '.work/source/src/lib.rs'
M = '  // creusot-annotation'

# (anchor line text, lines to insert before it); anchors must be unique.
INSERT_BEFORE = [
    ('mod util;', ['#[allow(unused_imports)]', 'use creusot_std::prelude::{ensures, requires};']),
    ('    fn bits() -> usize;', ['    #[ensures(result@ >= 8 && result@ % 8 == 0)]']),
    ('            fn bits() -> usize { $size }', ['            #[ensures(result@ == $lbits)]']),
    ('            fn one() -> Self { 1 }', ['            #[ensures(result@ == 1)]']),
    ('            fn zero() -> Self { 0 }', ['            #[ensures(result@ == 0)]']),
]
# Methods / impls hidden from the Creusot build (not verified; see specification.md).
HIDE = [
    'mod util;', '    pub fn from_bytes(bytes: &[u8]) -> Self {', '    pub fn from_bytes_general(bytes: &[u8]) -> Self {',
    '    pub fn to_bytes(&self) -> Vec<u8> {',
    '    pub fn all(&self) -> bool {', '    pub fn count_ones(&self) -> u64 {',
    '    pub fn count_zeros(&self) -> u64 {', '    pub fn none(&self) -> bool {',
    '    pub fn any(&self) -> bool {', '    pub fn eq_vec(&self, v: &[bool]) -> bool {',
    'impl<B: BitBlock> FromIterator<bool> for BitVec<B> {', 'impl<B: BitBlock> Extend<bool> for BitVec<B> {',
    'impl<B: BitBlock> PartialOrd for BitVec<B> {', 'impl<B: BitBlock> Ord for BitVec<B> {',
    'impl<B: BitBlock> fmt::Display for BitVec<B> {', 'impl<B: BitBlock> fmt::Debug for BitVec<B> {',
    'impl<B: BitBlock> hash::Hash for BitVec<B> {', 'impl<B: BitBlock> cmp::PartialEq for BitVec<B> {',
    'impl<B: BitBlock> cmp::Eq for BitVec<B> {}',
    "pub struct MutBorrowedBit<'a, B: 'a + BitBlock> {", "pub struct IterMut<'a, B: 'a + BitBlock = u32> {",
    "impl<'a, B: 'a + BitBlock> IterMut<'a, B> {",
    "    pub fn get_mut(&mut self, index: usize) -> Option<MutBorrowedBit<'_, B>> {",
    "    pub unsafe fn get_unchecked_mut(&mut self, index: usize) -> MutBorrowedBit<'_, B> {",
    "    pub fn iter_mut(&mut self) -> IterMut<'_, B> {",
    'impl<B: BitBlock> Deref for MutBorrowedBit<\'_, B> {', 'impl<B: BitBlock> DerefMut for MutBorrowedBit<\'_, B> {',
    'impl<B: BitBlock> Drop for MutBorrowedBit<\'_, B> {',
    'impl<B: BitBlock> Iterator for Iter<\'_, B> {', 'impl<\'a, B: BitBlock> Iterator for IterMut<\'a, B> {',
    'impl<B: BitBlock> DoubleEndedIterator for Iter<\'_, B> {', 'impl<B: BitBlock> DoubleEndedIterator for IterMut<\'_, B> {',
    'impl<B: BitBlock> ExactSizeIterator for Iter<\'_, B> {}', 'impl<B: BitBlock> ExactSizeIterator for IterMut<\'_, B> {}',
    'impl<\'a, B: BitBlock> IntoIterator for &\'a BitVec<B> {', 'impl<B: BitBlock> Iterator for IntoIter<B> {',
    'impl<B: BitBlock> DoubleEndedIterator for IntoIter<B> {', 'impl<B: BitBlock> ExactSizeIterator for IntoIter<B> {}',
    'impl<B: BitBlock> IntoIterator for BitVec<B> {', 'impl<B: BitBlock> Iterator for Blocks<\'_, B> {',
    'impl<B: BitBlock> DoubleEndedIterator for Blocks<\'_, B> {', 'impl<B: BitBlock> ExactSizeIterator for Blocks<\'_, B> {}',
]
# Remaining BitVec methods: generic `==`/`!=` on `B` needs `B: DeepModel` and the
# generic operator calls have no specification (see specification.md).  UNHIDE
# re-exposes the operator-free accessors verified in round 4.
HIDE += ['    pub fn from_elem(len: usize, bit: bool) -> Self {', '    pub fn from_bytes(bytes: &[u8]) -> Self {', '    pub fn from_fn<F>(len: usize, f: F) -> Self', '    pub fn from_elem_general(len: usize, bit: bool) -> Self {', '    pub fn from_bytes_general(bytes: &[u8]) -> Self {', '    pub fn from_fn_general<F>(len: usize, mut f: F) -> Self', '    fn process<F>(&mut self, that: &BitVec<B>, mut op: F, tail: bool) -> bool', "    pub fn blocks(&self) -> Blocks<'_, B> {", '    pub fn storage(&self) -> &[B] {', '    pub unsafe fn storage_mut(&mut self) -> &mut Vec<B> {', '    fn last_block_with_mask(&self) -> Option<(B, B)> {', '    fn last_block_mut_with_mask(&mut self) -> Option<(&mut B, B)> {', '    fn fix_last_block(&mut self) {', '    fn is_last_block_fixed(&self) -> bool {', '    fn storage_len_matches_nbits(&self) -> bool {', '    fn ensure_invariant(&self) {', '    pub fn get(&self, i: usize) -> Option<bool> {', '    pub unsafe fn get_unchecked(&self, i: usize) -> bool {', "    pub fn get_mut(&mut self, index: usize) -> Option<MutBorrowedBit<'_, B>> {", "    pub unsafe fn get_unchecked_mut(&mut self, index: usize) -> MutBorrowedBit<'_, B> {", '    pub fn set(&mut self, i: usize, x: bool) {', '    pub fn set_all(&mut self) {', '    pub fn negate(&mut self) {', '    pub fn union(&mut self, other: &Self) -> bool {', '    pub fn intersect(&mut self, other: &Self) -> bool {', '    pub fn or(&mut self, other: &Self) -> bool {', '    pub fn and(&mut self, other: &Self) -> bool {', '    pub fn difference(&mut self, other: &Self) -> bool {', '    pub fn xor(&mut self, other: &Self) -> bool {', '    pub fn nand(&mut self, other: &Self) -> bool {', '    pub fn nor(&mut self, other: &Self) -> bool {', '    pub fn xnor(&mut self, other: &Self) -> bool {', '    pub fn all(&self) -> bool {', '    pub fn count_ones(&self) -> u64 {', '    pub fn count_zeros(&self) -> u64 {', "    pub fn iter(&self) -> Iter<'_, B> {", "    pub fn iter_mut(&mut self) -> IterMut<'_, B> {", '    pub fn append(&mut self, other: &mut Self) {', '    pub fn split_off(&mut self, at: usize) -> Self {', '    pub fn none(&self) -> bool {', '    pub fn any(&self) -> bool {', '    pub fn to_bytes(&self) -> Vec<u8> {', '    pub fn eq_vec(&self, v: &[bool]) -> bool {', '    pub fn truncate(&mut self, len: usize) {', '    pub fn reserve(&mut self, additional: usize) {', '    pub fn reserve_exact(&mut self, additional: usize) {', '    pub fn capacity(&self) -> usize {', '    pub fn grow(&mut self, n: usize, value: bool) {', '    pub fn pop(&mut self) -> Option<bool> {', '    pub fn push(&mut self, elem: bool) {', '    pub fn len(&self) -> usize {', '    pub unsafe fn set_len(&mut self, len: usize) {', '    pub fn is_empty(&self) -> bool {', '    pub fn clear(&mut self) {', '    pub fn fill(&mut self, bit: bool) {', '    pub fn shrink_to_fit(&mut self) {', '    pub fn insert(&mut self, at: usize, bit: bool) {', '    pub fn remove(&mut self, at: usize) -> bool {', '    pub fn remove_all(&mut self) {', '    pub fn push_within_capacity(&mut self, bit: bool) -> Result<(), bool> {', 'impl<B: BitBlock> Index<usize> for BitVec<B> {', 'impl<B: BitBlock> Clone for BitVec<B> {', 'fn mask_for_bits<B: BitBlock>(bits: usize) -> B {']

UNHIDE = ['    pub fn len(&self) -> usize {', '    pub fn is_empty(&self) -> bool {', '    pub fn storage(&self) -> &[B] {', "    pub fn blocks(&self) -> Blocks<'_, B> {", '    pub fn remove_all(&mut self) {']
BLOCKS = "impl<B: BitBlock> Iterator for Blocks<'_, B> {"
UNHIDE += [
    BLOCKS,
    '    fn storage_len_matches_nbits(&self) -> bool {',
    '    pub fn reserve(&mut self, additional: usize) {',
    '    pub fn reserve_exact(&mut self, additional: usize) {',
    "impl<B: BitBlock> DoubleEndedIterator for Blocks<'_, B> {",
    "impl<B: BitBlock> ExactSizeIterator for Blocks<'_, B> {}",
    '    pub fn capacity(&self) -> usize {',
    '    pub fn shrink_to_fit(&mut self) {',
]
INSERT_BEFORE.append(('mod util;', [
    '#[cfg(creusot)]',
    'use creusot_std::{prelude::Seq, std::{slice::SliceExt as _, ops::FnExt as _}};',
]))
INSERT_BEFORE.append((BLOCKS, (ROOT / 'scripts/blocks.rs').read_text().splitlines()))
HIDE = [h for h in HIDE if h not in UNHIDE]

def block_step(back):
    tail = '(^self).iter@.to_ref_seq()'
    rest = (f'{tail}.concat(Seq::singleton(x))' if back
            else f'Seq::singleton(x).concat({tail})')
    return [
        '    #[ensures(match result {',
        '        None => self.iter@@.len() == 0,',
        '        Some(v) => exists<x: &B> B::clone.postcondition((x,), v)',
        f'            && self.iter@.to_ref_seq() == {rest}',
        '    })]',
    ]


STABLE = 'forall<w: usize, v: usize> B::bits.postcondition((), w) && B::bits.postcondition((), v) ==> w == v'
INSERT_BEFORE.append((BLOCKS, [
    '#[cfg(creusot)]',
    '#[creusot_std::prelude::logic]',
    *(f'#[ensures({STABLE.replace("B::bits", "<" + ty + " as BitBlock>::bits")})]'
      for ty in ('u8', 'u16', 'u32', 'u64', 'usize')),
    'fn primitive_widths_stable() {}',
]))


def block_count(bits):
    return f'({bits} / w@ + if {bits} % w@ == 0 {{ 0 }} else {{ 1 }})'


RESERVE = [
    '    #[requires(self.nbits@ + additional@ <= usize::MAX@)]',
    f'    #[requires({STABLE})]',
    '    #[ensures((^self).storage@ == self.storage@)]',
    '    #[ensures((^self).nbits == self.nbits)]',
]

CONTRACTS = {
    '    pub fn reserve(&mut self, additional: usize) {': RESERVE,
    '    pub fn reserve_exact(&mut self, additional: usize) {': RESERVE,
    '    fn storage_len_matches_nbits(&self) -> bool {': [
        f'    #[ensures(({STABLE}) ==> forall<w: usize> B::bits.postcondition((), w)',
        f'        ==> result == (self.storage@.len() == {block_count("self.nbits@")}))]',
    ],
    'fn blocks_for_bits<B: BitBlock>(bits: usize) -> usize {': [
        f'#[ensures(({STABLE}) ==> forall<w: usize> B::bits.postcondition((), w)',
        f'    ==> result@ == {block_count("bits@")})]',
        '#[ensures(exists<w: usize> B::bits.postcondition((), w) && 0 < w@ && bits@ < (result@ + 1) * w@)]',
    ],
    '    fn next(&mut self) -> Option<B> {': block_step(False),
    '    fn next_back(&mut self) -> Option<B> {': block_step(True),
    '    fn bytes() -> usize {': [
        '    #[ensures(0 < result@ && 8 * result@ <= usize::MAX@)]',
        '    #[ensures(exists<w: usize> Self::bits.postcondition((), w) && 8 * result@ == w@)]',
    ],
    '            fn from_byte(byte: u8) -> Self { $t::from(byte) }': [
        '            #[ensures(result@ == byte@)]',
    ],
    '    pub fn capacity(&self) -> usize {': [
        '    #[ensures(exists<w: usize> B::bits.postcondition((), w) && (result == usize::MAX || result@ >= self.storage@.len() * w@))]',
        '    #[ensures(result == usize::MAX || result@ >= self.storage@.len() * 8)]',
    ],
    '    pub fn shrink_to_fit(&mut self) {': [
        '    #[ensures((^self).storage@ == self.storage@)]',
        '    #[ensures((^self).nbits == self.nbits)]',
    ],
    '    pub fn len(&self) -> usize {': ['    #[ensures(result == self.nbits)]'],
    '    pub fn is_empty(&self) -> bool {': ['    #[ensures(result == (self.nbits@ == 0))]'],
    '    pub fn storage(&self) -> &[B] {': ['    #[ensures(result@ == self.storage@)]'],
    "    pub fn blocks(&self) -> Blocks<'_, B> {": ['    #[ensures(result.iter@@ == self.storage@)]'],
    '    pub fn remove_all(&mut self) {': ['    #[ensures((^self).nbits@ == 0)]', '    #[ensures((^self).storage@.len() == 0)]'],
    '    pub fn new() -> Self {': ['    #[ensures(result.nbits@ == 0)]', '    #[ensures(result.storage@.len() == 0)]'],
    '    pub fn with_capacity(capacity: usize) -> Self {': ['    #[ensures(result.nbits@ == 0)]', '    #[ensures(result.storage@.len() == 0)]'],
    '    pub fn new_general() -> Self {': ['    #[ensures(result.nbits@ == 0)]', '    #[ensures(result.storage@.len() == 0)]'],
    '    pub fn with_capacity_general(capacity: usize) -> Self {': ['    #[ensures(result.nbits@ == 0)]', '    #[ensures(result.storage@.len() == 0)]'],
    '    fn default() -> Self {': ['    #[ensures(result.nbits@ == 0)]', '    #[ensures(result.storage@.len() == 0)]'],
}
MACRO = [('    ($(($t: ident, $size: expr)),*) => ($(', '    ($(($t: ident, $size: expr, $lbits: expr)),*) => ($('),
         ('    (u8, 8),', '    (u8, 8, 8),'), ('    (u16, 16),', '    (u16, 16, 16),'),
         ('    (u32, 32),', '    (u32, 32, 32),'), ('    (u64, 64),', '    (u64, 64, 64),'),
         ('    (usize, core::mem::size_of::<usize>() * 8)', '    (usize, core::mem::size_of::<usize>() * 8, 64)')]


def annotate(text):
    lines = text.split('\n')
    out = []
    for line in lines:
        before = []
        for anchor, ins in INSERT_BEFORE:
            if line == anchor:
                before += ins
        if line == '    fn size_hint(&self) -> (usize, Option<usize>) {' and BLOCKS in out:
            before += ['    #[ensures(result.0@ == self.iter@@.len() && result.1 == Some(result.0))]']
        if line in HIDE:
            before.append(re.match(r'\s*', line).group(0) + '#[cfg(not(creusot))]')
        if line in CONTRACTS:
            before += CONTRACTS[line]
        out += [b + M for b in before]
        for old, new in MACRO:
            if line == old:
                line = new + M
        out.append(line)
    return '\n'.join(out)


def strip(text):
    lines = []
    for line in text.split('\n'):
        if line.endswith(M):
            body = line[:-len(M)]
            for old, new in MACRO:
                if body == new:
                    lines.append(old)
                    break
            continue
        lines.append(line)
    return '\n'.join(lines)


def main():
    release = RELEASE.read_text()
    for anchor, _ in INSERT_BEFORE:
        assert release.split('\n').count(anchor) == 1, anchor
    for h in HIDE + list(CONTRACTS):
        assert release.split('\n').count(h) == 1, h
    annotated = annotate(release)
    target = ROOT / 'src/lib.rs'
    if '--check' in sys.argv:
        if target.read_text() != annotated:
            raise SystemExit('src/lib.rs differs from the annotation derivation')
        if strip(target.read_text()) != release:
            raise SystemExit('removing the marked annotations does not give the release lib.rs')
        if (ROOT / 'src/util.rs').read_bytes() != (RELEASE.parent / 'util.rs').read_bytes():
            raise SystemExit('src/util.rs differs from the release')
        print('annotated copy = release lib.rs + marked annotations only')
    else:
        target.write_text(annotated)
        (ROOT / 'src/util.rs').write_bytes((RELEASE.parent / 'util.rs').read_bytes())


if __name__ == '__main__':
    main()
