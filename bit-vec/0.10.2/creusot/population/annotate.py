"""Extend the pinned annotation derivation without changing release operations."""
from pathlib import Path
import base

base.INSERT_BEFORE += [
    ('mod util;', Path(__file__).with_name('model.rs').read_text().splitlines()),
    ('    fn count_ones(self) -> usize;', [
        '    #[ensures(forall<w: usize> Self::bits.postcondition((), w) ==> result@ <= w@)]']),
    ('    fn count_zeros(self) -> usize {', [
        '    #[ensures(exists<w: usize, c: usize> Self::bits.postcondition((), w)',
        '        && Self::count_ones.postcondition((self,), c) && result@ + c@ == w@)]']),
    ('            fn count_ones(self) -> usize { self.count_ones() as usize }', [
        '            #[ensures(result@ == population::prefix(self, $lbits))]']),
    ('            fn count_zeros(self) -> usize { self.count_zeros() as usize }', [
        '            #[ensures(result@ == $lbits - population::prefix(self, $lbits))]',
        '            #[ensures(result@ <= $lbits)]',
        '            #[ensures(<Self as BitBlock>::bits.postcondition((), $t::BITS as usize))]',
        '            #[ensures(<Self as BitBlock>::count_ones.postcondition((self,), ($t::BITS as usize) - result))]']),
]
base.main()
