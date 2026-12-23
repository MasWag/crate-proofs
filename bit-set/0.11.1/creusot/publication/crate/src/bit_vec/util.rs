#[allow(unused_imports)] //~G
use creusot_std::prelude::{ensures, pearlite}; //~G
#[cfg(creusot)] //~G
use creusot_std::logic::ops::NthBitLogic; //~G
#[ensures(forall<k> 0 <= k && k < 8 ==> result.nth_bit(k) == byte.nth_bit(7 - k))] //@
pub(crate) fn reverse_bits(byte: u8) -> u8 {
    byte.reverse_bits() //~A5
}

#[cfg(not(creusot))] //@
#[allow(dead_code)] //~A5
static REVERSE_TABLE: [u8; 256] = {
    let mut tbl = [0u8; 256];
    let mut i: u8 = 0;
    loop {
        tbl[i as usize] = i.reverse_bits();
        if i == 255 {
            break;
        }
        i += 1;
    }
    tbl
};
