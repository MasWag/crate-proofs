use creusot_std::logic::ops::NthBitLogic;
use creusot_std::prelude::*;

// A noncanonical prefix is accepted too. Byte 10 has one payload bit.
#[logic(open)]
pub fn more(s: Seq<u8>, i: Int) -> bool {
    pearlite! { forall<j> 0 <= j && j < i ==> 128 <= s[j]@ }
}

#[logic(open)]
pub fn valid(s: Seq<u8>, n: Int) -> bool {
    pearlite! { 1 <= n && n <= s.len() && n <= 10 && more(s, n-1)
    && s[n-1]@ < (if n == 10 { 2 } else { 128 }) }
}

#[logic(open)]
pub fn packed(x: u64, s: Seq<u8>, n: Int) -> bool {
    pearlite! { forall<i,t> 0 <= i && 0 <= t && t < 7 && 7*i+t < 64 ==>
    x.nth_bit(7*i+t) == (i < n && s[i].nth_bit(t)) }
}

#[logic(open)]
pub fn decoded(s: Seq<u8>, r: Option<(u64, usize)>) -> bool {
    pearlite! { match r {
        Some((x,n)) => valid(s,n@) && packed(x,s,n@),
        None => forall<k> !valid(s,k)
    } }
}

#[logic(open)]
pub fn signed(s: Seq<u8>, r: Option<(i64, usize)>) -> bool {
    pearlite! { match r {
        Some((x,n)) => valid(s,n@) && exists<y:u64> packed(y,s,n@)
            && x == (if y.nth_bit(0) { !(y >> 1usize) } else { y >> 1usize }) as i64,
        None => forall<k> !valid(s,k)
    } }
}

#[logic]
#[bitwise_proof]
#[ensures(((b & 128u8) == 0u8) == (b@ < 128))]
#[ensures((b & 127u8)@ < 128)]
pub fn mask(b: u8) {}

#[logic]
#[bitwise_proof]
#[requires(0 <= t && t < 7 && y@ == (b & 127u8)@)]
#[ensures(y.nth_bit(t) == b.nth_bit(t))]
fn payload(y: u64, b: u8, t: Int) {}

#[logic]
#[bitwise_proof]
#[requires(0 <= t && t < 64)]
#[ensures(!0u64.nth_bit(t))]
fn zero(t: Int) {}

#[logic]
#[ensures(packed(0u64, s, 0))]
pub fn empty(s: Seq<u8>) {
    let _ = zero;
}

#[logic]
#[bitwise_proof]
#[requires(y@ < 128 && a@ == 7*j && 0 <= j && j < 10 && 0 <= q && q < 64)]
#[ensures((x | (y << a)).nth_bit(q) ==
    (x.nth_bit(q) || (7*j <= q && q < 7*j + 7 && y.nth_bit(q-7*j))))]
fn shift_or(x: u64, y: u64, a: usize, j: Int, q: Int) {}

#[logic]
#[requires(y@ < 128 && a@ == 7*j && 0 <= j && j < 10)]
#[requires(0 <= i && 0 <= t && t < 7 && 7*i+t < 64)]
#[ensures((x | (y << a)).nth_bit(7*i+t) == (x.nth_bit(7*i+t) || (i == j && y.nth_bit(t))))]
fn place(x: u64, y: u64, a: usize, j: Int, i: Int, t: Int) {
    shift_or(x, y, a, j, 7 * i + t)
}

#[logic]
#[requires(packed(x,s,j) && 0 <= j && j < 10 && j < s.len() && a@ == 7*j)]
#[requires(y@ == (s[j] & 127u8)@)]
#[ensures(packed(x | (y << a), s, j+1))]
fn step(x: u64, y: u64, a: usize, s: Seq<u8>, j: Int) {
    mask(s[j]);
    let _ = payload;
    let _ = place;
}

#[logic]
#[requires(packed(x,s,j) && 0 <= j && j < 10 && j < s.len() && a@ == 7*j)]
#[ensures(forall<y:u64> y@ == (s[j] & 127u8)@ ==> packed(x | (y << a), s, j+1))]
pub fn advance(x: u64, a: usize, s: Seq<u8>, j: Int) {
    let _ = step;
}

macro_rules! narrowing {
    ($src:ty, $dst:ty) => {
        extern_spec! {
            impl std::convert::TryFrom<$src> for $dst {
                #[check(ghost)]
                #[ensures(match result {
                    Ok(n) => n@ == x@,
                    Err(_) => x@ < <$dst>::MIN@ || <$dst>::MAX@ < x@
                })]
                fn try_from(x:$src) -> Result<$dst, std::num::TryFromIntError>;
            }
        }
    };
}
narrowing!(u64, u8);
narrowing!(u64, u16);
narrowing!(u64, u32);
narrowing!(u64, usize);
narrowing!(i64, i8);
narrowing!(i64, i16);
narrowing!(i64, i32);
narrowing!(i64, isize);
