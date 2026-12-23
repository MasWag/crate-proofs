use creusot_std::prelude::*;

extern_spec! {
    mod core {
        mod char {
            #[check(terminates)]
            #[requires(value@ <= 0x10FFFF && (value@ < 0xD800 || value@ > 0xDFFF))]
            #[ensures(result@ == value@)]
            unsafe fn from_u32_unchecked(value: u32) -> char;
        }
    }
}

#[check(terminates)]
#[requires(byte@ < 128)]
#[ensures(result@ == byte@)]
pub(crate) fn ascii(byte: u8) -> char {
    unsafe { core::char::from_u32_unchecked(byte as u32) }
}

#[check(terminates)]
#[requires(194 <= a@ && a@ <= 223 && 128 <= b@ && b@ <= 191)]
#[ensures(result@ == (a@ - 192) * 64 + (b@ - 128))]
pub(crate) fn two(a: u8, b: u8) -> char {
    let scalar = (a as u32 - 192) * 64 + (b as u32 - 128);
    unsafe { core::char::from_u32_unchecked(scalar) }
}

#[check(terminates)]
#[requires(224 <= a@ && a@ <= 239 && 128 <= b@ && b@ <= 191 && 128 <= c@ && c@ <= 191)]
#[requires(a@ == 224 ==> 160 <= b@)]
#[requires(a@ == 237 ==> b@ <= 159)]
#[ensures(result@ == (a@ - 224) * 4096 + (b@ - 128) * 64 + (c@ - 128))]
pub(crate) fn three(a: u8, b: u8, c: u8) -> char {
    let scalar = (a as u32 - 224) * 4096 + (b as u32 - 128) * 64 + (c as u32 - 128);
    unsafe { core::char::from_u32_unchecked(scalar) }
}

#[check(terminates)]
#[requires(240 <= a@ && a@ <= 244 && 128 <= b@ && b@ <= 191 && 128 <= c@ && c@ <= 191 && 128 <= d@ && d@ <= 191)]
#[requires(a@ == 240 ==> 144 <= b@)]
#[requires(a@ == 244 ==> b@ <= 143)]
#[ensures(result@ == (a@ - 240) * 262144 + (b@ - 128) * 4096 + (c@ - 128) * 64 + (d@ - 128))]
pub(crate) fn four(a: u8, b: u8, c: u8, d: u8) -> char {
    let scalar = (a as u32 - 240) * 262144
        + (b as u32 - 128) * 4096
        + (c as u32 - 128) * 64
        + (d as u32 - 128);
    unsafe { core::char::from_u32_unchecked(scalar) }
}
