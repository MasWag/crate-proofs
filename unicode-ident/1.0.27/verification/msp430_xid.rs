#![no_std]

fn membership_flags(ch: char) -> u8 {
    u8::from(unicode_ident::is_xid_start(ch)) | (u8::from(unicode_ident::is_xid_continue(ch)) << 1)
}

#[no_mangle]
pub extern "C" fn supplementary_membership() -> u8 {
    membership_flags('\u{10000}')
}

#[no_mangle]
pub extern "C" fn bmp_membership() -> u8 {
    membership_flags('\u{00AA}')
}
