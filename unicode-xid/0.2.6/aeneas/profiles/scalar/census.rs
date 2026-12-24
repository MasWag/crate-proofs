//! Exhaustive native check against the independent reference bitmap.
use unicode_xid::UnicodeXID;

fn main() {
    let flags = std::fs::read(std::env::args().nth(1).unwrap()).unwrap();
    let mut n = 0;
    for c in char::MIN..=char::MAX {
        let actual = c.is_xid_start() as u8 | ((c.is_xid_continue() as u8) << 1);
        assert_eq!(actual, flags[c as usize], "U+{:04X}", c as u32);
        n += 1;
    }
    assert_eq!(n, 1_112_064);
    println!("{n} scalar values checked, zero differences");
}
