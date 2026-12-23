//! Native reproducers for the bit-set 0.11.1 findings (verification/findings).
//! Run with `cargo test` in debug and in `--release`; see findings/README.md.
use bit_set::BitSet;
use std::panic::{catch_unwind, AssertUnwindSafe};

fn panic_message(r: Result<bool, Box<dyn std::any::Any + Send>>) -> String {
    match r {
        Ok(v) => format!("returned {v}"),
        Err(e) => e
            .downcast_ref::<String>()
            .cloned()
            .or_else(|| e.downcast_ref::<&str>().map(|s| s.to_string()))
            .unwrap_or_else(|| "non-string panic".into()),
    }
}

/// BITSET-001: `insert(usize::MAX)` always panics, with a build-dependent message.
#[test]
fn insert_usize_max_panics() {
    let mut empty = BitSet::new();
    assert!(!empty.contains(usize::MAX));
    let r = catch_unwind(AssertUnwindSafe(|| empty.insert(usize::MAX)));
    let m = panic_message(r);
    println!("BITSET-001 empty set: {m}");
    if cfg!(debug_assertions) {
        assert_eq!(m, "attempt to add with overflow");
    } else {
        assert_eq!(m, "index out of bounds: 18446744073709551615 >= 0");
    }

    let mut one = BitSet::new();
    one.insert(0);
    let r = catch_unwind(AssertUnwindSafe(|| one.insert(usize::MAX)));
    let m = panic_message(r);
    println!("BITSET-001 non-empty set: {m}");
    assert_eq!(m, "capacity overflow");
    // The largest insertable value is usize::MAX - 1 (not attempted: it would
    // need a 2^61-byte allocation).

    // `remove`/`contains` accept the same value without panicking.
    assert!(!one.contains(usize::MAX));
    assert!(!one.remove(usize::MAX));
}

/// BITSET-002: `shrink_to_fit` can increase `get_ref().len()`.
#[test]
fn shrink_to_fit_can_grow_len() {
    let mut s = BitSet::from_bytes(&[0x80]);
    assert_eq!(s.get_ref().len(), 8);
    s.shrink_to_fit();
    assert_eq!(s.get_ref().len(), 32);
    assert_eq!(s.iter().collect::<Vec<_>>(), vec![0]);

    let mut t = BitSet::new();
    t.insert(0);
    assert_eq!(t.get_ref().len(), 1);
    t.shrink_to_fit();
    assert_eq!(t.get_ref().len(), 32);
    assert_eq!(t.clone().into_bit_vec().len(), 32);

    // Control: the documented example (trailing empty blocks) shrinks.
    let mut u = BitSet::new();
    u.insert(3231);
    u.remove(3231);
    u.shrink_to_fit();
    assert_eq!(u.get_ref().len(), 0);
}

/// BITSET-003: the deprecation note of `BitSet::len` names `BitVec::count()`,
/// which bit-vec 0.10.1 does not define; `BitSet::count` is the equivalent.
#[test]
#[allow(deprecated)]
fn len_matches_bitset_count() {
    let s = BitSet::from_bytes(&[0b1010_0001]);
    assert_eq!(s.len(), s.count());
    // `s.get_ref().count()` does not compile with bit-vec 0.10.1; the closest
    // BitVec method is `count_ones`, which returns u64.
    assert_eq!(s.get_ref().count_ones(), 3);
}

/// BITSET-004: `make_empty` and `reset` differ in `get_ref().len()`, and
/// `reset` keeps the allocation, although the docs say they differ only in
/// whether capacity is preserved.
#[test]
fn make_empty_and_reset_differ_in_len() {
    let mut a = BitSet::with_capacity(100);
    a.insert(70);
    let mut b = a.clone();
    let cap_before = b.capacity();
    a.make_empty();
    b.reset();
    assert_eq!(a, b);
    assert_eq!(a.get_ref().len(), 100);
    assert_eq!(b.get_ref().len(), 0);
    println!("BITSET-004 capacity before reset {cap_before}, after reset {}", b.capacity());
    assert_eq!(b.capacity(), cap_before); // `Vec::clear` keeps the allocation
}

fn main() {}
