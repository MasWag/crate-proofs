use fastrand::Rng;
use std::ops::Bound::{Excluded, Included};
use std::panic::catch_unwind;
fn main() {
    let mut rng = Rng::with_seed(1);
    assert!(rng.choose_multiple(std::iter::empty::<u8>(), 3).is_empty());
    let err =
        catch_unwind(|| Rng::with_seed(1).choose_multiple(std::iter::empty::<u8>(), usize::MAX))
            .unwrap_err();
    let msg = err
        .downcast_ref::<&str>()
        .copied()
        .or_else(|| err.downcast_ref::<String>().map(String::as_str))
        .unwrap();
    assert!(msg.contains("capacity overflow"));
    let (lo, hi) = ('\u{d7ff}', '\u{e000}');
    assert!(catch_unwind(|| Rng::with_seed(1).char((Excluded(lo), Excluded(hi)))).is_err());
    for _ in 0..1024 {
        let ch = rng.char((Included(lo), Included(hi)));
        assert!(ch == lo || ch == hi);
    }
    println!("empty reservoir capacity overflow and Unicode controls confirmed");
}
