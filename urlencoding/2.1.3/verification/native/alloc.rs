//! Single-threaded diagnostic for the unmodified release only.
use std::alloc::{GlobalAlloc, Layout, System};
use std::borrow::Cow;
use std::hint::black_box;
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};
struct Count;
static CALLS: AtomicUsize = AtomicUsize::new(0);
#[global_allocator]
static ALLOC: Count = Count;
unsafe impl GlobalAlloc for Count {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        CALLS.fetch_add(1, SeqCst);
        unsafe { System.alloc(l) }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        unsafe { System.dealloc(p, l) }
    }
}
fn main() {
    for input in ["", "abc", "aZ09-._~", "a b"] {
        CALLS.store(0, SeqCst);
        let enc = black_box(release::encode(black_box(input)));
        let n = CALLS.load(SeqCst);
        CALLS.store(0, SeqCst);
        let dec = black_box(release::decode(black_box(input))).unwrap();
        let m = CALLS.load(SeqCst);
        println!(
            "{input:?} encode borrowed={} alloc={n}, decode borrowed={} alloc={m}",
            matches!(enc, Cow::Borrowed(_)),
            matches!(dec, Cow::Borrowed(_))
        );
    }
}
