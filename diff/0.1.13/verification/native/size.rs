// Large logical slices of zero-sized values need no input buffer.
#[derive(Clone, Copy)]
struct NeverEqual;
impl PartialEq for NeverEqual {
    fn eq(&self, _: &Self) -> bool {
        false
    }
}

fn main() {
    const N: usize = (1usize << (usize::BITS / 2)) - 1;
    let n = N;
    let a: &[NeverEqual] = &[NeverEqual; N];
    assert_eq!(a.len(), n);
    assert_eq!((n + 1).checked_mul(n + 1), None);
    let _ = diff::slice(a, a);
}
