//! Native reproducers for bit-vec 0.10.2 findings (run with `cargo test`).
//! These are native observations, separate from the formal proofs.

fn main() {}

#[cfg(test)]
mod tests {
    use bit_vec::BitVec;
    use std::panic::catch_unwind;

    /// IntoIter implements ExactSizeIterator but inherits Iterator's default
    /// size_hint `(0, None)`, so the provided `ExactSizeIterator::len` panics.
    #[test]
    fn into_iter_exact_size_len_panics() {
        let bv = BitVec::from_elem(3, true);
        let it = bv.clone().into_iter();
        assert_eq!(it.size_hint(), (0, None));
        assert!(catch_unwind(|| ExactSizeIterator::len(&bv.clone().into_iter())).is_err());
        // Control: the borrowing iterator reports its exact length.
        assert_eq!(bv.iter().len(), 3);
    }

    /// Exactly the snippet shown in the finding: the final assertion
    /// panics inside `len()` (`left: None, right: Some(0)`).
    #[test]
    #[should_panic(expected = "assertion `left == right` failed")]
    fn into_iter_len_issue_snippet() {
        let bv = BitVec::from_elem(3, true);
        assert_eq!(bv.iter().len(), 3); // ok
        println!("{:?}", bv.clone().into_iter().size_hint()); // prints (0, None)
        assert_eq!(bv.into_iter().len(), 3); // panics
    }
}
