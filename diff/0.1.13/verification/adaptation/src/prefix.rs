// Comparisons are supplied in the release traversal's order.
pub fn common_run(equals: &[bool]) -> usize {
    let mut n = 0;
    while n < equals.len() && equals[n] {
        n += 1;
    }
    n
}
