use std::{cell::Cell, vec::IntoIter};

#[derive(Default)]
struct Once(Cell<bool>);

impl IntoIterator for &Once {
    type Item = &'static u8;
    type IntoIter = IntoIter<Self::Item>;

    fn into_iter(self) -> Self::IntoIter {
        if self.0.replace(true) {
            vec![&b'a'].into_iter()
        } else {
            Vec::new().into_iter()
        }
    }
}

fn main() {
    // The first traversal of the right operand is empty. The second has an item.
    let right = Once::default();
    let _ = strsim::generic_levenshtein(&vec![b'a'], &right);
}
