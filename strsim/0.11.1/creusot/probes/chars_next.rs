// Creusot 0.14 models Iterator::next through IteratorSpec.
// The standard Chars iterator has no implementation of that model.
pub fn first(s: &str) -> Option<char> {
    s.chars().next()
}
