use utf16_iter::{Utf16CharIndicesWithHandler, Utf16Handler};
use utf_types::utf16::{Bmp, SurrogatePair};
struct Handler;
impl Utf16Handler for Handler {
    type Output = char;
    fn bmp(&self, b: Bmp) -> char { b.to_char() }
    fn surrogate_pair(&self, p: SurrogatePair) -> char { p.to_char() }
}

#[test]
fn exhausted_from_back() {
    for s in [&[65u16][..], &[0xD83E, 0xDD73]] {
        let mut iter = Utf16CharIndicesWithHandler::new(s, Handler);
        assert!(iter.next_back().is_some());
        assert_eq!(iter.next(), None);
        assert_eq!(iter.offset(), 0);
        let mut forward = Utf16CharIndicesWithHandler::new(s, Handler);
        assert!(forward.next().is_some());
        assert_eq!(forward.offset(), s.len());
    }
}
