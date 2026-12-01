use utf8_iter::{CharIndicesWithHandler, DefaultHandler, Utf8CharIndicesWithHandler};

fn main() {
    let mut bytes = Utf8CharIndicesWithHandler::new(b"x", DefaultHandler::new());
    assert_eq!(bytes.next_back(), Some((0, 'x')));
    assert!(bytes.as_slice().is_empty());
    assert_eq!(bytes.offset(), 0);

    let mut string = CharIndicesWithHandler::new("x", DefaultHandler::new());
    assert_eq!(string.next_back(), Some((0, 'x')));
    assert!(string.as_str().is_empty());
    assert_eq!(string.offset(), 0);

    let mut standard = "x".char_indices();
    assert_eq!(standard.next_back(), Some((0, 'x')));
    assert_eq!(standard.offset(), 0);
    println!("next_back exhaustion reports offset 0 for both generic APIs and std");

    let mut control = CharIndicesWithHandler::new("x", DefaultHandler::new());
    assert_eq!(control.next(), Some((0, 'x')));
    assert_eq!(control.offset(), 1);
}
