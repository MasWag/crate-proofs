extern crate cesu8;

fn main() {
    assert!(cesu8::from_java_cesu8(b"\0").is_err());
}
