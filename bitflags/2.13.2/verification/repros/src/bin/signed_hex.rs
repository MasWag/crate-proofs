use bitflags::{bitflags, parser};

bitflags! {
    struct Flags: i8 {
        const LOW = 1;
    }
}

fn main() {
    let mut text = String::new();
    let control = Flags::from_bits_retain(i8::MAX);
    parser::to_writer(&control, &mut text).unwrap();
    assert_eq!(parser::from_str::<Flags>(&text).unwrap().bits(), i8::MAX);

    text.clear();
    let flags = Flags::from_bits_retain(i8::MIN);
    parser::to_writer(&flags, &mut text).unwrap();
    assert_eq!(text, "0x80");
    let error = parser::from_str::<Flags>(&text).err().unwrap();
    println!("input={} text={text:?} parse_error={error}", flags.bits());
    assert_eq!(error.to_string(), "invalid hex flag");
}
