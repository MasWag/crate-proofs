use toml_writer::{TomlInteger, TomlIntegerFormat, ToTomlValue};

fn main() {
    let n = 42 as Number;
    #[cfg(control)]
    assert_eq!(TomlInteger::new(n).to_toml_value(), "42");
    #[cfg(not(control))]
    assert_eq!(
        TomlIntegerFormat::new().as_hex_lower().format(n).unwrap().to_toml_value(),
        "0x2a"
    );
}
