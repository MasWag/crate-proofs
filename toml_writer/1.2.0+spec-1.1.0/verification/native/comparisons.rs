use std::collections::BTreeMap;
use toml_writer::{
    ToTomlKey, ToTomlValue, TomlIntegerFormat, TomlKeyBuilder, TomlStringBuilder, TomlWrite,
};

fn hex(s: &str) -> String {
    s.as_bytes().iter().map(|b| format!("{b:02x}")).collect()
}

fn check(s: &str) {
    let k = TomlKeyBuilder::new(s);
    let v = TomlStringBuilder::new(s);
    let keys = [
        Some(k.as_default()),
        Some(k.as_basic()),
        k.as_unquoted(),
        k.as_literal(),
        k.as_basic_pretty(),
    ];
    let values = [
        Some(v.as_default()),
        Some(v.as_basic()),
        Some(v.as_ml_basic()),
        v.as_literal(),
        v.as_ml_literal(),
        v.as_basic_pretty(),
        v.as_ml_basic_pretty(),
    ];
    assert_eq!(s.to_toml_key(), k.as_default().to_toml_key());
    assert_eq!(s.to_toml_value(), v.as_default().to_toml_value());
    print!("{}", hex(s));
    for key in keys {
        print!(
            " {}",
            key.map(|x| hex(&x.to_toml_key())).unwrap_or("-".into())
        );
    }
    for value in values {
        print!(
            " {}",
            value.map(|x| hex(&x.to_toml_value())).unwrap_or("-".into())
        );
    }
    println!();
}

fn visit(s: &mut String, depth: u8) {
    check(s);
    if depth > 0 {
        for c in ['\n', '\r', '\t', '\'', '"', '\\', 'a', '文', '\x7f', '\x01'] {
            s.push(c);
            visit(s, depth - 1);
            s.pop();
        }
    }
}

fn main() {
    let mut out = String::new();
    out.open_table_header().unwrap();
    out.close_table_header().unwrap();
    out.open_array_of_tables_header().unwrap();
    out.close_array_of_tables_header().unwrap();
    out.open_inline_table().unwrap();
    out.close_inline_table().unwrap();
    out.open_array().unwrap();
    out.close_array().unwrap();
    out.key_sep().unwrap();
    out.keyval_sep().unwrap();
    out.val_sep().unwrap();
    out.space().unwrap();
    out.open_comment().unwrap();
    out.newline().unwrap();
    assert_eq!(out, "[][[]]{}[].=, #\n");
    for x in [i32::MIN, -1, 0, 1, 15, 16, 255, 256, i32::MAX] {
        let f = TomlIntegerFormat::new();
        assert_eq!(
            f.as_decimal().format(x).unwrap().to_toml_value(),
            x.to_string()
        );
        for (fmt, expected) in [
            (f.as_binary(), format!("0b{x:b}")),
            (f.as_octal(), format!("0o{x:o}")),
            (f.as_hex_upper(), format!("0x{x:X}")),
            (f.as_hex_lower(), format!("0x{x:x}")),
        ] {
            assert_eq!(
                fmt.format(x).map(|v| v.to_toml_value()),
                (x >= 0).then_some(expected)
            );
        }
    }
    let key = TomlKeyBuilder::new("a");
    let map = BTreeMap::from([
        (key.as_unquoted().unwrap(), 1),
        (key.as_literal().unwrap(), 2),
    ]);
    assert_eq!(map.len(), 2);
    let rendered = map.to_toml_value();
    assert_eq!(rendered, "{ a = 1, 'a' = 2 }");
    eprintln!("mixed key styles: {rendered}");
    visit(&mut String::new(), 4);
    for c in 0..=127u8 {
        check(&(c as char).to_string());
    }
    for n in [254, 255, 256, 257, 512] {
        for q in ['\'', '"'] {
            check(&q.to_string().repeat(n));
        }
    }
    for s in [
        "é🦀",
        "a.b",
        "a\r\nb",
        "0_1-a",
        "\u{10ffff}",
        "a\0b",
        "\u{feff}",
    ] {
        check(s);
    }
}
