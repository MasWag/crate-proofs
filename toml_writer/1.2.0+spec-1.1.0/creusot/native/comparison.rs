use std::{collections::BTreeMap, fmt};
use toml_writer::{ToTomlValue, TomlStringBuilder, TomlWrite, WriteTomlKey, WriteTomlValue};
use toml_writer_creusot::collections::{CollectionEvent::*, *};

#[derive(PartialOrd, Ord, PartialEq, Eq, Copy, Clone)]
struct Item(usize);
impl WriteTomlValue for Item {
    fn write_toml_value<W: TomlWrite + ?Sized>(&self, w: &mut W) -> fmt::Result {
        w.write_str(&format!("v{}", self.0))
    }
}
impl WriteTomlKey for Item {
    fn write_toml_key<W: TomlWrite + ?Sized>(&self, w: &mut W) -> fmt::Result {
        w.write_str(&format!("k{}", self.0))
    }
}
struct Sink(Vec<String>, Option<usize>);
impl fmt::Write for Sink {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        if self.1 == Some(self.0.len()) {
            return Err(fmt::Error);
        }
        self.0.push(s.to_owned());
        Ok(())
    }
}
#[test]
fn collections() {
    for n in 0..=16 {
        let a: Vec<_> = (0..n).map(Item).collect();
        let t: BTreeMap<_, _> = a.iter().map(|&i| (i, i)).collect();
        for table in [true, false] {
            for fail in (0..=7 * n + 2).map(Some).chain([None]) {
                let mut sink = Sink(vec![], fail);
                let mut w = CollectionWriter {
                    events: vec![],
                    fail_at: fail,
                };
                let x = if table {
                    t.write_toml_value(&mut sink)
                } else {
                    a.as_slice().write_toml_value(&mut sink)
                };
                let y = if table {
                    write_inline_table(n, &mut w)
                } else {
                    write_slice(n, &mut w)
                };
                assert_eq!(x.is_ok(), y.is_ok());
                let trace: Vec<String> = w
                    .events
                    .iter()
                    .map(|e| match e {
                        OpenArray => "[".into(),
                        CloseArray => "]".into(),
                        OpenInlineTable => "{".into(),
                        CloseInlineTable => "}".into(),
                        Space => " ".into(),
                        ValueSeparator => ",".into(),
                        KeyValueSeparator => "=".into(),
                        Value(i) => format!("v{i}"),
                        Key(i) => format!("k{i}"),
                    })
                    .collect();
                assert_eq!(trace, sink.0);
            }
        }
    }
}

#[test]
fn string_bytes() {
    use toml_writer::{ToTomlKey, TomlKeyBuilder};
    use toml_writer_creusot::render::{Encoding::*, render};
    let mut corpus: Vec<_> = (0..=127u8).map(|x| char::from(x).to_string()).collect();
    for n in [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 254, 255, 256, 513] {
        for c in ["\"", "'", "\n", "α\n😄", "\u{7f}\0", "\\\t", "a"] {
            corpus.push(c.repeat(n));
        }
    }
    for a in ["a", "\n", "\0", "\\", "\"", "'", "猫"] {
        for b in 0..=127u8 {
            corpus.push(format!("{a}{}{a}", char::from(b)));
        }
    }
    for s in corpus {
        let b = TomlStringBuilder::new(&s);
        let input = s.as_bytes();
        let subset = input
            .iter()
            .all(|c| c.is_ascii_alphanumeric() || b"_-./ :".contains(c));
        let nl = s.contains('\n');
        assert_eq!(
            render(input, Basic, subset, nl),
            b.as_basic().to_toml_value().as_bytes()
        );
        assert_eq!(
            render(input, MultilineBasic, subset, nl),
            b.as_ml_basic().to_toml_value().as_bytes()
        );
        if let Some(l) = b.as_literal() {
            assert_eq!(
                render(input, Literal, subset, nl),
                l.to_toml_value().as_bytes()
            );
        }
        if let Some(l) = b.as_ml_literal() {
            assert_eq!(
                render(input, MultilineLiteral, subset, nl),
                l.to_toml_value().as_bytes()
            );
        }
        let k = TomlKeyBuilder::new(&s);
        assert_eq!(
            render(input, Basic, false, false),
            k.as_basic().to_toml_key().as_bytes()
        );
        if let Some(l) = k.as_unquoted() {
            assert_eq!(
                render(input, Bare, false, false),
                l.to_toml_key().as_bytes()
            );
        }
    }
}

#[test]
fn integers() {
    use toml_writer::TomlIntegerFormat;
    use toml_writer_creusot::numbers::{IntegerFormat::*, emit_integer};
    let r = TomlIntegerFormat::new();
    for (actual, model) in [
        (r, Decimal),
        (r.as_hex_lower(), LowerHex),
        (r.as_hex_upper(), UpperHex),
        (r.as_octal(), Octal),
        (r.as_binary(), Binary),
    ] {
        for v in (-1024..=1024).chain([i32::MIN, i32::MAX, 65535, 65536, 1000000000]) {
            assert_eq!(
                emit_integer(v, model),
                actual.format(v).map(|x| x.to_toml_value().into_bytes())
            );
        }
    }
}

#[test]
fn floats() {
    use toml_writer_creusot::numbers::{FloatRequest::*, dispatch_f32, dispatch_f64};
    macro_rules! compare {
        ($f:ident, $dispatch:ident) => {
            for v in [
                $f::NAN,
                -$f::NAN,
                0.0,
                -0.0,
                $f::INFINITY,
                $f::NEG_INFINITY,
                1.0,
                -1.0,
                0.25,
                -0.75,
                $f::MIN_POSITIVE,
                $f::MAX,
                $f::from_bits(1),
            ] {
                let expected = match $dispatch(v) {
                    NegativeNan => "-nan".into(),
                    Nan => "nan".into(),
                    NegativeZero => "-0.0".into(),
                    Zero => "0.0".into(),
                    DisplayWithDotZero => format!("{v}.0"),
                    Display => format!("{v}"),
                };
                assert_eq!(v.to_toml_value(), expected);
            }
        };
    }
    compare!(f32, dispatch_f32);
    compare!(f64, dispatch_f64);
}
