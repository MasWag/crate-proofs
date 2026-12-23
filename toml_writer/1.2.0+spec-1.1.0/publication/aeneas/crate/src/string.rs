/// Describes how a TOML string (key or value) should be formatted.
///
/// # Example
///
/// ```rust
/// # #[cfg(feature = "alloc")] {
/// # use toml_writer::ToTomlValue as _;
/// let string = "Hello
/// world!
/// ";
/// let string = toml_writer::TomlStringBuilder::new(string).as_default();
/// let string = string.to_toml_value();
/// assert_eq!(string, r#""""
/// Hello
/// world!
/// """"#);
/// # }
/// ```
#[derive(Copy, Clone, Debug)]
pub struct TomlStringBuilder<'s> {
    decoded: &'s str,
    metrics: ValueMetrics,
}

impl<'s> TomlStringBuilder<'s> {
    pub fn new(decoded: &'s str) -> Self {
        Self {
            decoded,
            metrics: ValueMetrics::calculate(decoded),
        }
    }

    pub fn as_default(&self) -> TomlString<'s> {
        if let Some(value) = self.as_basic_pretty() {
            value
        } else if let Some(value) = self.as_literal() {
            value
        } else if let Some(value) = self.as_ml_basic_pretty() {
            value
        } else if let Some(value) = self.as_ml_literal() {
            value
        } else if self.metrics.newline {
            self.as_ml_basic()
        } else {
            self.as_basic()
        }
    }

    pub fn as_literal(&self) -> Option<TomlString<'s>> {
        if self.metrics.escape_codes
            || 0 < self.metrics.max_seq_single_quotes
            || self.metrics.newline
        {
            None
        } else {
            Some(TomlString {
                decoded: self.decoded,
                encoding: Encoding::LiteralString,
                subset: self.metrics.subset,
                newline: self.metrics.newline,
            })
        }
    }

    pub fn as_ml_literal(&self) -> Option<TomlString<'s>> {
        if self.metrics.escape_codes || 2 < self.metrics.max_seq_single_quotes {
            None
        } else {
            Some(TomlString {
                decoded: self.decoded,
                encoding: Encoding::MlLiteralString,
                subset: self.metrics.subset,
                newline: self.metrics.newline,
            })
        }
    }

    pub fn as_basic_pretty(&self) -> Option<TomlString<'s>> {
        if self.metrics.escape_codes
            || self.metrics.escape
            || 0 < self.metrics.max_seq_double_quotes
            || self.metrics.newline
        {
            None
        } else {
            Some(self.as_basic())
        }
    }

    pub fn as_ml_basic_pretty(&self) -> Option<TomlString<'s>> {
        if self.metrics.escape_codes
            || self.metrics.escape
            || 2 < self.metrics.max_seq_double_quotes
        {
            None
        } else {
            Some(self.as_ml_basic())
        }
    }

    pub fn as_basic(&self) -> TomlString<'s> {
        TomlString {
            decoded: self.decoded,
            encoding: Encoding::BasicString,
            subset: self.metrics.subset,
            newline: self.metrics.newline,
        }
    }

    pub fn as_ml_basic(&self) -> TomlString<'s> {
        TomlString {
            decoded: self.decoded,
            encoding: Encoding::MlBasicString,
            subset: self.metrics.subset,
            newline: self.metrics.newline,
        }
    }
}

#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct TomlString<'s> {
    decoded: &'s str,
    encoding: Encoding,
    subset: bool,
    newline: bool,
}

impl crate::WriteTomlValue for TomlString<'_> {
    fn write_toml_value<W: crate::TomlWrite + ?Sized>(&self, writer: &mut W) -> core::fmt::Result {
        write_toml_value(
            self.decoded,
            Some(self.encoding),
            self.subset,
            self.newline,
            writer,
        )
    }
}

#[derive(Copy, Clone, Debug)]
pub struct TomlKeyBuilder<'s> {
    decoded: &'s str,
    metrics: KeyMetrics,
}

impl<'s> TomlKeyBuilder<'s> {
    pub fn new(decoded: &'s str) -> Self {
        Self {
            decoded,
            metrics: KeyMetrics::calculate(decoded),
        }
    }

    pub fn as_default(&self) -> TomlKey<'s> {
        if let Some(value) = self.as_unquoted() {
            value
        } else if let Some(value) = self.as_basic_pretty() {
            value
        } else if let Some(value) = self.as_literal() {
            value
        } else {
            self.as_basic()
        }
    }

    pub fn as_unquoted(&self) -> Option<TomlKey<'s>> {
        if self.metrics.unquoted {
            Some(TomlKey {
                decoded: self.decoded,
                encoding: None,
            })
        } else {
            None
        }
    }

    pub fn as_literal(&self) -> Option<TomlKey<'s>> {
        if self.metrics.escape_codes || self.metrics.single_quotes {
            None
        } else {
            Some(TomlKey {
                decoded: self.decoded,
                encoding: Some(Encoding::LiteralString),
            })
        }
    }

    pub fn as_basic_pretty(&self) -> Option<TomlKey<'s>> {
        if self.metrics.escape_codes || self.metrics.escape || self.metrics.double_quotes {
            None
        } else {
            Some(self.as_basic())
        }
    }

    pub fn as_basic(&self) -> TomlKey<'s> {
        TomlKey {
            decoded: self.decoded,
            encoding: Some(Encoding::BasicString),
        }
    }
}

#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub struct TomlKey<'s> {
    decoded: &'s str,
    encoding: Option<Encoding>,
}

impl crate::WriteTomlKey for TomlKey<'_> {
    fn write_toml_key<W: crate::TomlWrite + ?Sized>(&self, writer: &mut W) -> core::fmt::Result {
        let subset = false;
        let newline = false;
        write_toml_value(self.decoded, self.encoding, subset, newline, writer)
    }
}

#[derive(Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[repr(u8)]
#[allow(clippy::enum_variant_names)]
enum Encoding {
    LiteralString,
    BasicString,
    MlLiteralString,
    MlBasicString,
}

impl Encoding {}

fn write_toml_value<W: crate::TomlWrite + ?Sized>(
    decoded: &str,
    encoding: Option<Encoding>,
    subset: bool,
    newline: bool,
    writer: &mut W,
) -> core::fmt::Result {
    let delimiter = match encoding {
        Some(Encoding::LiteralString) => "'",
        Some(Encoding::BasicString) => "\"",
        Some(Encoding::MlLiteralString) => "'''",
        Some(Encoding::MlBasicString) => "\"\"\"",
        None => "",
    };

    if subset {
        writer.write_str(delimiter)?;
        writer.write_str(decoded)?;
        writer.write_str(delimiter)?;
    } else {
        let escaped = match encoding {
            Some(Encoding::LiteralString) | Some(Encoding::MlLiteralString) => false,
            Some(Encoding::BasicString) | Some(Encoding::MlBasicString) => true,
            None => false,
        };
        let is_ml = match encoding {
            Some(Encoding::LiteralString) | Some(Encoding::BasicString) => false,
            Some(Encoding::MlLiteralString) | Some(Encoding::MlBasicString) => true,
            None => false,
        };
        let newline_prefix = newline && is_ml;

        writer.write_str(delimiter)?;
        if newline_prefix {
            writer.newline()?;
        }
        if escaped {
            let mut stream = decoded;
            while !stream.is_empty() {
                let (unescaped_end, escape) = scan_escaped_chunk(stream.as_bytes(), is_ml);
                let escaped_bytes = short_escape(escape);
                let escaped = escaped_bytes
                    .as_ref()
                    .map(|bytes| core::str::from_utf8(bytes).expect("short TOML escapes are ASCII"));
                let unescaped = &stream[0..unescaped_end];
                let escaped_str = escaped.unwrap_or("");
                let end = unescaped_end + if escaped.is_some() { 1 } else { 0 };
                stream = &stream[end..];
                writer.write_str(unescaped)?;
                writer.write_str(escaped_str)?;
                if escaped.is_none() && !stream.is_empty() {
                    let b = stream.as_bytes().first().unwrap();
                    write!(writer, "\\u{:04X}", *b as u32)?;
                    stream = &stream[1..];
                }
            }
        } else {
            writer.write_str(decoded)?;
        }
        writer.write_str(delimiter)?;
    }

    Ok(())
}

#[derive(Copy, Clone, PartialEq)]
enum Escape {
    None,
    Quote,
    Backspace,
    Tab,
    Newline,
    FormFeed,
    CarriageReturn,
    Backslash,
    Unicode,
}

fn short_escape(escape: Escape) -> Option<[u8; 2]> {
    match escape {
        Escape::Quote => Some([b'\\', b'"']),
        Escape::Backspace => Some([b'\\', b'b']),
        Escape::Tab => Some([b'\\', b't']),
        Escape::Newline => Some([b'\\', b'n']),
        Escape::FormFeed => Some([b'\\', b'f']),
        Escape::CarriageReturn => Some([b'\\', b'r']),
        Escape::Backslash => Some([b'\\', b'\\']),
        Escape::Unicode | Escape::None => None,
    }
}

fn escape_byte(byte: u8, is_ml: bool, quote_run: u8) -> Escape {
    match byte {
        b'"' => {
            if !is_ml || quote_run > 2 { Escape::Quote } else { Escape::None }
        }
        0x08 => Escape::Backspace,
        0x09 => Escape::Tab,
        0x0a => {
            if is_ml { Escape::None } else { Escape::Newline }
        }
        0x0c => Escape::FormFeed,
        0x0d => Escape::CarriageReturn,
        0x5c => Escape::Backslash,
        c if c <= 0x1f || c == 0x7f => Escape::Unicode,
        _ => Escape::None,
    }
}

fn scan_escaped_chunk(bytes: &[u8], is_ml: bool) -> (usize, Escape) {
    let mut index = 0;
    let mut quote_run = 0;
    let mut escape = Escape::None;
    while index < bytes.len() {
        let byte = bytes[index];
        quote_run = next_run(quote_run, byte == b'"');
        let current = escape_byte(byte, is_ml, quote_run);
        if let Escape::None = current {
            index += 1;
        } else {
            escape = current;
            break;
        }
    }
    (index, escape)
}

#[derive(Copy, Clone, Debug)]
struct ValueMetrics {
    // Subset of all string types
    subset: bool,
    max_seq_single_quotes: u8,
    max_seq_double_quotes: u8,
    escape_codes: bool,
    escape: bool,
    newline: bool,
}

impl ValueMetrics {
    fn calculate(s: &str) -> Self {
        Self::calculate_bytes(s.as_bytes())
    }

    fn calculate_bytes(bytes: &[u8]) -> Self {
        let mut metrics = Self {
            subset: true,
            max_seq_single_quotes: 0,
            max_seq_double_quotes: 0,
            escape_codes: false,
            escape: false,
            newline: false,
        };
        let mut prev_single_quotes = 0;
        let mut prev_double_quotes = 0;
        let mut index = 0;
        while index < bytes.len() {
            let byte = bytes[index];
            prev_single_quotes = next_run(prev_single_quotes, byte == b'\'');
            prev_double_quotes = next_run(prev_double_quotes, byte == b'"');
            metrics.max_seq_single_quotes = max_byte(metrics.max_seq_single_quotes, prev_single_quotes);
            metrics.max_seq_double_quotes = max_byte(metrics.max_seq_double_quotes, prev_double_quotes);
            metrics.subset = metrics.subset & subset_byte(byte);
            metrics.escape_codes = metrics.escape_codes | (key_control(byte) & (byte != b'\n'));
            metrics.escape = metrics.escape | (byte == b'\\');
            metrics.newline = metrics.newline | (byte == b'\n');
            index += 1;
        }
        metrics
    }
}

fn next_run(prev: u8, same: bool) -> u8 {
    if !same {
        0
    } else if prev == 255 {
        255
    } else {
        prev + 1
    }
}

fn max_byte(a: u8, b: u8) -> u8 {
    if a < b { b } else { a }
}

fn subset_byte(byte: u8) -> bool {
    is_bare_key_byte(byte) | (byte == b'.') | (byte == b'/') | (byte == b' ') | (byte == b':')
}

fn key_control(byte: u8) -> bool {
    ((byte <= 0x1f) | (byte == 0x7f)) & (byte != b'\t')
}

#[derive(Copy, Clone, Debug)]
struct KeyMetrics {
    unquoted: bool,
    single_quotes: bool,
    double_quotes: bool,
    escape_codes: bool,
    escape: bool,
}

impl KeyMetrics {
    fn calculate(s: &str) -> Self {
        Self::calculate_bytes(s.as_bytes())
    }

    fn calculate_bytes(bytes: &[u8]) -> Self {
        let mut metrics = Self {
            unquoted: bytes.len() != 0,
            single_quotes: false,
            double_quotes: false,
            escape_codes: false,
            escape: false,
        };
        let mut index = 0;
        while index < bytes.len() {
            let byte = bytes[index];
            metrics.unquoted = metrics.unquoted & is_bare_key_byte(byte);
            metrics.single_quotes = metrics.single_quotes | (byte == b'\'');
            metrics.double_quotes = metrics.double_quotes | (byte == b'"');
            metrics.escape_codes = metrics.escape_codes | key_control(byte);
            metrics.escape = metrics.escape | (byte == b'\\');
            index += 1;
        }
        metrics
    }
}

fn is_bare_key_byte(byte: u8) -> bool {
    ((b'A' <= byte) & (byte <= b'Z'))
        | ((b'a' <= byte) & (byte <= b'z'))
        | ((b'0' <= byte) & (byte <= b'9'))
        | (byte == b'-')
        | (byte == b'_')
}
