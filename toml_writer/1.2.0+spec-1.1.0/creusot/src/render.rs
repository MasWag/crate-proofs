use creusot_std::prelude::*;

#[derive(core::clone::Clone, Copy)]
pub enum Encoding {
    Bare,
    Literal,
    Basic,
    MultilineLiteral,
    MultilineBasic,
}

#[logic(open(self))]
pub fn delimiter(encoding: Encoding) -> Seq<u8> {
    pearlite! {
        match encoding {
            Encoding::Bare => Seq::empty(),
            Encoding::Literal => seq![39u8],
            Encoding::Basic => seq![34u8],
            Encoding::MultilineLiteral => seq![39u8, 39u8, 39u8],
            Encoding::MultilineBasic => seq![34u8, 34u8, 34u8],
        }
    }
}

#[logic(open(self))]
pub fn escaped(encoding: Encoding) -> bool {
    match encoding { Encoding::Basic | Encoding::MultilineBasic => true, _ => false }
}

#[logic(open(self))]
pub fn multiline(encoding: Encoding) -> bool {
    match encoding { Encoding::MultilineLiteral | Encoding::MultilineBasic => true, _ => false }
}

#[logic(open(self))]
fn hexadecimal(n: Int) -> u8 {
    pearlite! {
        let digits = seq![48u8, 49u8, 50u8, 51u8, 52u8, 53u8, 54u8, 55u8,
                          56u8, 57u8, 65u8, 66u8, 67u8, 68u8, 69u8, 70u8];
        digits[n]
    }
}

#[logic(open(self))]
fn escape_pair(code: u8) -> Seq<u8> {
    pearlite! { seq![92u8, code] }
}

#[logic(open(self))]
fn emission(byte: u8, quotes: Int, multiline: bool) -> Seq<u8> {
    pearlite! {
        if byte@ == 34 && (!multiline || quotes == 2) { escape_pair(34u8) }
        else if byte@ == 8 { escape_pair(98u8) }
        else if byte@ == 9 { escape_pair(116u8) }
        else if byte@ == 10 {
            if multiline { Seq::singleton(byte) } else { escape_pair(110u8) }
        }
        else if byte@ == 12 { escape_pair(102u8) }
        else if byte@ == 13 { escape_pair(114u8) }
        else if byte@ == 92 { escape_pair(92u8) }
        else if byte@ <= 31 || byte@ == 127 {
            seq![92u8, 117u8, 48u8, 48u8,
                 hexadecimal(byte@.div_euclid(16)), hexadecimal(byte@.rem_euclid(16))]
        } else { Seq::singleton(byte) }
    }
}

#[logic(open(self))]
fn next_quotes(byte: u8, quotes: Int, multiline: bool) -> Int {
    pearlite! {
        if byte@ == 34 && multiline && quotes < 2 { quotes + 1 } else { 0 }
    }
}

#[logic(open(self))]
#[variant(count)]
fn quote_run(input: Seq<u8>, count: Int, multiline: bool) -> Int {
    pearlite! {
        if count <= 0 { 0 } else {
            next_quotes(input[count - 1], quote_run(input, count - 1, multiline), multiline)
        }
    }
}

#[logic(open(self))]
#[variant(count)]
fn escaped_prefix(input: Seq<u8>, count: Int, multiline: bool) -> Seq<u8> {
    pearlite! {
        if count <= 0 { Seq::empty() } else {
            escaped_prefix(input, count - 1, multiline).concat(
                emission(input[count - 1], quote_run(input, count - 1, multiline), multiline))
        }
    }
}

#[logic(open(self))]
fn prefix(encoding: Encoding, subset: bool, newline: bool) -> Seq<u8> {
    pearlite! {
        if !subset && newline && multiline(encoding) {
            delimiter(encoding).push_back(10u8)
        } else { delimiter(encoding) }
    }
}

#[ensures((^out)@ == out@.concat(delimiter(encoding)))]
fn push_delimiter(out: &mut Vec<u8>, encoding: Encoding) {
    match encoding {
        Encoding::Bare => {}
        Encoding::Literal => out.push(39),
        Encoding::Basic => out.push(34),
        Encoding::MultilineLiteral => {
            out.push(39);
            out.push(39);
            out.push(39);
        }
        Encoding::MultilineBasic => {
            out.push(34);
            out.push(34);
            out.push(34);
        }
    }
}

#[requires(n@ < 16)]
#[ensures(result == hexadecimal(n@))]
fn hex_digit(n: u8) -> u8 {
    if n < 10 { b'0' + n } else { b'A' + (n - 10) }
}

#[ensures((^out)@ == out@.concat(escape_pair(code)))]
fn push_escape(out: &mut Vec<u8>, code: u8) {
    out.push(b'\\');
    out.push(code);
}

#[ensures((^out)@ == out@.concat(seq![
    92u8, 117u8, 48u8, 48u8, hexadecimal(byte@.div_euclid(16)),
    hexadecimal(byte@.rem_euclid(16))
]))]
fn push_unicode(out: &mut Vec<u8>, byte: u8) {
    out.push(b'\\');
    out.push(b'u');
    out.push(b'0');
    out.push(b'0');
    out.push(hex_digit(byte / 16));
    out.push(hex_digit(byte % 16));
}

#[requires(quotes@ <= 2)]
#[ensures(result@ == next_quotes(byte, quotes@, multiline))]
#[ensures(result@ <= 2)]
#[ensures((^out)@ == out@.concat(emission(byte, quotes@, multiline)))]
fn push_byte(out: &mut Vec<u8>, byte: u8, quotes: u8, multiline: bool) -> u8 {
    match byte {
        b'"' if multiline && quotes < 2 => {
            out.push(byte);
            return quotes + 1;
        }
        b'"' => push_escape(out, b'"'),
        8 => push_escape(out, b'b'),
        9 => push_escape(out, b't'),
        10 if multiline => out.push(byte),
        10 => push_escape(out, b'n'),
        12 => push_escape(out, b'f'),
        13 => push_escape(out, b'r'),
        92 => push_escape(out, b'\\'),
        0..=31 | 127 => push_unicode(out, byte),
        _ => out.push(byte),
    }
    0
}

#[ensures(result@ == prefix(encoding, subset, newline).concat(
    if !subset && escaped(encoding) {
        escaped_prefix(decoded@, decoded@.len(), multiline(encoding))
    } else { decoded@ }
).concat(delimiter(encoding)))]
pub fn render(decoded: &[u8], encoding: Encoding, subset: bool, newline: bool) -> Vec<u8> {
    let mut out = Vec::new();
    let multiline = matches!(encoding, Encoding::MultilineLiteral | Encoding::MultilineBasic);
    let escaped = !subset && matches!(encoding, Encoding::Basic | Encoding::MultilineBasic);
    push_delimiter(&mut out, encoding);
    if !subset && newline && multiline {
        out.push(b'\n');
    }

    let mut cursor = 0;
    let mut quotes = 0;
    #[invariant(cursor@ <= decoded@.len())]
    #[invariant(quotes@ <= 2)]
    #[invariant(escaped ==> quotes@ == quote_run(decoded@, cursor@, multiline))]
    #[invariant(out@ == prefix(encoding, subset, newline).concat(
        if escaped { escaped_prefix(decoded@, cursor@, multiline) }
        else { decoded@.subsequence(0, cursor@) }
    ))]
    #[variant(decoded@.len() - cursor@)]
    while cursor < decoded.len() {
        let byte = decoded[cursor];
        if escaped {
            quotes = push_byte(&mut out, byte, quotes, multiline);
        } else {
            out.push(byte);
        }
        cursor += 1;
    }
    push_delimiter(&mut out, encoding);
    out
}
