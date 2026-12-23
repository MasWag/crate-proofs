//! Verification-only rewrite of the data-encoding 2.11.1 encode/decode chain.
//!
//! Not part of the release. Added by the `adapted` verification profile because
//! the unchanged Charon/Aeneas toolchain cannot translate the release bodies
//! (see `aeneas/profiles/adapted/specification.md`). Every function `f_a`
//! corresponds to the release function `f` in `src/lib.rs`, with only these
//! systematic substitutions:
//!
//! S1. Static dispatch values become runtime values. The release passes
//!     zero-sized marker types (`B: Static<usize>`, `M: Static<bool>`,
//!     `P: Static<Option<u8>>` or `Static<bool>`, `W`, `I`) whose `val()` is a
//!     constant chosen by `dispatch!`. Here the constant is passed directly
//!     (`bit: usize`, `msb: bool`, ...), and `x.val()` is replaced by `x`. The
//!     `dispatch!` panic for a bit width outside 1..=6 is kept by
//!     `dispatch_bit_a`.
//! S2. `chunk_unchecked`/`chunk_mut_unchecked` (raw-pointer slice
//!     reconstruction) become checked range indexing of the same elements.
//! S3. Iterator loops (`iter().enumerate()`, `iter_mut().enumerate()`,
//!     `iter_mut().skip(k)`, `iter().rev().take_while(p).count()`) and the
//!     `vectorize` closure driver become index loops over the same indices in
//!     the same order.
//! S4. `assert_eq!(Ok(n), r)` / `debug_assert_eq!(Ok(n), r)` on
//!     `Result<usize, DecodeError>` become `ok_eq_a(r, n)`, which is the
//!     derived `PartialEq` for that comparison.
//! S5. In `Encoding::decode_len` the tuple-valued `dispatch!` is computed by a
//!     separate function; in `Encoding::is_canonical` the table loop is moved
//!     into `canonical_tables_a` (both to avoid Aeneas internal errors).
//! S6. The private accessors `sym()`/`val()` convert a table half with
//!     `try_into().unwrap()` (which cannot fail: the slice has 256 bytes). The
//!     adapted entry points use `sym_a()`/`val_a()`, which copy the same 256
//!     bytes into an array with `copy_from_slice` (the Aeneas model of
//!     `Result::unwrap` carries a `Debug` instance that depends on the library's
//!     `core::fmt::Formatter` axiom).
//! S7. In `decode_pad_mut` the one `Result::unwrap()` (on `decode_base_len`, whose `Err`
//!     case panics) is written as the equivalent `match` with `panic!()`, for the
//!     same reason as S6.

#![allow(missing_docs, unreachable_pub, clippy::all)]

use super::*;

fn dispatch_bit_a(bit: usize) -> usize {
    match bit {
        1 | 2 | 3 | 4 | 5 | 6 => bit,
        _ => panic!(),
    }
}

fn ok_eq_a(r: Result<usize, DecodeError>, n: usize) -> bool {
    match r {
        Ok(m) => m == n,
        Err(_) => false,
    }
}

fn chunk_a<T>(x: &[T], n: usize, i: usize) -> &[T] {
    &x[n * i .. n * i + n]
}

fn chunk_mut_a<T>(x: &mut [T], n: usize, i: usize) -> &mut [T] {
    &mut x[n * i .. n * i + n]
}

fn encode_len_a(bit: usize, len: usize) -> usize {
    div_ceil(8 * len, bit)
}

fn encode_block_a(bit: usize, msb: bool, symbols: &[u8; 256], input: &[u8], output: &mut [u8]) {
    debug_assert!(input.len() <= enc(bit));
    debug_assert_eq!(output.len(), encode_len_a(bit, input.len()));
    let mut x = 0u64;
    for i in 0 .. input.len() {
        x |= u64::from(input[i]) << (8 * order(msb, enc(bit), i));
    }
    for i in 0 .. output.len() {
        let y = x >> (bit * order(msb, dec(bit), i));
        output[i] = symbols[(y & 0xff) as usize];
    }
}

fn encode_mut_a(bit: usize, msb: bool, symbols: &[u8; 256], input: &[u8], output: &mut [u8]) {
    debug_assert_eq!(output.len(), encode_len_a(bit, input.len()));
    let enc = enc(bit);
    let dec = dec(bit);
    let n = input.len() / enc;
    for i in 0 .. n {
        let input = chunk_a(input, enc, i);
        let output = chunk_mut_a(output, dec, i);
        encode_block_a(bit, msb, symbols, input, output);
    }
    encode_block_a(bit, msb, symbols, &input[enc * n ..], &mut output[dec * n ..]);
}

fn decode_block_a(
    bit: usize, msb: bool, values: &[u8; 256], input: &[u8], output: &mut [u8],
) -> Result<(), usize> {
    debug_assert!(output.len() <= enc(bit));
    debug_assert_eq!(input.len(), encode_len_a(bit, output.len()));
    let mut x = 0u64;
    for j in 0 .. input.len() {
        let y = values[input[j] as usize];
        check!(j, y < 1 << bit);
        x |= u64::from(y) << (bit * order(msb, dec(bit), j));
    }
    for j in 0 .. output.len() {
        output[j] = ((x >> (8 * order(msb, enc(bit), j))) & 0xff) as u8;
    }
    Ok(())
}

fn decode_mut_a(
    bit: usize, msb: bool, values: &[u8; 256], input: &[u8], output: &mut [u8],
) -> Result<(), usize> {
    debug_assert_eq!(input.len(), encode_len_a(bit, output.len()));
    let enc = enc(bit);
    let dec = dec(bit);
    let n = input.len() / dec;
    for i in 0 .. n {
        let input = chunk_a(input, dec, i);
        let output = chunk_mut_a(output, enc, i);
        decode_block_a(bit, msb, values, input, output).map_err(|e| dec * i + e)?;
    }
    decode_block_a(bit, msb, values, &input[dec * n ..], &mut output[enc * n ..])
        .map_err(|e| dec * n + e)
}

fn check_trail_a(
    bit: usize, msb: bool, ctb: bool, values: &[u8; 256], input: &[u8],
) -> Result<(), ()> {
    if 8 % bit == 0 || !ctb {
        return Ok(());
    }
    let trail = bit * input.len() % 8;
    if trail == 0 {
        return Ok(());
    }
    let mut mask = (1 << trail) - 1;
    if !msb {
        mask <<= bit - trail;
    }
    check!((), values[input[input.len() - 1] as usize] & mask == 0);
    Ok(())
}

fn check_pad_a(bit: usize, values: &[u8; 256], input: &[u8]) -> Result<usize, usize> {
    debug_assert_eq!(input.len(), dec(bit));
    let mut count = 0;
    while count < input.len() && values[input[input.len() - 1 - count] as usize] == PADDING {
        count += 1;
    }
    let len = input.len() - count;
    check!(len, len > 0 && bit * len % 8 < bit);
    Ok(len)
}

fn encode_base_len_a(bit: usize, len: usize) -> usize {
    encode_len_a(bit, len)
}

fn encode_base_a(bit: usize, msb: bool, symbols: &[u8; 256], input: &[u8], output: &mut [u8]) {
    debug_assert_eq!(output.len(), encode_base_len_a(bit, input.len()));
    encode_mut_a(bit, msb, symbols, input, output);
}

fn encode_pad_len_a(bit: usize, pad: Option<u8>, len: usize) -> usize {
    match pad {
        None => encode_base_len_a(bit, len),
        Some(_) => div_ceil(len, enc(bit)) * dec(bit),
    }
}

fn encode_pad_a(
    bit: usize, msb: bool, symbols: &[u8; 256], spad: Option<u8>, input: &[u8], output: &mut [u8],
) {
    let pad = match spad {
        None => return encode_base_a(bit, msb, symbols, input, output),
        Some(pad) => pad,
    };
    debug_assert_eq!(output.len(), encode_pad_len_a(bit, spad, input.len()));
    let olen = encode_base_len_a(bit, input.len());
    encode_base_a(bit, msb, symbols, input, &mut output[.. olen]);
    for i in olen .. output.len() {
        output[i] = pad;
    }
}

fn encode_wrap_len_a(bit: usize, pad: Option<u8>, wrap: Option<(usize, &[u8])>, ilen: usize) -> usize {
    let olen = encode_pad_len_a(bit, pad, ilen);
    match wrap {
        None => olen,
        Some((col, end)) => olen + end.len() * div_ceil(olen, col),
    }
}

fn encode_wrap_mut_a(
    bit: usize, msb: bool, symbols: &[u8; 256], pad: Option<u8>, wrap: Option<(usize, &[u8])>,
    input: &[u8], output: &mut [u8],
) {
    let (col, end) = match wrap {
        None => return encode_pad_a(bit, msb, symbols, pad, input, output),
        Some((col, end)) => (col, end),
    };
    debug_assert_eq!(output.len(), encode_wrap_len_a(bit, pad, wrap, input.len()));
    debug_assert_eq!(col % dec(bit), 0);
    let col = col / dec(bit);
    let enc = col * enc(bit);
    let dec = col * dec(bit) + end.len();
    let olen = dec - end.len();
    let n = input.len() / enc;
    for i in 0 .. n {
        let input = chunk_a(input, enc, i);
        let output = chunk_mut_a(output, dec, i);
        encode_base_a(bit, msb, symbols, input, &mut output[.. olen]);
        output[olen ..].copy_from_slice(end);
    }
    if input.len() > enc * n {
        let olen = dec * n + encode_pad_len_a(bit, pad, input.len() - enc * n);
        encode_pad_a(bit, msb, symbols, pad, &input[enc * n ..], &mut output[dec * n .. olen]);
        output[olen ..].copy_from_slice(end);
    }
}

fn decode_wrap_len_a(bit: usize, pad: bool, len: usize) -> (usize, usize) {
    if pad {
        (floor(len, dec(bit)), len / dec(bit) * enc(bit))
    } else {
        let trail = bit * len % 8;
        (len - trail / bit, bit * len / 8)
    }
}

fn decode_pad_len_a(bit: usize, pad: bool, len: usize) -> Result<usize, DecodeError> {
    let (ilen, olen) = decode_wrap_len_a(bit, pad, len);
    check!(DecodeError { position: ilen, kind: DecodeKind::Length }, ilen == len);
    Ok(olen)
}

fn decode_base_len_a(bit: usize, len: usize) -> Result<usize, DecodeError> {
    decode_pad_len_a(bit, false, len)
}

fn decode_base_mut_a(
    bit: usize, msb: bool, ctb: bool, values: &[u8; 256], input: &[u8], output: &mut [u8],
) -> Result<usize, DecodePartial> {
    debug_assert!(ok_eq_a(decode_base_len_a(bit, input.len()), output.len()));
    let fail = |pos, kind| DecodePartial {
        read: pos / dec(bit) * dec(bit),
        written: pos / dec(bit) * enc(bit),
        error: DecodeError { position: pos, kind },
    };
    decode_mut_a(bit, msb, values, input, output).map_err(|pos| fail(pos, DecodeKind::Symbol))?;
    check_trail_a(bit, msb, ctb, values, input)
        .map_err(|()| fail(input.len() - 1, DecodeKind::Trailing))?;
    Ok(output.len())
}

fn decode_pad_mut_a(
    bit: usize, msb: bool, ctb: bool, values: &[u8; 256], pad: bool, input: &[u8],
    output: &mut [u8],
) -> Result<usize, DecodePartial> {
    if !pad {
        return decode_base_mut_a(bit, msb, ctb, values, input, output);
    }
    debug_assert!(ok_eq_a(decode_pad_len_a(bit, pad, input.len()), output.len()));
    let enc = enc(bit);
    let dec = dec(bit);
    let mut inpos = 0;
    let mut outpos = 0;
    let mut outend = output.len();
    while inpos < input.len() {
        match decode_base_mut_a(
            bit,
            msb,
            ctb,
            values,
            &input[inpos ..],
            &mut output[outpos .. outend],
        ) {
            Ok(written) => {
                if cfg!(debug_assertions) {
                    inpos = input.len();
                }
                outpos += written;
                break;
            }
            Err(partial) => {
                inpos += partial.read;
                outpos += partial.written;
            }
        }
        let inlen =
            check_pad_a(bit, values, &input[inpos .. inpos + dec]).map_err(|pos| DecodePartial {
                read: inpos,
                written: outpos,
                error: DecodeError { position: inpos + pos, kind: DecodeKind::Padding },
            })?;
        // S7: `.unwrap()` written as the equivalent match (see header).
        let outlen = match decode_base_len_a(bit, inlen) {
            Ok(n) => n,
            Err(_) => panic!(),
        };
        let written = decode_base_mut_a(
            bit,
            msb,
            ctb,
            values,
            &input[inpos .. inpos + inlen],
            &mut output[outpos .. outpos + outlen],
        )
        .map_err(|partial| {
            debug_assert_eq!(partial.read, 0);
            debug_assert_eq!(partial.written, 0);
            DecodePartial {
                read: inpos,
                written: outpos,
                error: DecodeError {
                    position: inpos + partial.error.position,
                    kind: partial.error.kind,
                },
            }
        })?;
        debug_assert_eq!(written, outlen);
        inpos += dec;
        outpos += outlen;
        outend -= enc - outlen;
    }
    debug_assert_eq!(inpos, input.len());
    debug_assert_eq!(outpos, outend);
    Ok(outend)
}

fn decode_wrap_block_a(
    bit: usize, msb: bool, ctb: bool, values: &[u8; 256], pad: bool, input: &[u8],
    output: &mut [u8],
) -> Result<(usize, usize), DecodeError> {
    let dec = dec(bit);
    let mut buf = [0u8; 8];
    let mut shift = [0usize; 8];
    let mut bufpos = 0;
    let mut inpos = 0;
    while bufpos < dec {
        inpos = skip_ignore(values, input, inpos);
        if inpos == input.len() {
            break;
        }
        shift[bufpos] = inpos;
        buf[bufpos] = input[inpos];
        bufpos += 1;
        inpos += 1;
    }
    let olen = decode_pad_len_a(bit, pad, bufpos).map_err(|mut e| {
        e.position = shift[e.position];
        e
    })?;
    let written = decode_pad_mut_a(bit, msb, ctb, values, pad, &buf[.. bufpos], &mut output[.. olen])
        .map_err(|partial| {
            debug_assert_eq!(partial.read, 0);
            debug_assert_eq!(partial.written, 0);
            DecodeError { position: shift[partial.error.position], kind: partial.error.kind }
        })?;
    Ok((inpos, written))
}

#[allow(clippy::too_many_arguments)]
fn decode_wrap_mut_a(
    bit: usize, msb: bool, ctb: bool, values: &[u8; 256], pad: bool, has_ignore: bool,
    input: &[u8], output: &mut [u8],
) -> Result<usize, DecodePartial> {
    if !has_ignore {
        return decode_pad_mut_a(bit, msb, ctb, values, pad, input, output);
    }
    debug_assert_eq!(output.len(), decode_wrap_len_a(bit, pad, input.len()).1);
    let mut inpos = 0;
    let mut outpos = 0;
    while inpos < input.len() {
        let (inlen, outlen) = decode_wrap_len_a(bit, pad, input.len() - inpos);
        match decode_pad_mut_a(
            bit,
            msb,
            ctb,
            values,
            pad,
            &input[inpos .. inpos + inlen],
            &mut output[outpos .. outpos + outlen],
        ) {
            Ok(written) => {
                inpos += inlen;
                outpos += written;
                break;
            }
            Err(partial) => {
                inpos += partial.read;
                outpos += partial.written;
            }
        }
        let (ipos, opos) =
            decode_wrap_block_a(bit, msb, ctb, values, pad, &input[inpos ..], &mut output[outpos ..])
                .map_err(|mut error| {
                    error.position += inpos;
                    DecodePartial { read: inpos, written: outpos, error }
                })?;
        inpos += ipos;
        outpos += opos;
    }
    let inpos = skip_ignore(values, input, inpos);
    if inpos == input.len() {
        Ok(outpos)
    } else {
        Err(DecodePartial {
            read: inpos,
            written: outpos,
            error: DecodeError { position: inpos, kind: DecodeKind::Length },
        })
    }
}

fn canonical_tables_a(bit: usize, sym: &[u8; 256], val: &[u8; 256]) -> bool {
    for i in 0 .. 256 {
        if val[i] == INVALID {
            continue;
        }
        if val[i] >= 1 << bit {
            return false;
        }
        if sym[val[i] as usize] as usize != i {
            return false;
        }
    }
    true
}

impl Encoding {
    fn sym_a(&self) -> [u8; 256] {
        let mut a = [0u8; 256];
        a.copy_from_slice(&self.0[0 .. 256]);
        a
    }

    fn val_a(&self) -> [u8; 256] {
        let mut a = [0u8; 256];
        a.copy_from_slice(&self.0[256 .. 512]);
        a
    }

    /// Adapted `Encoding::interpret_byte` (release lib.rs:1654), S6 only.
    #[doc(hidden)]
    pub fn interpret_byte_adapted(&self, byte: u8) -> Character {
        match self.val_a()[byte as usize] {
            INVALID => Character::Invalid,
            IGNORE => Character::Ignored,
            PADDING => Character::Padding,
            value => Character::Symbol { value: value as usize },
        }
    }

    /// Adapted `Encoding::encode_len` (release lib.rs:1327).
    #[doc(hidden)]
    pub fn encode_len_adapted(&self, len: usize) -> usize {
        assert!(len <= usize::MAX / 512);
        let bit = dispatch_bit_a(self.bit());
        let pad = self.pad();
        let wrap = self.wrap();
        encode_wrap_len_a(bit, pad, wrap, len)
    }

    /// Adapted `Encoding::encode_mut` (release lib.rs:1371).
    #[doc(hidden)]
    pub fn encode_mut_adapted(&self, input: &[u8], output: &mut [u8]) {
        assert_eq!(output.len(), self.encode_len_adapted(input.len()));
        let bit = dispatch_bit_a(self.bit());
        let msb = self.msb();
        let pad = self.pad();
        let wrap = self.wrap();
        encode_wrap_mut_a(bit, msb, &self.sym_a(), pad, wrap, input, output)
    }

    /// Adapted `Encoding::decode_len` (release lib.rs:1546).
    #[doc(hidden)]
    pub fn decode_len_adapted(&self, len: usize) -> Result<usize, DecodeError> {
        assert!(len <= usize::MAX / 8);
        let (ilen, olen) = self.decode_len_dispatch_a(len);
        check!(
            DecodeError { position: ilen, kind: DecodeKind::Length },
            self.has_ignore() || len == ilen
        );
        Ok(olen)
    }

    fn decode_len_dispatch_a(&self, len: usize) -> (usize, usize) {
        let bit = dispatch_bit_a(self.bit());
        let pad = self.pad().is_some();
        decode_wrap_len_a(bit, pad, len)
    }

    /// Adapted `Encoding::decode_mut` (release lib.rs:1598).
    #[doc(hidden)]
    pub fn decode_mut_adapted(&self, input: &[u8], output: &mut [u8]) -> Result<usize, DecodePartial> {
        assert!(ok_eq_a(self.decode_len_adapted(input.len()), output.len()));
        let bit = dispatch_bit_a(self.bit());
        let msb = self.msb();
        let pad = self.pad().is_some();
        let has_ignore = self.has_ignore();
        decode_wrap_mut_a(bit, msb, self.ctb(), &self.val_a(), pad, has_ignore, input, output)
    }

    /// Adapted `Encoding::is_canonical` (release lib.rs:1672).
    #[doc(hidden)]
    pub fn is_canonical_adapted(&self) -> bool {
        if !self.ctb() {
            return false;
        }
        canonical_tables_a(self.bit(), &self.sym_a(), &self.val_a())
    }
}
