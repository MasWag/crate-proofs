//! Minimal, flexible command-line parser
//!
//! As opposed to a declarative parser, this processes arguments as a stream of tokens.  As lexing
//! a command-line is not context-free, we rely on the caller to decide how to interpret the
//! arguments.
//!
//! # Examples
//!
//! ```rust
//! use std::path::PathBuf;
//! use std::ffi::OsStr;
//!
//! type BoxedError = Box<dyn std::error::Error + Send + Sync>;
//!
//! #[derive(Debug)]
//! struct Args {
//!     paths: Vec<PathBuf>,
//!     color: Color,
//!     verbosity: usize,
//! }
//!
//! #[derive(Debug)]
//! enum Color {
//!     Always,
//!     Auto,
//!     Never,
//! }
//!
//! impl Color {
//!     fn parse(s: Option<&OsStr>) -> Result<Self, BoxedError> {
//!         let s = s.map(|s| s.to_str().ok_or(s));
//!         match s {
//!             Some(Ok("always")) | Some(Ok("")) | None => {
//!                 Ok(Color::Always)
//!             }
//!             Some(Ok("auto")) => {
//!                 Ok(Color::Auto)
//!             }
//!             Some(Ok("never")) => {
//!                 Ok(Color::Never)
//!             }
//!             Some(invalid) => {
//!                 Err(format!("Invalid value for `--color`, {invalid:?}").into())
//!             }
//!         }
//!     }
//! }
//!
//! fn parse_args(
//!     raw: impl IntoIterator<Item=impl Into<std::ffi::OsString>>
//! ) -> Result<Args, BoxedError> {
//!     let mut args = Args {
//!         paths: Vec::new(),
//!         color: Color::Auto,
//!         verbosity: 0,
//!     };
//!
//!     let raw = clap_lex::RawArgs::new(raw);
//!     let mut cursor = raw.cursor();
//!     raw.next(&mut cursor);  // Skip the bin
//!     while let Some(arg) = raw.next(&mut cursor) {
//!         if arg.is_escape() {
//!             args.paths.extend(raw.remaining(&mut cursor).map(PathBuf::from));
//!         } else if arg.is_stdio() {
//!             args.paths.push(PathBuf::from("-"));
//!         } else if let Some((long, value)) = arg.to_long() {
//!             match long {
//!                 Ok("verbose") => {
//!                     if let Some(value) = value {
//!                         return Err(format!("`--verbose` does not take a value, got `{value:?}`").into());
//!                     }
//!                     args.verbosity += 1;
//!                 }
//!                 Ok("color") => {
//!                     args.color = Color::parse(value)?;
//!                 }
//!                 _ => {
//!                     return Err(
//!                         format!("Unexpected flag: --{}", arg.display()).into()
//!                     );
//!                 }
//!             }
//!         } else if let Some(mut shorts) = arg.to_short() {
//!             while let Some(short) = shorts.next_flag() {
//!                 match short {
//!                     Ok('v') => {
//!                         args.verbosity += 1;
//!                     }
//!                     Ok('c') => {
//!                         let value = shorts.next_value_os();
//!                         args.color = Color::parse(value)?;
//!                     }
//!                     Ok(c) => {
//!                         return Err(format!("Unexpected flag: -{c}").into());
//!                     }
//!                     Err(e) => {
//!                         return Err(format!("Unexpected flag: -{}", e.to_string_lossy()).into());
//!                     }
//!                 }
//!             }
//!         } else {
//!             args.paths.push(PathBuf::from(arg.to_value_os().to_owned()));
//!         }
//!     }
//!
//!     Ok(args)
//! }
//!
//! let args = parse_args(["bin", "--hello", "world"]);
//! println!("{args:?}");
//! ```

#![cfg_attr(docsrs, feature(doc_cfg))]
#![warn(missing_docs)]
#![warn(clippy::print_stderr)]
#![warn(clippy::print_stdout)]

mod ext;
mod flags_model;
#[cfg(creusot)]
mod os_model;

#[cfg(creusot)]
use creusot_std::prelude::{Int, IteratorSpec, Seq, logic};
#[cfg(creusot)]
use creusot_std::std::iter::MapExt;
#[cfg(creusot)]
use os_model::{decoded_value, encoded, encoded_owned};
use creusot_std::prelude::{check, ensures, proof_assert, requires};

use std::ffi::OsStr;
use std::ffi::OsString;

pub use std::io::SeekFrom;

pub use ext::OsStrExt;

/// Command-line arguments
#[cfg_attr(not(creusot), derive(Default, Clone, Debug, PartialEq, Eq))]
pub struct RawArgs {
    items: Vec<OsString>,
}

impl RawArgs {
    #[cfg(creusot)]
    #[logic(open(self), inline)]
    fn item_at(&self, index: Int) -> Option<Seq<u8>> {
        pearlite! {
            if 0 <= index && index < self.items@.len() {
                Some(encoded_owned(&self.items@[index]))
            } else {
                None
            }
        }
    }

    //// Create an argument list to parse
    ///
    /// <div class="warning">
    ///
    /// **NOTE:** The argument returned will be the current binary.
    ///
    /// </div>
    ///
    /// # Example
    ///
    /// ```rust,no_run
    /// # use std::path::PathBuf;
    /// let raw = clap_lex::RawArgs::from_args();
    /// let mut cursor = raw.cursor();
    /// let _bin = raw.next_os(&mut cursor);
    ///
    /// let mut paths = raw.remaining(&mut cursor).map(PathBuf::from).collect::<Vec<_>>();
    /// println!("{paths:?}");
    /// ```
    #[cfg(not(creusot))]
    pub fn from_args() -> Self {
        Self::new(std::env::args_os())
    }

    //// Create an argument list to parse
    ///
    /// # Example
    ///
    /// ```rust,no_run
    /// # use std::path::PathBuf;
    /// let raw = clap_lex::RawArgs::new(["bin", "foo.txt"]);
    /// let mut cursor = raw.cursor();
    /// let _bin = raw.next_os(&mut cursor);
    ///
    /// let mut paths = raw.remaining(&mut cursor).map(PathBuf::from).collect::<Vec<_>>();
    /// println!("{paths:?}");
    /// ```
    #[cfg(not(creusot))]
    pub fn new(iter: impl IntoIterator<Item = impl Into<OsString>>) -> Self {
        let iter = iter.into_iter();
        Self::from(iter)
    }

    /// Create a cursor for walking the arguments
    ///
    /// # Example
    ///
    /// ```rust,no_run
    /// # use std::path::PathBuf;
    /// let raw = clap_lex::RawArgs::new(["bin", "foo.txt"]);
    /// let mut cursor = raw.cursor();
    /// let _bin = raw.next_os(&mut cursor);
    ///
    /// let mut paths = raw.remaining(&mut cursor).map(PathBuf::from).collect::<Vec<_>>();
    /// println!("{paths:?}");
    /// ```
    #[ensures(result.cursor@ == 0)]
    pub fn cursor(&self) -> ArgCursor {
        ArgCursor::new()
    }

    /// Advance the cursor, returning the next [`ParsedArg`]
    #[ensures((^cursor).cursor@ == (cursor.cursor@ + 1).min(usize::MAX@))]
    #[ensures(match result { Some(p) => Some(encoded(p.inner)), None => None } == self.item_at(cursor.cursor@))]
    pub fn next<'s>(&'s self, cursor: &mut ArgCursor) -> Option<ParsedArg<'s>> {
        self.next_os(cursor).map(ParsedArg::new)
    }

    /// Advance the cursor, returning a raw argument value.
    #[ensures((^cursor).cursor@ == (cursor.cursor@ + 1).min(usize::MAX@))]
    #[ensures(match result { Some(os) => Some(encoded(os)), None => None } == self.item_at(cursor.cursor@))]
    pub fn next_os<'s>(&'s self, cursor: &mut ArgCursor) -> Option<&'s OsStr> {
        let next = self.items.get(cursor.cursor).map(|s| s.as_os_str());
        cursor.cursor = cursor.cursor.saturating_add(1);
        next
    }

    /// Return the next [`ParsedArg`]
    #[ensures(match result { Some(p) => Some(encoded(p.inner)), None => None } == self.item_at(cursor.cursor@))]
    pub fn peek<'s>(&'s self, cursor: &ArgCursor) -> Option<ParsedArg<'s>> {
        self.peek_os(cursor).map(ParsedArg::new)
    }

    /// Return a raw argument value.
    #[ensures(match result { Some(os) => Some(encoded(os)), None => None } == self.item_at(cursor.cursor@))]
    pub fn peek_os<'s>(&'s self, cursor: &ArgCursor) -> Option<&'s OsStr> {
        self.items.get(cursor.cursor).map(|s| s.as_os_str())
    }

    /// Return all remaining raw arguments, advancing the cursor to the end
    ///
    /// # Example
    ///
    /// ```rust,no_run
    /// # use std::path::PathBuf;
    /// let raw = clap_lex::RawArgs::new(["bin", "foo.txt"]);
    /// let mut cursor = raw.cursor();
    /// let _bin = raw.next_os(&mut cursor);
    ///
    /// let mut paths = raw.remaining(&mut cursor).map(PathBuf::from).collect::<Vec<_>>();
    /// println!("{paths:?}");
    /// ```
    #[requires(cursor.cursor@ <= self.items@.len())]
    pub fn remaining<'s>(&'s self, cursor: &mut ArgCursor) -> impl Iterator<Item = &'s OsStr> {
        let remaining = self.items[cursor.cursor..].iter().map(OsString::as_os_str);
        proof_assert! {
            remaining.iter()@@ == self.items@.subsequence(cursor.cursor@, self.items@.len())
        };
        proof_assert! {
            let suffix = self.items@.subsequence(cursor.cursor@, self.items@.len());
            forall<items: Seq<&OsStr>, exhausted: &mut _>
                remaining.produces(items, *exhausted) && exhausted.completed() ==>
                items.len() == suffix.len() &&
                (forall<i: Int> 0 <= i && i < items.len() ==>
                    encoded(items[i]) == encoded_owned(&suffix[i]))
        };
        cursor.cursor = self.items.len();
        proof_assert!(cursor.cursor@ == self.items@.len());
        remaining
    }

    /// Adjust the cursor's position
    #[cfg_attr(creusot, creusot::no_translate)]
    pub fn seek(&self, cursor: &mut ArgCursor, pos: SeekFrom) {
        let pos = match pos {
            SeekFrom::Start(pos) => pos,
            SeekFrom::End(pos) => (self.items.len() as i64).saturating_add(pos).max(0) as u64,
            SeekFrom::Current(pos) => (cursor.cursor as i64).saturating_add(pos).max(0) as u64,
        };
        let pos = (pos as usize).min(self.items.len());
        cursor.cursor = pos;
    }

    /// Inject arguments before the [`RawArgs::next`]
    #[cfg(not(creusot))]
    pub fn insert(
        &mut self,
        cursor: &ArgCursor,
        insert_items: impl IntoIterator<Item = impl Into<OsString>>,
    ) {
        self.items.splice(
            cursor.cursor..cursor.cursor,
            insert_items.into_iter().map(Into::into),
        );
    }

    /// Any remaining args?
    #[ensures(result == (cursor.cursor@ >= self.items@.len()))]
    pub fn is_end(&self, cursor: &ArgCursor) -> bool {
        self.peek_os(cursor).is_none()
    }
}

#[cfg(not(creusot))]
impl<I, T> From<I> for RawArgs
where
    I: Iterator<Item = T>,
    T: Into<OsString>,
{
    fn from(val: I) -> Self {
        Self {
            items: val.map(|x| x.into()).collect(),
        }
    }
}

/// Position within [`RawArgs`]
#[cfg_attr(not(creusot), derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord))]
pub struct ArgCursor {
    cursor: usize,
}

impl ArgCursor {
    #[ensures(result.cursor@ == 0)]
    fn new() -> Self {
        Self { cursor: 0 }
    }
}

/// Command-line Argument
#[cfg_attr(not(creusot), derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash))]
pub struct ParsedArg<'s> {
    inner: &'s OsStr,
}

impl<'s> ParsedArg<'s> {
    #[ensures(result.inner == inner)]
    fn new(inner: &'s OsStr) -> Self {
        Self { inner }
    }

    /// Argument is length of 0
    #[ensures(result == (encoded(self.inner).len() == 0))]
    pub fn is_empty(&self) -> bool {
        self.inner.is_empty()
    }

    /// Does the argument look like a stdio argument (`-`)
    #[check(terminates)]
    #[ensures(result == (encoded(self.inner).len() == 1 && encoded(self.inner)[0]@ == 45))]
    pub fn is_stdio(&self) -> bool {
        let bytes = self.inner.as_encoded_bytes();
        bytes.len() == 1 && bytes[0] == b'-'
    }

    /// Does the argument look like an argument escape (`--`)
    #[check(terminates)]
    #[ensures(result == (encoded(self.inner).len() == 2 && encoded(self.inner)[0]@ == 45 && encoded(self.inner)[1]@ == 45))]
    pub fn is_escape(&self) -> bool {
        let bytes = self.inner.as_encoded_bytes();
        bytes.len() == 2 && bytes[0] == b'-' && bytes[1] == b'-'
    }

    /// Does the argument look like a negative number?
    ///
    /// This won't parse the number in full but attempts to see if this looks
    /// like something along the lines of `-3`, `-0.3`, or `-33.03`
    #[check(terminates)]
    #[ensures({
        let bytes = encoded(self.inner);
        result == (bytes.len() > 0 && bytes[0]@ == 45
            && number(bytes.subsequence(1, bytes.len())))
    })]
    pub fn is_negative_number(&self) -> bool {
        let bytes = self.inner.as_encoded_bytes();
        !bytes.is_empty() && bytes[0] == b'-' && is_number_bytes(&bytes[1..])
    }

    /// Treat as a long-flag
    #[check(terminates)]
    #[ensures({
        let bytes = encoded(self.inner);
        let long = bytes.len() > 2 && bytes[0]@ == 45 && bytes[1]@ == 45;
        match result {
            None => !long,
            Some((name, value)) => {
                let tail = bytes.subsequence(2, bytes.len());
                let equal_sign = Seq::singleton(61u8);
                let name_bytes = match name {
                    Ok(text) => text@.to_bytes(),
                    Err(os) => encoded(os),
                };
                long && decoded_value(name, name_bytes) && match value {
                    Some(os) => ext::split_match(tail, equal_sign, name_bytes, encoded(os)),
                    None => !ext::has_match(tail, equal_sign) && name_bytes == tail,
                }
            }
        }
    })]
    pub fn to_long(&self) -> Option<(Result<&'s str, &'s OsStr>, Option<&'s OsStr>)> {
        let raw = self.inner;
        let Some(remainder) = raw.strip_prefix(ascii_pattern(&[b'-', b'-'])) else {
            return None;
        };
        if remainder.is_empty() {
            debug_assert!(self.is_escape());
            return None;
        }

        let delimiter = ascii_pattern(&[b'=']);
        proof_assert!(delimiter@.to_bytes().len() == 1 && delimiter@.to_bytes()[0] == 61u8);
        proof_assert!(Seq::singleton(61u8).len() == 1 && Seq::singleton(61u8)[0] == 61u8);
        proof_assert! {
            let needle = delimiter@.to_bytes();
            let equals = Seq::singleton(61u8);
            forall<i: Int> 0 <= i && i < needle.len() ==> needle[i] == equals[i]
        };
        proof_assert!(delimiter@.to_bytes().ext_eq(Seq::singleton(61u8)));
        let (flag, value) = if let Some((p0, p1)) = remainder.split_once(delimiter) {
            (p0, Some(p1))
        } else {
            (remainder, None)
        };
        let flag = flag.to_str().ok_or(flag);
        Some((flag, value))
    }

    /// Can treat as a long-flag
    #[check(terminates)]
    #[ensures({
        let bytes = encoded(self.inner);
        result == (bytes.len() > 2 && bytes[0]@ == 45 && bytes[1]@ == 45)
    })]
    pub fn is_long(&self) -> bool {
        self.inner.starts_with(ascii_pattern(&[b'-', b'-'])) && !self.is_escape()
    }

    /// Treat as a short-flag
    #[check(terminates)]
    #[ensures({
        let bytes = encoded(self.inner);
        let short = bytes.len() > 1 && bytes[0]@ == 45 && bytes[1]@ != 45;
        match result {
            None => !short,
            Some(flags) => short && encoded(flags.inner) == bytes.subsequence(1, bytes.len()) &&
                longest_partition(encoded(flags.inner), flags.flags(), flags.suffix()),
        }
    })]
    pub fn to_short(&self) -> Option<ShortFlags<'s>> {
        let hyphen = ascii_pattern(&[b'-']);
        if let Some(remainder_os) = self.inner.strip_prefix(hyphen) {
            if remainder_os.starts_with(hyphen) {
                None
            } else if remainder_os.is_empty() {
                debug_assert!(self.is_stdio());
                None
            } else {
                Some(ShortFlags::new(remainder_os))
            }
        } else {
            None
        }
    }

    /// Can treat as a short-flag
    #[check(terminates)]
    #[ensures({
        let bytes = encoded(self.inner);
        result == (bytes.len() > 1 && bytes[0]@ == 45 && bytes[1]@ != 45)
    })]
    pub fn is_short(&self) -> bool {
        self.inner.starts_with(ascii_pattern(&[b'-']))
            && !self.is_stdio()
            && !self.inner.starts_with(ascii_pattern(&[b'-', b'-']))
    }

    /// Treat as a value
    ///
    /// <div class="warning">
    ///
    /// **NOTE:** May return a flag or an escape.
    ///
    /// </div>
    #[ensures(result == self.inner)]
    pub fn to_value_os(&self) -> &'s OsStr {
        self.inner
    }

    /// Treat as a value
    ///
    /// <div class="warning">
    ///
    /// **NOTE:** May return a flag or an escape.
    ///
    /// </div>
    #[check(terminates)]
    #[ensures(decoded_value(result, encoded(self.inner)))]
    pub fn to_value(&self) -> Result<&'s str, &'s OsStr> {
        self.inner.to_str().ok_or(self.inner)
    }

    /// Safely print an argument that may contain non-UTF8 content
    ///
    /// This may perform lossy conversion, depending on the platform. If you would like an implementation which escapes the path please use Debug instead.
    #[cfg_attr(creusot, creusot::no_translate)]
    pub fn display(&self) -> impl std::fmt::Display + 's {
        self.inner.to_string_lossy()
    }
}

#[check(terminates)]
#[requires(forall<i: Int> 0 <= i && i < bytes@.len() ==> bytes@[i]@ <= 127)]
#[ensures(result@.to_bytes() == bytes@)]
fn ascii_pattern(bytes: &[u8]) -> &str {
    std::str::from_utf8(bytes).unwrap()
}

use crate::flags_model::next_char_index;
#[cfg(creusot)]
use crate::flags_model::{
    consumed, drop_one_more, exponent, extend_number_prefix, extract_partition,
    flag_step, initial_pending, iterator_step, longest_partition, number, number_byte, number_digits,
    number_prefix, partition_bytes, suffix_bytes, transfer_scalar, utf8_empty, valid_up_to,
    valid_utf8,
};
#[cfg(creusot)]
use creusot_std::prelude::{Invariant, inv, invariant, snapshot, variant};

/// Walk through short flags within a [`ParsedArg`]
#[derive(core::clone::Clone, Debug)]
pub struct ShortFlags<'s> {
    inner: &'s OsStr,
    utf8_prefix: std::str::CharIndices<'s>,
    invalid_suffix: Option<&'s OsStr>,
}

impl<'s> ShortFlags<'s> {
    #[check(terminates)]
    #[ensures(result.inner == inner)]
    #[ensures(longest_partition(encoded(inner), result.flags(), result.suffix()))]
    fn new(inner: &'s OsStr) -> Self {
        let (utf8_prefix, invalid_suffix) = split_nonutf8_once(inner);
        proof_assert! {
            initial_pending(encoded(inner), utf8_prefix@, invalid_suffix);
            utf8_empty();
            utf8_prefix@.to_bytes().concat(suffix_bytes(invalid_suffix)).concat_empty();
            true
        };
        let utf8_prefix = utf8_prefix.char_indices();
        Self {
            inner,
            utf8_prefix,
            invalid_suffix,
        }
    }

    /// Move the iterator forward by `n` short flags
    #[ensures(match result {
        Ok(()) => n@ <= self.flags().len() &&
            (^self).flags() == self.flags().subsequence(n@, self.flags().len()) &&
            (^self).suffix() == self.suffix(),
        Err(count) => n@ > self.flags().len() && count@ == self.flags().len() &&
            (^self).flags().len() == 0 && (^self).suffix() == None,
    })]
    pub fn advance_by(&mut self, n: usize) -> Result<(), usize> {
        #[cfg(creusot)]
        let initial = snapshot! { *self };
        #[invariant(iter.start@ == (*produced).len() && iter.end == n)]
        #[invariant((*produced).len() <= n@ && (*produced).len() <= initial.flags().len())]
        #[invariant(self.flags() == initial.flags().subsequence((*produced).len(), initial.flags().len()))]
        #[invariant(self.suffix() == initial.suffix())]
        for i in 0..n {
            proof_assert!(i@ + 1 == (*produced).len());
            self.next().ok_or(i)?.map_err(|_| i)?;
            proof_assert!(drop_one_more(initial.flags(), i@); true);
        }
        Ok(())
    }

    /// No short flags left
    #[check(terminates)]
    #[ensures(result == (self.suffix() == None && self.flags().len() == 0))]
    pub fn is_empty(&self) -> bool {
        self.invalid_suffix.is_none() && self.utf8_prefix.as_str().is_empty()
    }

    /// Does the short flag look like a number
    ///
    /// Ideally call this before doing any iterator
    #[check(terminates)]
    #[ensures(result == (self.suffix() == None && number(self.flags().to_bytes())))]
    pub fn is_negative_number(&self) -> bool {
        self.invalid_suffix.is_none() && is_number(self.utf8_prefix.as_str())
    }

    /// Advance the iterator, returning the next short flag on success
    ///
    /// On error, returns the invalid-UTF8 value
    #[check(terminates)]
    #[ensures(flag_step(*self, ^self, result))]
    pub fn next_flag(&mut self) -> Option<Result<char, &'s OsStr>> {
        #[cfg(creusot)]
        let before = snapshot! { *self };
        if let Some((_, flag)) = next_char_index(&mut self.utf8_prefix) {
            proof_assert! {
                transfer_scalar(consumed(&before.utf8_prefix), before.flags());
                let a = consumed(&before.utf8_prefix).to_bytes();
                let b = before.flags().to_bytes();
                let c = consumed(&self.utf8_prefix).to_bytes();
                let d = self.flags().to_bytes();
                let s = suffix_bytes(self.suffix());
                a.concat_assoc(b, s);
                c.concat_assoc(d, s);
                true
            };
            return Some(Ok(flag));
        }

        if let Some(suffix) = self.invalid_suffix {
            self.invalid_suffix = None;
            return Some(Err(suffix));
        }

        None
    }

    /// Advance the iterator, returning everything left as a value
    #[check(terminates)]
    #[ensures((^self).inner == self.inner && (^self).flags().len() == 0 && (^self).suffix() == None)]
    #[ensures(match result {
        None => self.flags().len() == 0 && self.suffix() == None && *self == ^self,
        Some(value) => (self.flags().len() > 0 || self.suffix() != None) && encoded(value) == self.pending(),
    })]
    pub fn next_value_os(&mut self) -> Option<&'s OsStr> {
        #[cfg(creusot)]
        let before = snapshot! { *self };
        if let Some((index, _)) = next_char_index(&mut self.utf8_prefix) {
            #[cfg(creusot)]
            let consumed = snapshot! { consumed(&before.utf8_prefix).to_bytes() };
            proof_assert!(before.flags().len() > 0 && index@ == consumed.len());
            proof_assert!(inv(*before) && before.invariant());
            proof_assert!(encoded(before.inner) == consumed.concat(before.pending()));
            proof_assert! {
                extract_partition(encoded(before.inner), *consumed, before.pending(), index@);
                valid_utf8(*consumed)
            };
            self.utf8_prefix = <&str as core::default::Default>::default().char_indices();
            proof_assert!(self.flags().len() == 0);
            self.invalid_suffix = None;
            // SAFETY: `char_indices` ensures `index` is at a valid UTF-8 boundary
            let remainder = unsafe { ext::split_at(self.inner, index).1 };
            proof_assert!(encoded(remainder) == before.pending());
            return Some(remainder);
        }

        if let Some(suffix) = self.invalid_suffix {
            self.invalid_suffix = None;
            return Some(suffix);
        }

        None
    }
}

impl<'s> Iterator for ShortFlags<'s> {
    type Item = Result<char, &'s OsStr>;

    #[check(terminates)]
    #[ensures(flag_step(*self, ^self, result))]
    #[ensures(match result {
        None => self.completed(),
        Some(item) => (*self).produces(Seq::singleton(item), ^self),
    })]
    fn next(&mut self) -> Option<Self::Item> {
        #[cfg(creusot)]
        let before = snapshot! { *self };
        let item = self.next_flag();
        proof_assert! {
            match item {
                Some(value) => { iterator_step(*before, *self, value); true },
                None => true,
            }
        };
        item
    }
}

#[check(terminates)]
#[ensures(longest_partition(encoded(b), result.0@, result.1))]
fn split_nonutf8_once(b: &OsStr) -> (&str, Option<&OsStr>) {
    match b.try_str() {
        Ok(s) => (s, None),
        Err(err) => {
            // SAFETY: `err.valid_up_to()`, which came from str::from_utf8(), is guaranteed
            // to be a valid UTF8 boundary
            let (valid, after_valid) = unsafe { ext::split_at(b, err.valid_up_to()) };
            let valid = valid.try_str().unwrap();
            proof_assert!(partition_bytes(encoded(b), valid_up_to(err)); true);
            (valid, Some(after_valid))
        }
    }
}

#[check(terminates)]
#[ensures(result == number(arg@.to_bytes()))]
fn is_number(arg: &str) -> bool {
    is_number_bytes(arg.as_bytes())
}

#[check(terminates)]
#[ensures(result == number(bytes@))]
fn is_number_bytes(bytes: &[u8]) -> bool {
    // Return true if this looks like an integer or a float where it's all
    // digits plus an optional single dot after some digits.
    //
    // For floats allow forms such as `1.`, `1.2`, `1.2e10`, etc.
    let mut seen_dot = false;
    let mut position_of_e: Option<usize> = None;
    let mut i = 0;
    #[invariant(i@ <= bytes@.len() && number_prefix(bytes@, i@))]
    #[invariant(seen_dot == (exists<j: Int> 0 <= j && j < i@ && bytes@[j]@ == 46))]
    #[invariant(match position_of_e {
        None => forall<j: Int> 0 <= j && j < i@ ==> !exponent(bytes@[j]),
        Some(pos) => pos@ < i@ && exponent(bytes@[pos@]) &&
            forall<j: Int> 0 <= j && j < i@ && exponent(bytes@[j]) ==> j == pos@,
    })]
    #[variant(bytes@.len() - i@)]
    while i < bytes.len() {
        match bytes[i] {
            // Digits are always valid
            b'0'..=b'9' => {}

            // Allow a `.`, but only one, only if it comes before an
            // optional exponent, and only if it's not the first character.
            b'.' if !seen_dot && position_of_e.is_none() && i > 0 => {
                proof_assert!(number_digits(bytes@, i@); true);
                seen_dot = true;
            }

            // Allow an exponent `e`/`E` but only at most one after the first
            // character.
            b'e' | b'E' if position_of_e.is_none() && i > 0 => {
                proof_assert!(number_byte(bytes@, i@));
                position_of_e = Some(i);
            }

            _ => {
                proof_assert!(!number_byte(bytes@, i@));
                return false;
            },
        }
        proof_assert!(extend_number_prefix(bytes@, i@); true);
        i += 1;
    }

    // Disallow `-1e` which isn't a valid float since it doesn't actually have
    // an exponent.
    match position_of_e {
        Some(i) => i != bytes.len() - 1,
        None => true,
    }
}


#[doc = include_str!("../README.md")]
#[cfg(doctest)]
pub struct ReadmeDoctests;
