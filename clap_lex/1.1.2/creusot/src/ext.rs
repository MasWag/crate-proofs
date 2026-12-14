#[cfg(creusot)]
use crate::flags_model::{utf8_result, valid_utf8};
#[cfg(creusot)]
use crate::os_model::encoded;
#[cfg(creusot)]
use creusot_std::logic::{Mapping, such_that};
use creusot_std::prelude::*;
use std::ffi::OsStr;

// The Unix platform's OsStr stores its contents as raw bytes.
#[cfg(unix)]
extern_spec! {
    impl OsStr {
        #[check(ghost)]
        #[ensures(encoded(result) == bytes@)]
        unsafe fn from_encoded_bytes_unchecked(bytes: &[u8]) -> &OsStr;
    }
}

extern_spec! {
    impl str {
        #[check(ghost)]
        #[ensures(result@ == self@.to_bytes())]
        fn as_bytes(&self) -> &[u8];
    }
}

#[logic(open)]
pub fn matches_at(haystack: Seq<u8>, needle: Seq<u8>, start: Int) -> bool {
    pearlite! {
        0 <= start && start + needle.len() <= haystack.len() &&
        (forall<i: Int> 0 <= i && i < needle.len() ==> haystack[start + i] == needle[i])
    }
}

#[logic(open)]
pub fn first_match(haystack: Seq<u8>, needle: Seq<u8>, start: Int) -> bool {
    pearlite! {
        matches_at(haystack, needle, start) &&
        (forall<i: Int> 0 <= i && i < start ==> !matches_at(haystack, needle, i))
    }
}

#[logic(open)]
pub fn has_match(haystack: Seq<u8>, needle: Seq<u8>) -> bool {
    pearlite! { exists<i: Int> matches_at(haystack, needle, i) }
}

#[ensures(result == matches_at(haystack@, needle@, start@))]
#[check(terminates)]
fn bytes_match_at(haystack: &[u8], needle: &[u8], start: usize) -> bool {
    if start > haystack.len() || needle.len() > haystack.len() - start {
        return false;
    }

    let mut offset = 0;
    #[invariant(offset@ <= needle@.len())]
    #[invariant(forall<i: Int> 0 <= i && i < offset@ ==> haystack@[start@ + i] == needle@[i])]
    #[variant(needle@.len() - offset@)]
    while offset < needle.len() {
        if haystack[start + offset] != needle[offset] {
            return false;
        }
        offset += 1;
    }
    true
}

#[logic(open)]
pub fn split_match(haystack: Seq<u8>, needle: Seq<u8>, first: Seq<u8>, second: Seq<u8>) -> bool {
    pearlite! {
        first_match(haystack, needle, first.len()) &&
        first == haystack.subsequence(0, first.len()) &&
        second == haystack.subsequence(first.len() + needle.len(), haystack.len())
    }
}

/// String-like methods for [`OsStr`]
pub trait OsStrExt: private::Sealed {
    /// Converts to a string slice.
    ///
    /// The `Utf8Error` is guaranteed to have a valid UTF8 boundary
    /// in its `valid_up_to()`
    #[check(terminates)]
    #[ensures(utf8_result(result, encoded(self.os_str())))]
    fn try_str(&self) -> Result<&str, std::str::Utf8Error>;
    /// Returns `true` if the given pattern matches a sub-slice of
    /// this string slice.
    ///
    /// Returns `false` if it does not.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use clap_lex::OsStrExt as _;
    /// let bananas = std::ffi::OsStr::new("bananas");
    ///
    /// assert!(bananas.contains("nana"));
    /// assert!(!bananas.contains("apples"));
    /// ```
    #[check(terminates)]
    #[ensures(result == has_match(encoded(self.os_str()), needle@.to_bytes()))]
    fn contains(&self, needle: &str) -> bool;
    /// Returns the byte index of the first character of this string slice that
    /// matches the pattern.
    ///
    /// Returns [`None`] if the pattern doesn't match.
    ///
    /// # Examples
    ///
    /// ```rust
    /// use clap_lex::OsStrExt as _;
    /// let s = std::ffi::OsStr::new("Löwe 老虎 Léopard Gepardi");
    ///
    /// assert_eq!(s.find("L"), Some(0));
    /// assert_eq!(s.find("é"), Some(14));
    /// assert_eq!(s.find("par"), Some(17));
    /// ```
    ///
    /// Not finding the pattern:
    ///
    /// ```rust
    /// use clap_lex::OsStrExt as _;
    /// let s = std::ffi::OsStr::new("Löwe 老虎 Léopard");
    ///
    /// assert_eq!(s.find("1"), None);
    /// ```
    #[check(terminates)]
    #[ensures(match result {
        Some(start) => first_match(encoded(self.os_str()), needle@.to_bytes(), start@)
            && start@ + needle@.to_bytes().len() <= usize::MAX@,
        None => !has_match(encoded(self.os_str()), needle@.to_bytes()),
    })]
    fn find(&self, needle: &str) -> Option<usize>;
    /// Returns a string slice with the prefix removed.
    ///
    /// If the string starts with the pattern `prefix`, returns substring after the prefix, wrapped
    /// in `Some`.
    ///
    /// If the string does not start with `prefix`, returns `None`.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::ffi::OsStr;
    /// use clap_lex::OsStrExt as _;
    /// assert_eq!(OsStr::new("foo:bar").strip_prefix("foo:"), Some(OsStr::new("bar")));
    /// assert_eq!(OsStr::new("foo:bar").strip_prefix("bar"), None);
    /// assert_eq!(OsStr::new("foofoo").strip_prefix("foo"), Some(OsStr::new("foo")));
    /// ```
    #[check(terminates)]
    #[ensures(match result {
        Some(suffix) => matches_at(encoded(self.os_str()), prefix@.to_bytes(), 0)
            && encoded(suffix) == encoded(self.os_str()).subsequence(prefix@.to_bytes().len(), encoded(self.os_str()).len()),
        None => !matches_at(encoded(self.os_str()), prefix@.to_bytes(), 0),
    })]
    fn strip_prefix(&self, prefix: &str) -> Option<&OsStr>;
    /// Returns `true` if the given pattern matches a prefix of this
    /// string slice.
    ///
    /// Returns `false` if it does not.
    ///
    /// # Examples
    ///
    /// ```
    /// use clap_lex::OsStrExt as _;
    /// let bananas = std::ffi::OsStr::new("bananas");
    ///
    /// assert!(bananas.starts_with("bana"));
    /// assert!(!bananas.starts_with("nana"));
    /// ```
    #[check(terminates)]
    #[ensures(result == matches_at(encoded(self.os_str()), prefix@.to_bytes(), 0))]
    fn starts_with(&self, prefix: &str) -> bool;
    /// An iterator over substrings of this string slice, separated by
    /// characters matched by a pattern.
    ///
    /// # Examples
    ///
    /// Simple patterns:
    ///
    /// ```
    /// use std::ffi::OsStr;
    /// use clap_lex::OsStrExt as _;
    /// let v: Vec<_> = OsStr::new("Mary had a little lamb").split(" ").collect();
    /// assert_eq!(v, [OsStr::new("Mary"), OsStr::new("had"), OsStr::new("a"), OsStr::new("little"), OsStr::new("lamb")]);
    ///
    /// let v: Vec<_> = OsStr::new("").split("X").collect();
    /// assert_eq!(v, [OsStr::new("")]);
    ///
    /// let v: Vec<_> = OsStr::new("lionXXtigerXleopard").split("X").collect();
    /// assert_eq!(v, [OsStr::new("lion"), OsStr::new(""), OsStr::new("tiger"), OsStr::new("leopard")]);
    ///
    /// let v: Vec<_> = OsStr::new("lion::tiger::leopard").split("::").collect();
    /// assert_eq!(v, [OsStr::new("lion"), OsStr::new("tiger"), OsStr::new("leopard")]);
    /// ```
    ///
    /// If a string contains multiple contiguous separators, you will end up
    /// with empty strings in the output:
    ///
    /// ```
    /// use std::ffi::OsStr;
    /// use clap_lex::OsStrExt as _;
    /// let x = OsStr::new("||||a||b|c");
    /// let d: Vec<_> = x.split("|").collect();
    ///
    /// assert_eq!(d, &[OsStr::new(""), OsStr::new(""), OsStr::new(""), OsStr::new(""), OsStr::new("a"), OsStr::new(""), OsStr::new("b"), OsStr::new("c")]);
    /// ```
    ///
    /// Contiguous separators are separated by the empty string.
    ///
    /// ```
    /// use std::ffi::OsStr;
    /// use clap_lex::OsStrExt as _;
    /// let x = OsStr::new("(///)");
    /// let d: Vec<_> = x.split("/").collect();
    ///
    /// assert_eq!(d, &[OsStr::new("("), OsStr::new(""), OsStr::new(""), OsStr::new(")")]);
    /// ```
    ///
    /// Separators at the start or end of a string are neighbored
    /// by empty strings.
    ///
    /// ```
    /// use std::ffi::OsStr;
    /// use clap_lex::OsStrExt as _;
    /// let d: Vec<_> = OsStr::new("010").split("0").collect();
    /// assert_eq!(d, &[OsStr::new(""), OsStr::new("1"), OsStr::new("")]);
    /// ```
    ///
    /// When the empty string is used as a separator, it panics
    ///
    /// ```should_panic
    /// use std::ffi::OsStr;
    /// use clap_lex::OsStrExt as _;
    /// let f: Vec<_> = OsStr::new("rust").split("").collect();
    /// assert_eq!(f, &[OsStr::new(""), OsStr::new("r"), OsStr::new("u"), OsStr::new("s"), OsStr::new("t"), OsStr::new("")]);
    /// ```
    ///
    /// Contiguous separators can lead to possibly surprising behavior
    /// when whitespace is used as the separator. This code is correct:
    ///
    /// ```
    /// use std::ffi::OsStr;
    /// use clap_lex::OsStrExt as _;
    /// let x = OsStr::new("    a  b c");
    /// let d: Vec<_> = x.split(" ").collect();
    ///
    /// assert_eq!(d, &[OsStr::new(""), OsStr::new(""), OsStr::new(""), OsStr::new(""), OsStr::new("a"), OsStr::new(""), OsStr::new("b"), OsStr::new("c")]);
    /// ```
    ///
    /// It does _not_ give you:
    ///
    /// ```,ignore
    /// assert_eq!(d, &[OsStr::new("a"), OsStr::new("b"), OsStr::new("c")]);
    /// ```
    ///
    /// Use [`split_whitespace`] for this behavior.
    ///
    /// [`split_whitespace`]: str::split_whitespace
    #[check(terminates)]
    #[requires(needle@.to_bytes().len() > 0)]
    #[ensures(result.pending() == Some(self.os_str()))]
    #[ensures(result.delimiter() == needle)]
    fn split<'s, 'n>(&'s self, needle: &'n str) -> Split<'s, 'n>;
    /// Splits the string on the first occurrence of the specified delimiter and
    /// returns prefix before delimiter and suffix after delimiter.
    ///
    /// # Examples
    ///
    /// ```
    /// use std::ffi::OsStr;
    /// use clap_lex::OsStrExt as _;
    /// assert_eq!(OsStr::new("cfg").split_once("="), None);
    /// assert_eq!(OsStr::new("cfg=").split_once("="), Some((OsStr::new("cfg"), OsStr::new(""))));
    /// assert_eq!(OsStr::new("cfg=foo").split_once("="), Some((OsStr::new("cfg"), OsStr::new("foo"))));
    /// assert_eq!(OsStr::new("cfg=foo=bar").split_once("="), Some((OsStr::new("cfg"), OsStr::new("foo=bar"))));
    /// ```
    #[check(terminates)]
    #[ensures(match result {
        Some((first, second)) => split_match(encoded(self.os_str()), needle@.to_bytes(), encoded(first), encoded(second)),
        None => !has_match(encoded(self.os_str()), needle@.to_bytes()),
    })]
    fn split_once(&self, needle: &'_ str) -> Option<(&OsStr, &OsStr)>;
}

impl OsStrExt for OsStr {
    #[check(terminates)]
    #[ensures(utf8_result(result, encoded(self)))]
    fn try_str(&self) -> Result<&str, std::str::Utf8Error> {
        let bytes = self.as_encoded_bytes();
        std::str::from_utf8(bytes)
    }

    #[check(terminates)]
    #[ensures(result == has_match(encoded(self), needle@.to_bytes()))]
    fn contains(&self, needle: &str) -> bool {
        self.find(needle).is_some()
    }

    #[check(terminates)]
    #[ensures(match result {
        Some(start) => first_match(encoded(self), needle@.to_bytes(), start@)
            && start@ + needle@.to_bytes().len() <= usize::MAX@,
        None => !has_match(encoded(self), needle@.to_bytes()),
    })]
    fn find(&self, needle: &str) -> Option<usize> {
        let bytes = self.as_encoded_bytes();
        let Some(last) = self.len().checked_sub(needle.len()) else {
            return None;
        };
        let mut start = 0;
        #[invariant(start@ <= last@)]
        #[invariant(forall<i: Int> 0 <= i && i < start@ ==>
            !matches_at(bytes@, needle@.to_bytes(), i))]
        #[variant(last@ - start@)]
        loop {
            if bytes_match_at(bytes, needle.as_bytes(), start) {
                return Some(start);
            }
            if start == last {
                return None;
            }
            start += 1;
        }
    }

    #[check(terminates)]
    #[ensures(match result {
        Some(suffix) => matches_at(encoded(self), prefix@.to_bytes(), 0)
            && encoded(suffix) == encoded(self).subsequence(prefix@.to_bytes().len(), encoded(self).len()),
        None => !matches_at(encoded(self), prefix@.to_bytes(), 0),
    })]
    fn strip_prefix(&self, prefix: &str) -> Option<&OsStr> {
        let bytes = self.as_encoded_bytes();
        if !bytes_match_at(bytes, prefix.as_bytes(), 0) {
            return None;
        }
        let suffix = &bytes[prefix.len()..];
        // The matched prefix is a UTF-8 string.
        Some(unsafe { Self::from_encoded_bytes_unchecked(suffix) })
    }

    #[check(terminates)]
    #[ensures(result == matches_at(encoded(self), prefix@.to_bytes(), 0))]
    fn starts_with(&self, prefix: &str) -> bool {
        let bytes = self.as_encoded_bytes();
        bytes_match_at(bytes, prefix.as_bytes(), 0)
    }

    #[check(terminates)]
    #[requires(needle@.to_bytes().len() > 0)]
    #[ensures(result.pending() == Some(self))]
    #[ensures(result.delimiter() == needle)]
    fn split<'s, 'n>(&'s self, needle: &'n str) -> Split<'s, 'n> {
        assert!(!needle.as_bytes().is_empty());
        Split {
            haystack: Some(self),
            needle,
        }
    }

    #[check(terminates)]
    #[ensures(match result {
        Some((first, second)) => split_match(encoded(self), needle@.to_bytes(), encoded(first), encoded(second)),
        None => !has_match(encoded(self), needle@.to_bytes()),
    })]
    fn split_once(&self, needle: &'_ str) -> Option<(&OsStr, &OsStr)> {
        let Some(start) = self.find(needle) else {
            return None;
        };
        let end = start + needle.len();
        let haystack = self.as_encoded_bytes();
        let first = &haystack[0..start];
        let second = &haystack[end..];
        // SAFETY:
        // - This came from `as_encoded_bytes`
        // - Since `needle` is `&str`, any split will be along UTF-8 boundary
        unsafe {
            Some((
                Self::from_encoded_bytes_unchecked(first),
                Self::from_encoded_bytes_unchecked(second),
            ))
        }
    }
}

mod private {
    use creusot_std::prelude::*;
    use std::ffi::OsStr;

    pub trait Sealed {
        #[logic]
        fn os_str(&self) -> &OsStr;
    }

    impl Sealed for OsStr {
        #[logic(open)]
        fn os_str(&self) -> &OsStr {
            self
        }
    }
}

pub struct Split<'s, 'n> {
    haystack: Option<&'s OsStr>,
    needle: &'n str,
}

impl<'s, 'n> Split<'s, 'n> {
    #[logic(open(self))]
    pub fn pending(self) -> Option<&'s OsStr> {
        self.haystack
    }

    #[logic(open(self))]
    pub fn delimiter(self) -> &'n str {
        self.needle
    }

    #[logic(open(self))]
    pub fn remaining_rank(self) -> Int {
        pearlite! {
            match self.haystack {
                None => 0,
                Some(haystack) => 1 + encoded(haystack).len(),
            }
        }
    }
}

impl Invariant for Split<'_, '_> {
    #[logic(open)]
    fn invariant(self) -> bool {
        pearlite! { self.delimiter()@.to_bytes().len() > 0 }
    }
}

impl<'s> Split<'s, '_> {
    #[logic(open(crate))]
    pub fn step(self, next: Self, item: Option<&'s OsStr>) -> bool {
        pearlite! {
            next.delimiter() == self.delimiter() &&
            match (self.pending(), item, next.pending()) {
                (None, None, None) => true,
                (Some(haystack), Some(first), Some(second)) =>
                    split_match(encoded(haystack), self.delimiter()@.to_bytes(), encoded(first), encoded(second)),
                (Some(haystack), Some(last), None) =>
                    last == haystack && !has_match(encoded(haystack), self.delimiter()@.to_bytes()),
                _ => false,
            }
        }
    }

    #[logic(open)]
    pub fn transition() -> Mapping<(Self, Self, &'s OsStr), bool> {
        pearlite! { |(before, after, item): (Self, Self, &'s OsStr)| before.step(after, Some(item)) }
    }
}

// Each edge records one successful call to next, with adjacent states agreeing.
#[logic(open)]
pub fn trace<S, T>(
    step: Mapping<(S, S, T), bool>,
    start: S,
    items: Seq<T>,
    end: S,
    edges: Seq<(S, S)>,
) -> bool {
    pearlite! {
        edges.len() == items.len() &&
        (if items.len() == 0 {
            start == end
        } else {
            edges[0].0 == start && edges[items.len() - 1].1 == end
        }) &&
        (forall<i: Int> 1 <= i && i < edges.len() ==> edges[i - 1].1 == edges[i].0) &&
        (forall<i: Int> 0 <= i && i < edges.len() ==> step.get((edges[i].0, edges[i].1, items[i])))
    }
}

#[logic]
#[requires(step.get((start, end, item)))]
#[ensures(trace(step, start, Seq::singleton(item), end, result))]
fn trace_one<S, T>(step: Mapping<(S, S, T), bool>, start: S, item: T, end: S) -> Seq<(S, S)> {
    pearlite! { Seq::singleton((start, end)) }
}

#[logic]
#[ensures(exists<edges> trace(step, start, Seq::empty(), start, edges))]
fn trace_refl<S, T>(step: Mapping<(S, S, T), bool>, start: S) {
    pearlite! { proof_assert!(trace(step, start, Seq::empty(), start, Seq::empty())); }
}

#[logic]
#[requires(exists<edges> trace(step, a, ab, b, edges))]
#[requires(exists<edges> trace(step, b, bc, c, edges))]
#[ensures(exists<edges> trace(step, a, ab.concat(bc), c, edges))]
fn trace_trans<S, T>(step: Mapping<(S, S, T), bool>, a: S, ab: Seq<T>, b: S, bc: Seq<T>, c: S) {
    pearlite! {
        let edges_ab = such_that(|edges: Seq<(S, S)>| trace(step, a, ab, b, edges));
        let edges_bc = such_that(|edges: Seq<(S, S)>| trace(step, b, bc, c, edges));
        let edges = edges_ab.concat(edges_bc);
        proof_assert!(trace(step, a, ab.concat(bc), c, edges));
    }
}

#[logic]
#[requires(split_match(haystack, needle, first, second))]
#[ensures(first.concat(needle).concat(second) == haystack)]
fn concatenate_split(haystack: Seq<u8>, needle: Seq<u8>, first: Seq<u8>, second: Seq<u8>) {
    pearlite! {
        proof_assert!(first.concat(needle).concat(second).ext_eq(haystack));
    }
}

#[logic(open(crate))]
#[variant(fields.len())]
pub fn join(fields: Seq<&OsStr>, delimiter: Seq<u8>) -> Seq<u8> {
    pearlite! {
        if fields.len() == 0 {
            Seq::empty()
        } else if fields.len() == 1 {
            encoded(fields[0])
        } else {
            encoded(fields[0]).concat(delimiter).concat(join(fields.tail(), delimiter))
        }
    }
}

#[logic]
#[variant(fields.len())]
#[requires(trace(Split::transition(), start, fields, end, edges))]
#[requires(end.pending() == None)]
#[ensures(match start.pending() {
    Some(haystack) => fields.len() > 0 && join(fields, start.delimiter()@.to_bytes()) == encoded(haystack),
    None => fields.len() == 0,
})]
fn join_trace<'s, 'n>(
    start: Split<'s, 'n>,
    fields: Seq<&'s OsStr>,
    end: Split<'s, 'n>,
    edges: Seq<(Split<'s, 'n>, Split<'s, 'n>)>,
) {
    pearlite! {
        if fields.len() > 0 {
            let mid = edges[0].1;
            let field = fields[0];
            let rest = fields.tail();
            let rest_edges = edges.tail();
            proof_assert!(start.step(mid, Some(field)));
            proof_assert!(trace(Split::transition(), mid, rest, end, rest_edges));
            join_trace(mid, rest, end, rest_edges);
            match (start.pending(), mid.pending()) {
                (Some(haystack), Some(suffix)) => {
                    concatenate_split(encoded(haystack), start.delimiter()@.to_bytes(), encoded(field), encoded(suffix));
                },
                _ => (),
            };
        }
    }
}

#[logic(prophetic)]
#[requires(start.produces(fields, end))]
#[requires(end.pending() == None)]
#[ensures(match start.pending() {
    Some(haystack) => fields.len() > 0 && join(fields, start.delimiter()@.to_bytes()) == encoded(haystack),
    None => fields.len() == 0,
})]
pub fn split_fields_reconstruct<'s, 'n>(start: Split<'s, 'n>, fields: Seq<&'s OsStr>, end: Split<'s, 'n>) {
    pearlite! {
        let edges = such_that(|witness| trace(Split::transition(), start, fields, end, witness));
        join_trace(start, fields, end, edges);
    }
}

impl<'s> IteratorSpec for Split<'s, '_> {
    #[logic(open, prophetic)]
    fn produces(self, items: Seq<Self::Item>, end: Self) -> bool {
        pearlite! { exists<edges> trace(Self::transition(), self, items, end, edges) }
    }

    #[logic(open, prophetic)]
    fn completed(&mut self) -> bool {
        pearlite! { (*self).step(^self, None) }
    }

    #[logic(law, prophetic)]
    #[ensures(self.produces(Seq::empty(), self))]
    fn produces_refl(self) {
        trace_refl(Self::transition(), self)
    }

    #[logic(law, prophetic)]
    #[requires(a.produces(ab, b))]
    #[requires(b.produces(bc, c))]
    #[ensures(a.produces(ab.concat(bc), c))]
    fn produces_trans(a: Self, ab: Seq<Self::Item>, b: Self, bc: Seq<Self::Item>, c: Self) {
        trace_trans(Self::transition(), a, ab, b, bc, c)
    }
}

impl<'s> Iterator for Split<'s, '_> {
    type Item = &'s OsStr;

    #[check(terminates)]
    #[ensures((*self).step(^self, result))]
    #[ensures(match result {
        Some(field) => (*self).produces(Seq::singleton(field), ^self),
        None => self.completed(),
    })]
    #[ensures(result != None ==> 0 <= (^self).remaining_rank() && (^self).remaining_rank() < self.remaining_rank())]
    fn next(&mut self) -> Option<Self::Item> {
        let _before = snapshot! { *self };
        let Some(haystack) = self.haystack else {
            return None;
        };
        let result = if let Some((first, second)) = haystack.split_once(self.needle) {
            if !haystack.is_empty() {
                debug_assert_ne!(haystack.len(), second.len());
            }
            self.haystack = Some(second);
            Some(first)
        } else {
            self.haystack = None;
            Some(haystack)
        };
        proof_assert! {
            match result {
                Some(field) => {
                    let edges = trace_one(Self::transition(), *_before, field, *self);
                    trace(Self::transition(), *_before, Seq::singleton(field), *self, edges)
                },
                None => false,
            }
        };
        result
    }
}

/// Split an `OsStr`
///
/// # Safety
///
/// `index` must be at a valid UTF-8 boundary
#[check(terminates)]
#[requires(index@ <= encoded(os).len())]
#[requires(valid_utf8(encoded(os).subsequence(0, index@)))]
#[ensures(encoded(result.0) == encoded(os).subsequence(0, index@))]
#[ensures(encoded(result.1) == encoded(os).subsequence(index@, encoded(os).len()))]
pub(crate) unsafe fn split_at(os: &OsStr, index: usize) -> (&OsStr, &OsStr) {
    unsafe {
        let bytes = os.as_encoded_bytes();
        let (first, second) = bytes.split_at(index);
        (
            OsStr::from_encoded_bytes_unchecked(first),
            OsStr::from_encoded_bytes_unchecked(second),
        )
    }
}
