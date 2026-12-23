//! Adapters for the standard-library contracts missing from Creusot 0.14.
//! The opaque Unicode functions denote the pinned Rust standard library's
//! properties and ordered case expansions. No heck algorithm is trusted.
use alloc::vec::Vec;
use creusot_std::prelude::*;

#[logic(opaque)]
pub(crate) fn unicode_alphanumeric(_: char) -> bool { dead }

#[logic(opaque)]
pub(crate) fn unicode_lowercase(_: char) -> bool { dead }

#[logic(opaque)]
pub(crate) fn unicode_uppercase(_: char) -> bool { dead }

#[logic(opaque)]
pub(crate) fn lower_mapping(_: char) -> Seq<char> { dead }

#[logic(opaque)]
pub(crate) fn upper_mapping(_: char) -> Seq<char> { dead }

#[logic(open(crate))]
pub(crate) fn scalar_class(c: char) -> u8 {
    pearlite! {
        if !unicode_alphanumeric(c) { 3u8 }
        else if unicode_lowercase(c) { 1u8 }
        else if unicode_uppercase(c) { 2u8 }
        else { 0u8 }
    }
}

extern_spec! {
    impl char {
        #[check(terminates)]
        #[ensures(result == unicode_alphanumeric(self))]
        fn is_alphanumeric(self) -> bool;

        #[check(terminates)]
        #[ensures(result == unicode_lowercase(self))]
        fn is_lowercase(self) -> bool;

        #[check(terminates)]
        #[ensures(result == unicode_uppercase(self))]
        fn is_uppercase(self) -> bool;
    }
}

// Use local wrappers because Rust's orphan rule prevents defining
// IteratorSpec for the standard-library iterator types here.
macro_rules! scalar_iterator {
    ($name:ident $(<$lifetime:lifetime>)?, $raw:ty) => {
        struct $name $(<$lifetime>)?($raw);

        #[cfg(creusot)]
        impl $(<$lifetime>)? View for $name $(<$lifetime>)? {
            type ViewTy = Seq<char>;

            #[logic(opaque)]
            fn view(self) -> Seq<char> { dead }
        }

        impl $(<$lifetime>)? $name $(<$lifetime>)? {
            // Standard-library assumption: front iteration removes and returns
            // the first remaining scalar and leaves an exhausted state alone.
            #[trusted]
            #[check(terminates)]
            #[ensures(match result {
                Some(c) => self@.len() > 0 && self@ == Seq::singleton(c).concat((^self)@),
                None => self@.len() == 0 && *self == ^self,
            })]
            fn std_next(&mut self) -> Option<char> {
                self.0.next()
            }
        }

        impl $(<$lifetime>)? Iterator for $name $(<$lifetime>)? {
            type Item = char;

            #[check(terminates)]
            #[ensures(match result {
                Some(c) => self@.len() > 0 && self@ == Seq::singleton(c).concat((^self)@),
                None => self@.len() == 0 && *self == ^self,
            })]
            fn next(&mut self) -> Option<char> {
                self.std_next()
            }
        }

        #[cfg(creusot)]
        impl $(<$lifetime>)? IteratorSpec for $name $(<$lifetime>)? {
            #[logic(open(crate), prophetic)]
            fn produces(self, visited: Seq<char>, rest: Self) -> bool {
                pearlite! { self@ == visited.concat(rest@) }
            }

            #[logic(open(crate), prophetic)]
            fn completed(&mut self) -> bool {
                pearlite! { self@.len() == 0 && resolve(self) }
            }

            #[logic(law)]
            #[ensures(self.produces(Seq::empty(), self))]
            fn produces_refl(self) {
                self.view().concat_empty();
            }

            #[logic(law)]
            #[requires(a.produces(ab, b))]
            #[requires(b.produces(bc, c))]
            #[ensures(a.produces(ab.concat(bc), c))]
            fn produces_trans(a: Self, ab: Seq<char>, b: Self, bc: Seq<char>, c: Self) {
                ab.concat_assoc(bc, c.view());
            }
        }
    };
}

scalar_iterator!(Scalars<'a>, core::str::Chars<'a>);
scalar_iterator!(Lower, core::char::ToLowercase);
scalar_iterator!(Upper, core::char::ToUppercase);

#[trusted]
#[check(terminates)]
#[ensures(result@ == s@)]
fn std_chars(s: &str) -> Scalars<'_> {
    Scalars(s.chars())
}

#[trusted]
#[check(terminates)]
#[ensures(result@ == lower_mapping(c))]
#[ensures(1 <= result@.len() && result@.len() <= 2)]
fn std_lower(c: char) -> Lower {
    Lower(c.to_lowercase())
}

#[trusted]
#[check(terminates)]
#[ensures(result@ == upper_mapping(c))]
#[ensures(1 <= result@.len() && result@.len() <= 3)]
fn std_upper(c: char) -> Upper {
    Upper(c.to_uppercase())
}

// Materialize a case iterator using its checked single-step and an explicit
// remaining-length variant. The standard-library collect contract does not
// expose termination.
macro_rules! mapping_vec {
    ($name:ident, $mapping:ident, $iter:ident) => {
        #[check(terminates)]
        #[ensures(result@ == $mapping(c))]
        fn $name(c: char) -> Vec<char> {
            let mut remaining = $iter(c);
            let mut mapped = Vec::new();
            #[invariant($mapping(c) == mapped@.concat(remaining@))]
            #[variant(remaining@.len())]
            while let Some(item) = remaining.next() {
                proof_assert!(
                    mapped@.concat_assoc(Seq::singleton(item), remaining@) == () &&
                    mapped@.push_back(item) == mapped@.concat(Seq::singleton(item))
                );
                mapped.push(item);
            }
            mapped
        }
    };
}

mapping_vec!(lower_vec, lower_mapping, std_lower);
mapping_vec!(upper_vec, upper_mapping, std_upper);

#[check(terminates)]
#[ensures(result == scalar_class(c))]
fn classify(c: char) -> u8 {
    if !c.is_alphanumeric() {
        3
    } else if c.is_lowercase() {
        1
    } else if c.is_uppercase() {
        2
    } else {
        0
    }
}

pub(crate) struct Prepared {
    pub(crate) chars: Vec<char>,
    pub(crate) classes: Vec<u8>,
    pub(crate) lower: Vec<Vec<char>>,
    pub(crate) upper: Vec<Vec<char>>,
}

#[check(terminates)]
#[ensures(result.chars@ == s@)]
#[ensures(result.classes@.len() == s@.len())]
#[ensures(result.lower@.len() == s@.len())]
#[ensures(result.upper@.len() == s@.len())]
#[ensures(forall<i: Int> 0 <= i && i < s@.len() ==>
    result.classes@[i] == scalar_class(s@[i]) &&
    result.lower@[i]@ == lower_mapping(s@[i]) &&
    result.upper@[i]@ == upper_mapping(s@[i]))]
pub(crate) fn prepare(s: &str) -> Prepared {
    let mut remaining = std_chars(s);
    let mut chars = Vec::new();
    let mut classes = Vec::new();
    let mut lower: Vec<Vec<char>> = Vec::new();
    let mut upper: Vec<Vec<char>> = Vec::new();
    #[invariant(s@ == chars@.concat(remaining@))]
    #[invariant(classes@.len() == chars@.len())]
    #[invariant(lower@.len() == chars@.len())]
    #[invariant(upper@.len() == chars@.len())]
    #[invariant(forall<i: Int> 0 <= i && i < chars@.len() ==>
        classes@[i] == scalar_class(chars@[i]) &&
        lower@[i]@ == lower_mapping(chars@[i]) &&
        upper@[i]@ == upper_mapping(chars@[i]))]
    #[variant(remaining@.len())]
    while let Some(c) = remaining.next() {
        proof_assert!(
            chars@.concat_assoc(Seq::singleton(c), remaining@) == () &&
            chars@.push_back(c) == chars@.concat(Seq::singleton(c))
        );
        chars.push(c);
        classes.push(classify(c));
        lower.push(lower_vec(c));
        upper.push(upper_vec(c));
    }
    Prepared { chars, classes, lower, upper }
}
