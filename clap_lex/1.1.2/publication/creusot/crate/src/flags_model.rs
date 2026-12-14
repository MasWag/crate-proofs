use creusot_std::prelude::*;
#[cfg(creusot)]
use super::{OsStr, ShortFlags};
#[cfg(creusot)]
use crate::os_model::encoded;
#[cfg(creusot)]
use creusot_std::std::char::CharExt;

use std::str::CharIndices;
#[cfg(creusot)]
use std::str::Utf8Error;

#[logic(open(crate))]
pub(crate) fn valid_utf8(bytes: Seq<u8>) -> bool {
    pearlite! { exists<text: Seq<char>> text.to_bytes() == bytes }
}

#[logic(opaque)]
pub(crate) fn valid_up_to(_error: Utf8Error) -> Int {
    dead
}

#[logic(open(crate))]
pub(crate) fn utf8_result(decoded: Result<&str, Utf8Error>, bytes: Seq<u8>) -> bool {
    pearlite! {
        match decoded {
            Ok(text) => text@.to_bytes() == bytes,
            Err(error) => {
                let end = valid_up_to(error);
                0 <= end && end < bytes.len() &&
                valid_utf8(bytes.subsequence(0, end)) && !valid_utf8(bytes) &&
                forall<i: Int> end < i && i <= bytes.len() ==>
                    !valid_utf8(bytes.subsequence(0, i))
            }
        }
    }
}

// Scalar history and remainder for the forward states created by char_indices.
#[logic(opaque)]
pub(crate) fn consumed(_iter: &CharIndices<'_>) -> Seq<char> {
    dead
}

#[logic(opaque)]
pub(crate) fn remaining(_iter: &CharIndices<'_>) -> Seq<char> {
    dead
}

extern_spec! {
    mod core {
        mod str {
            #[check(terminates)]
            #[ensures(utf8_result(result, bytes@))]
            #[ensures((forall<i: Int> 0 <= i && i < bytes@.len() ==> bytes@[i]@ <= 127)
                ==> match result { Ok(_) => true, Err(_) => false })]
            fn from_utf8(bytes: &[u8]) -> Result<&str, Utf8Error>;
        }
    }

    impl Utf8Error {
        #[check(terminates)]
        #[ensures(result@ == valid_up_to(*self))]
        fn valid_up_to(&self) -> usize;
    }

    impl<'s> core::default::Default for &'s str {
        #[check(terminates)]
        #[ensures(result@ == Seq::empty())]
        fn default() -> Self;
    }

    impl str {
        #[check(terminates)]
        #[ensures(consumed(&result) == Seq::empty())]
        #[ensures(remaining(&result) == self@)]
        fn char_indices(&self) -> CharIndices<'_>;

        #[check(terminates)]
        #[ensures(result == (self@.len() == 0))]
        fn is_empty(&self) -> bool;
    }

    impl<'s> CharIndices<'s> {
        #[check(terminates)]
        #[ensures(result@ == remaining(self))]
        fn as_str(&self) -> &'s str;
    }
}

// Creusot's generic Iterator::next contract requires IteratorSpec, which cannot
// be implemented here for std's CharIndices. This shim models only that call.
#[trusted]
#[check(terminates)]
#[ensures(match result {
    None => remaining(iter).len() == 0 && *iter == ^iter,
    Some((index, c)) =>
        remaining(iter).len() > 0 &&
        remaining(iter)[0] == c &&
        index@ == consumed(iter).to_bytes().len() &&
        consumed(&^iter) == consumed(iter).push_back(c) &&
        remaining(&^iter) == remaining(iter).tail(),
})]
pub(crate) fn next_char_index<'s>(iter: &mut CharIndices<'s>) -> Option<(usize, char)> {
    iter.next()
}

#[logic(open(crate))]
pub(crate) fn suffix_bytes(suffix: Option<&OsStr>) -> Seq<u8> {
    pearlite! {
        match suffix {
            Some(suffix) => encoded(suffix),
            None => Seq::empty(),
        }
    }
}

#[logic(open(crate))]
pub(crate) fn longest_partition(input: Seq<u8>, prefix: Seq<char>, suffix: Option<&OsStr>) -> bool {
    pearlite! {
        let prefix = prefix.to_bytes();
        match suffix {
            None => input == prefix,
            Some(s) => input == prefix.concat(encoded(s)) && encoded(s).len() > 0 &&
                forall<i: Int> prefix.len() < i && i <= input.len() ==>
                    !valid_utf8(input.subsequence(0, i)),
        }
    }
}

#[cfg(creusot)]
impl<'s> ShortFlags<'s> {
    #[logic(open(crate))]
    pub(crate) fn flags(self) -> Seq<char> {
        pearlite! { remaining(&self.utf8_prefix) }
    }

    #[logic(open(crate))]
    pub(crate) fn suffix(self) -> Option<&'s OsStr> {
        self.invalid_suffix
    }

    #[logic(open(crate))]
    pub(crate) fn pending(self) -> Seq<u8> {
        pearlite! { self.flags().to_bytes().concat(suffix_bytes(self.suffix())) }
    }
}

#[cfg(creusot)]
impl Invariant for ShortFlags<'_> {
    #[logic(open(crate))]
    fn invariant(self) -> bool {
        pearlite! {
            (self.suffix() != None ==> suffix_bytes(self.suffix()).len() > 0) &&
            (self.flags().len() > 0 || self.suffix() != None ==>
                encoded(self.inner) ==
                    consumed(&self.utf8_prefix).to_bytes().concat(self.pending()))
        }
    }
}

#[logic]
#[requires(0 <= i && i <= bytes.len())]
#[ensures(bytes == bytes.subsequence(0, i).concat(bytes.subsequence(i, bytes.len())))]
pub(crate) fn partition_bytes(bytes: Seq<u8>, i: Int) {
    pearlite! {
        proof_assert!(bytes.ext_eq(bytes.subsequence(0, i).concat(bytes.subsequence(i, bytes.len()))));
    }
}

#[logic]
#[requires(original == whole.concat(suffix))]
#[requires(index == whole.len())]
#[ensures(original.subsequence(0, index) == whole)]
#[ensures(original.subsequence(index, original.len()) == suffix)]
pub(crate) fn extract_partition(original: Seq<u8>, whole: Seq<u8>, suffix: Seq<u8>, index: Int) {
    pearlite! {
        proof_assert!(whole.ext_eq(original.subsequence(0, index)));
        proof_assert!(suffix.ext_eq(original.subsequence(index, original.len())));
    }
}

#[logic]
#[requires(before.len() > 0)]
#[ensures(prefix.to_bytes().concat(before.to_bytes()) ==
    prefix.push_back(before[0]).to_bytes().concat(before.tail().to_bytes()))]
pub(crate) fn transfer_scalar(prefix: Seq<char>, before: Seq<char>) {
    pearlite! {
        let c = before[0];
        prefix.flat_map_push_back(c, |c: char| c.to_utf8());
        prefix.to_bytes().concat_assoc(c.to_utf8(), before.tail().to_bytes());
    }
}

#[logic(open(crate))]
pub(crate) fn flag_step<'s>(
    before: ShortFlags<'s>, after: ShortFlags<'s>, item: Option<Result<char, &'s OsStr>>,
) -> bool {
    pearlite! {
        after.inner == before.inner &&
        if before.flags().len() > 0 {
            item == Some(Ok(before.flags()[0])) &&
            after.flags() == before.flags().tail() && after.suffix() == before.suffix()
        } else {
            after.flags() == before.flags() && after.suffix() == None &&
            match before.suffix() {
                Some(suffix) => item == Some(Err(suffix)),
                None => item == None && after == before,
            }
        }
    }
}

#[logic(open(crate))]
pub(crate) fn items<'s>(flags: ShortFlags<'s>) -> Seq<Result<char, &'s OsStr>> {
    pearlite! {
        let scalars = flags.flags().map(|c: char| Ok(c));
        match flags.suffix() {
            None => scalars,
            Some(suffix) => scalars.push_back(Err(suffix)),
        }
    }
}

#[cfg(creusot)]
impl<'s> IteratorSpec for ShortFlags<'s> {
    #[logic(open(crate))]
    fn produces(self, visited: Seq<Self::Item>, after: Self) -> bool {
        pearlite! { items(self) == visited.concat(items(after)) && self.inner == after.inner }
    }

    #[logic(open(crate), prophetic)]
    fn completed(&mut self) -> bool {
        pearlite! { *self == ^self && self.flags().len() == 0 && self.suffix() == None }
    }

    #[logic(law)]
    #[ensures(self.produces(Seq::empty(), self))]
    fn produces_refl(self) {
        pearlite! { items(self).concat_empty() }
    }

    #[logic(law)]
    #[requires(a.produces(ab, b))]
    #[requires(b.produces(bc, c))]
    #[ensures(a.produces(ab.concat(bc), c))]
    fn produces_trans(a: Self, ab: Seq<Self::Item>, b: Self, bc: Seq<Self::Item>, c: Self) {
        pearlite! { ab.concat_assoc(bc, items(c)) }
    }
}

#[logic]
#[requires(flag_step(before, after, Some(item)))]
#[ensures(before.produces(Seq::singleton(item), after))]
pub(crate) fn iterator_step<'s>(
    before: ShortFlags<'s>, after: ShortFlags<'s>, item: Result<char, &'s OsStr>,
) {
    pearlite! {
        proof_assert!(items(before).ext_eq(items(after).push_front(item)));
        proof_assert!(Seq::singleton(item).concat(items(after)).ext_eq(items(after).push_front(item)));
    }
}

extern_spec! {
    impl<T, E> Result<T, E> {
        #[requires(match self {
            Ok(_) => true,
            Err(error) => operation.precondition((error,)),
        })]
        #[ensures(match self {
            Ok(value) => result == Ok(value) && resolve(operation),
            Err(error) => exists<mapped: F>
                result == Err(mapped) && operation.postcondition_once((error,), mapped),
        })]
        fn map_err<F, O: FnOnce(E) -> F>(self, operation: O) -> Result<T, F>;
    }

    impl<'s> Clone for CharIndices<'s> {
        #[check(terminates)]
        #[ensures(consumed(&result) == consumed(self))]
        #[ensures(remaining(&result) == remaining(self))]
        fn clone(&self) -> Self;
    }
}

#[logic(open(crate))]
pub(crate) fn exponent(byte: u8) -> bool {
    pearlite! { byte@ == 69 || byte@ == 101 }
}

#[logic(open(crate))]
pub(crate) fn number_byte(bytes: Seq<u8>, i: Int) -> bool {
    pearlite! {
        let byte = bytes[i];
        48 <= byte@ && byte@ <= 57 ||
        byte@ == 46 && i > 0 &&
            (forall<j: Int> 0 <= j && j < i ==> 48 <= bytes[j]@ && bytes[j]@ <= 57) ||
        exponent(byte) && i > 0 &&
            (forall<j: Int> 0 <= j && j < i ==> !exponent(bytes[j]))
    }
}

#[logic(open(crate))]
pub(crate) fn number_prefix(bytes: Seq<u8>, end: Int) -> bool {
    pearlite! {
        forall<i: Int> 0 <= i && i < end ==> number_byte(bytes, i)
    }
}

#[logic(open(crate))]
pub(crate) fn number(bytes: Seq<u8>) -> bool {
    pearlite! {
        number_prefix(bytes, bytes.len()) &&
        (bytes.len() == 0 || !exponent(bytes[bytes.len() - 1]))
    }
}

#[logic]
#[requires(number_prefix(bytes, i))]
#[requires(forall<j: Int> 0 <= j && j < i ==> bytes[j]@ != 46 && !exponent(bytes[j]))]
#[ensures(forall<j: Int> 0 <= j && j < i ==> 48 <= bytes[j]@ && bytes[j]@ <= 57)]
pub(crate) fn number_digits(bytes: Seq<u8>, i: Int) {}

#[logic]
#[ensures(Seq::<char>::empty().to_bytes() == Seq::empty())]
pub(crate) fn utf8_empty() {}

#[logic]
#[requires(longest_partition(input, prefix, suffix))]
#[ensures(input == prefix.to_bytes().concat(suffix_bytes(suffix)))]
pub(crate) fn initial_pending(input: Seq<u8>, prefix: Seq<char>, suffix: Option<&OsStr>) {
    pearlite! {
        match suffix {
            None => prefix.to_bytes().concat_empty(),
            Some(_) => (),
        }
    }
}

#[logic]
#[requires(0 <= offset && offset < flags.len())]
#[ensures(flags.subsequence(offset, flags.len()).tail() ==
    flags.subsequence(offset + 1, flags.len()))]
pub(crate) fn drop_one_more(flags: Seq<char>, offset: Int) {
    pearlite! {
        let before = flags.subsequence(offset, flags.len());
        proof_assert!(before.tail().ext_eq(flags.subsequence(offset + 1, flags.len())));
    }
}

#[logic]
#[requires(number_prefix(bytes, index) && number_byte(bytes, index))]
#[ensures(number_prefix(bytes, index + 1))]
pub(crate) fn extend_number_prefix(bytes: Seq<u8>, index: Int) {}
