use creusot_std::prelude::*;
use std::ffi::{OsStr, OsString};
use crate::flags_model::valid_utf8;

/// Bytes exposed by the standard library's platform encoding.
#[logic(opaque)]
pub(crate) fn encoded(_: &OsStr) -> Seq<u8> {
    dead
}

/// The encoded contents of the owned string before borrowing it as `OsStr`.
#[logic(opaque)]
pub(crate) fn encoded_owned(_: &OsString) -> Seq<u8> {
    dead
}

#[logic(open(crate), inline)]
pub(crate) fn decoded_value(value: Result<&str, &OsStr>, bytes: Seq<u8>) -> bool {
    pearlite! {
        match value {
            Ok(text) => text@.to_bytes() == bytes,
            Err(os) => encoded(os) == bytes && !valid_utf8(bytes),
        }
    }
}

extern_spec! {
    impl OsStr {
        #[check(ghost)]
        #[ensures(result@ == encoded(self))]
        fn as_encoded_bytes(&self) -> &[u8];

        #[check(ghost)]
        #[ensures(result == (encoded(self).len() == 0))]
        fn is_empty(&self) -> bool;

        #[check(ghost)]
        #[ensures(result@ == encoded(self).len())]
        fn len(&self) -> usize;

        #[check(ghost)]
        #[ensures(match result {
            Some(text) => text@.to_bytes() == encoded(self),
            None => !valid_utf8(encoded(self)),
        })]
        fn to_str(&self) -> Option<&str>;
    }

    impl OsString {
        #[check(ghost)]
        #[ensures(encoded(result) == encoded_owned(self))]
        fn as_os_str(&self) -> &OsStr;
    }
}
