#!/usr/bin/env python3.11
"""Derive the disclosed adapted-derive source tree from the annotated release copy.

The adapted-derive variant replaces selected `#[derive(..)]` traits by hand-written
impls that follow the std derive expansion, so that Creusot can attach contracts.
Every replacement is listed here; nothing else changes. Usage:

    adapt_derives.py SRC_DIR OUT_DIR
"""

from pathlib import Path
import sys

STD_MODEL_EXTRA = '''
// creusot:adapted-derive-begin
// Additional standard-library contracts used only by the adapted-derive variant.
extern_spec! {
    // alloc/src/string.rs `impl Clone for String`: clones the byte vector.
    impl Clone for String {
        #[ensures(result@ == self@)]
        fn clone(&self) -> String;
    }

    // core/src/time.rs `#[derive(Clone, Copy, ..)] struct Duration`: bitwise copy.
    impl Clone for std::time::Duration {
        #[check(ghost)]
        #[ensures(result == *self)]
        fn clone(&self) -> std::time::Duration;
    }

    // core/src/time.rs `#[derive(Default)] struct Duration`, with
    // core/src/num/niche_types.rs `Default for Nanoseconds` = ZERO: zero seconds and nanoseconds.
    impl Default for std::time::Duration {
        #[check(ghost)]
        #[ensures(result@ == 0)]
        fn default() -> std::time::Duration;
    }

    // std/src/time.rs `#[derive(Copy, Clone, ..)] struct SystemTime`: bitwise copy.
    impl Clone for std::time::SystemTime {
        #[check(ghost)]
        #[ensures(result == *self)]
        fn clone(&self) -> std::time::SystemTime;
    }
}
// creusot:adapted-derive-end
'''

# `unit` is compared by `{u}`: the view `@` for clone; for eq the deep model, which
# creusot-std 0.14.0 (`src/std/string.rs`) defines as the view but does not export as open,
# while `==` on the `&String` fields is specified by the generic trait contract over deep models.
DURATION_ERROR_MATCH = '''match ({a}, {b}) {{
        (Error::InvalidCharacter(x0), Error::InvalidCharacter(x1)) => x0 == x1,
        (Error::NumberExpected(x0), Error::NumberExpected(x1)) => x0 == x1,
        (Error::UnknownUnit {{ start: s0, end: e0, unit: u0, value: v0 }},
         Error::UnknownUnit {{ start: s1, end: e1, unit: u1, value: v1 }}) =>
            s0 == s1 && e0 == e1 && {u} && v0 == v1,
        (Error::NumberOverflow, Error::NumberOverflow) => true,
        (Error::Empty, Error::Empty) => true,
        _ => false,
    }}'''

DURATION_ERROR_IMPLS = '''
// creusot:adapted-derive-begin
// Hand-written expansion of the release `#[derive(PartialEq, Clone)]`.
impl PartialEq for Error {
    #[cfg_attr(creusot, ensures(result == (self.deep_model() == other.deep_model())))]
    #[cfg_attr(creusot, ensures(result == ''' + DURATION_ERROR_MATCH.format(a="*self", b="*other", u="u0.deep_model() == u1.deep_model()") + '''))]
    #[inline]
    fn eq(&self, other: &Error) -> bool {
        match (self, other) {
            (Error::InvalidCharacter(__self_0), Error::InvalidCharacter(__arg1_0)) => __self_0 == __arg1_0,
            (Error::NumberExpected(__self_0), Error::NumberExpected(__arg1_0)) => __self_0 == __arg1_0,
            (
                Error::UnknownUnit { start: __self_0, end: __self_1, unit: __self_2, value: __self_3 },
                Error::UnknownUnit { start: __arg1_0, end: __arg1_1, unit: __arg1_2, value: __arg1_3 },
            ) => __self_0 == __arg1_0 && __self_1 == __arg1_1 && __self_2 == __arg1_2 && __self_3 == __arg1_3,
            (Error::NumberOverflow, Error::NumberOverflow) => true,
            (Error::Empty, Error::Empty) => true,
            _ => false,
        }
    }
}

impl Clone for Error {
    #[cfg_attr(creusot, ensures(''' + DURATION_ERROR_MATCH.format(a="*self", b="result", u="u0@ == u1@") + '''))]
    #[inline]
    fn clone(&self) -> Error {
        match self {
            Error::InvalidCharacter(__self_0) => Error::InvalidCharacter(Clone::clone(__self_0)),
            Error::NumberExpected(__self_0) => Error::NumberExpected(Clone::clone(__self_0)),
            Error::UnknownUnit { start: __self_0, end: __self_1, unit: __self_2, value: __self_3 } => Error::UnknownUnit {
                start: Clone::clone(__self_0),
                end: Clone::clone(__self_1),
                unit: Clone::clone(__self_2),
                value: Clone::clone(__self_3),
            },
            Error::NumberOverflow => Error::NumberOverflow,
            Error::Empty => Error::Empty,
        }
    }
}

impl Clone for FormattedDuration {
    #[cfg_attr(creusot, ensures(result.0 == self.0))]
    #[inline]
    fn clone(&self) -> FormattedDuration {
        FormattedDuration(Clone::clone(&self.0))
    }
}
// creusot:adapted-derive-end
'''

WRAPPER_IMPLS = '''
// creusot:adapted-derive-begin
// Hand-written expansion of the release
// `#[derive(Clone, PartialEq, PartialOrd, Ord, Default)]` on `Duration`.
impl Clone for Duration {
    #[cfg_attr(creusot, ensures(result == *self))]
    #[inline]
    fn clone(&self) -> Duration {
        *self
    }
}

impl PartialEq for Duration {
    #[cfg_attr(creusot, ensures(result == (self.deep_model() == other.deep_model())))]
    #[cfg_attr(creusot, ensures(result == (self@ == other@)))]
    #[inline]
    fn eq(&self, other: &Duration) -> bool {
        self.0 == other.0
    }
}

impl PartialOrd for Duration {
    #[cfg_attr(creusot, ensures(result == self.deep_model().partial_cmp_log(other.deep_model())))]
    #[inline]
    fn partial_cmp(&self, other: &Duration) -> Option<std::cmp::Ordering> {
        PartialOrd::partial_cmp(&self.0, &other.0)
    }
}

impl Ord for Duration {
    #[cfg_attr(creusot, ensures(result == self.deep_model().cmp_log(other.deep_model())))]
    #[inline]
    fn cmp(&self, other: &Duration) -> std::cmp::Ordering {
        Ord::cmp(&self.0, &other.0)
    }
}

impl Default for Duration {
    #[cfg_attr(creusot, ensures(result@ == 0))]
    #[inline]
    fn default() -> Duration {
        Duration(Default::default())
    }
}

// Hand-written expansion of the release `#[derive(Clone)]` on `Timestamp` (a `Copy` type).
impl Clone for Timestamp {
    #[cfg_attr(creusot, ensures(result == *self))]
    #[inline]
    fn clone(&self) -> Timestamp {
        *self
    }
}
// creusot:adapted-derive-end
'''

DATE_IMPLS = '''
// creusot:adapted-derive-begin
// Hand-written expansion of the release `#[derive(Clone)]` on `Precision` and `Rfc3339Timestamp`.
impl Clone for Precision {
    #[cfg_attr(creusot, ensures(result == *self))]
    #[inline]
    fn clone(&self) -> Precision {
        match self {
            Precision::Smart => Precision::Smart,
            Precision::Seconds => Precision::Seconds,
            Precision::Millis => Precision::Millis,
            Precision::Micros => Precision::Micros,
            Precision::Nanos => Precision::Nanos,
        }
    }
}

impl Clone for Rfc3339Timestamp {
    #[cfg_attr(creusot, ensures(result.0 == self.0 && result.1 == self.1))]
    #[inline]
    fn clone(&self) -> Rfc3339Timestamp {
        Rfc3339Timestamp(Clone::clone(&self.0), Clone::clone(&self.1))
    }
}
// creusot:adapted-derive-end
'''

# (file, old, new): each `old` must occur exactly once in the annotated release copy.
REPLACEMENTS = [
    ("duration.rs",
     "#[derive(Debug, PartialEq, Clone)]\npub enum Error {",
     "#[derive(Debug)]\npub enum Error {"),
    ("duration.rs",
     "#[derive(Debug, Clone)]\npub struct FormattedDuration(Duration);\n",
     "#[derive(Debug)]\npub struct FormattedDuration(Duration);\n" + DURATION_ERROR_IMPLS),
    ("wrapper.rs",
     "#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Default)]\npub struct Duration(StdDuration);",
     "#[derive(Debug, Copy, Eq, Hash)]\npub struct Duration(StdDuration);"),
    ("wrapper.rs",
     "#[derive(Debug, Copy, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]\npub struct Timestamp(SystemTime);\n",
     "#[derive(Debug, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]\npub struct Timestamp(SystemTime);\n" + WRAPPER_IMPLS),
    # The Creusot-only stand-in (see src/wrapper.rs) keeps `Copy` and takes the hand-written `Clone`.
    ("wrapper.rs",
     "#[derive(Clone, Copy)]\npub struct Timestamp(SystemTime);\n",
     "#[derive(Copy)]\npub struct Timestamp(SystemTime);\n"),
    ("date.rs",
     "#[derive(Debug, Clone, PartialEq, Eq)]\nenum Precision {",
     "#[derive(Debug, PartialEq, Eq)]\nenum Precision {"),
    ("date.rs",
     "#[derive(Debug, Clone)]\npub struct Rfc3339Timestamp(SystemTime, Precision);\n",
     "#[derive(Debug)]\npub struct Rfc3339Timestamp(SystemTime, Precision);\n" + DATE_IMPLS),
    ("wrapper.rs",
     "use creusot_std::prelude::{check, ensures, logic, pearlite, DeepModel, Int, View};\n",
     "use creusot_std::prelude::{check, ensures, logic, pearlite, DeepModel, Int, View};\n"
     "#[cfg(creusot)]\nuse creusot_std::logic::{OrdLogic, PartialOrdLogic};\n"),
    ("duration.rs",
     "use creusot_std::prelude::{ensures, logic, pearlite, requires, Int};",
     "use creusot_std::prelude::{ensures, logic, pearlite, requires, DeepModel, Int};"),
]


def adapt(src: Path, out: Path) -> None:
    out.mkdir(parents=True, exist_ok=False)
    texts = {p.name: p.read_text() for p in src.glob("*.rs")}
    for name, old, new in REPLACEMENTS:
        if texts[name].count(old) != 1:
            raise ValueError(f"{name}: expected exactly one occurrence of {old!r}")
        texts[name] = texts[name].replace(old, new)
    texts["std_model.rs"] += STD_MODEL_EXTRA
    for name, text in texts.items():
        (out / name).write_text(text)


if __name__ == "__main__":
    if len(sys.argv) != 3:
        raise SystemExit("Usage: adapt_derives.py SRC_DIR OUT_DIR")
    adapt(Path(sys.argv[1]), Path(sys.argv[2]))
