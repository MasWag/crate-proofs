//! Creusot verification fork of selected data-encoding 2.11.1 `alloc` items.
//!
//! Bodies are copied from the release `src/lib.rs` (BitOrder lines 812-838,
//! Translate/Wrap 934-955, Specification 1203-1254, Specification::new 1895-1912).
//! Changes, all annotation-only or derive-only (see ../correspondence.md):
//! contracts added; `DeepModel` derived for `BitOrder` (needed by Creusot's
//! `PartialEq` model); `Clone` of the structs and of `SpecificationError` uses
//! Creusot's `Clone` derive (same field-wise body as `core`'s derive; for the
//! `Copy` error types `core`'s derive returns `*self`, which is equal); `Debug`
//! derives are kept only outside Creusot (`cfg_attr(not(creusot), ...)`); doc
//! comments omitted. `SpecificationError`/`SpecificationErrorImpl` are copied
//! from release lines 1842-1860. The release's remaining items are not part of
//! this fork.

use creusot_std::prelude::*;

extern_spec! {
    impl String {
        // Standard-library boundary model (see ../assumptions.md).
        #[check(terminates)]
        #[ensures(result@ == Seq::empty())]
        fn new() -> String;
    }
    impl Clone for String {
        // Standard-library boundary model (see ../assumptions.md).
        #[check(terminates)]
        #[ensures(result@ == self@)]
        fn clone(&self) -> String;
    }
}

/// Order in which bits are read from a byte (release lib.rs:814).
#[cfg_attr(not(creusot), derive(Debug))]
#[derive(Copy, creusot_std::prelude::Clone, creusot_std::prelude::PartialEq, Eq, creusot_std::prelude::DeepModel)]
pub enum BitOrder {
    MostSignificantFirst,
    LeastSignificantFirst,
}
use crate::BitOrder::*;

/// How to translate characters when decoding (release lib.rs:935).
#[cfg_attr(not(creusot), derive(Debug))]
#[derive(creusot_std::prelude::Clone)]
pub struct Translate {
    pub from: String,
    pub to: String,
}

/// How to wrap the output when encoding (release lib.rs:948).
#[cfg_attr(not(creusot), derive(Debug))]
#[derive(creusot_std::prelude::Clone)]
pub struct Wrap {
    pub width: usize,
    pub separator: String,
}

/// Base-conversion specification (release lib.rs:1204).
#[cfg_attr(not(creusot), derive(Debug))]
#[derive(creusot_std::prelude::Clone)]
pub struct Specification {
    pub symbols: String,
    pub bit_order: BitOrder,
    pub check_trailing_bits: bool,
    pub padding: Option<char>,
    pub ignore: String,
    pub wrap: Wrap,
    pub translate: Translate,
}

/// The documented default field values (specification C-SPEC-NEW).
#[logic(open)]
pub fn is_default(s: Specification) -> bool {
    pearlite! {
        s.symbols@ == Seq::empty()
            && s.bit_order == MostSignificantFirst
            && s.check_trailing_bits
            && s.padding == None
            && s.ignore@ == Seq::empty()
            && s.wrap.width@ == 0
            && s.wrap.separator@ == Seq::empty()
            && s.translate.from@ == Seq::empty()
            && s.translate.to@ == Seq::empty()
    }
}

impl Default for Specification {
    #[check(terminates)]
    #[ensures(is_default(result))]
    fn default() -> Self {
        Self::new()
    }
}

impl Specification {
    /// Returns a default specification (release lib.rs:1898).
    #[must_use]
    #[check(terminates)]
    #[ensures(is_default(result))]
    pub fn new() -> Specification {
        Specification {
            symbols: String::new(),
            bit_order: MostSignificantFirst,
            check_trailing_bits: true,
            padding: None,
            ignore: String::new(),
            wrap: Wrap { width: 0, separator: String::new() },
            translate: Translate { from: String::new(), to: String::new() },
        }
    }
}

/// Specification error kinds (release lib.rs:1842).
#[cfg_attr(not(creusot), derive(Debug))]
#[derive(Copy, creusot_std::prelude::Clone)]
enum SpecificationErrorImpl {
    BadSize,
    NotAscii,
    Duplicate(u8),
    ExtraPadding,
    WrapLength,
    WrapWidth(u8),
    FromTo,
    Undefined(u8),
}

/// Specification error (release lib.rs:1857).
#[cfg_attr(not(creusot), derive(Debug))]
#[derive(Copy, creusot_std::prelude::Clone)]
pub struct SpecificationError(SpecificationErrorImpl);
