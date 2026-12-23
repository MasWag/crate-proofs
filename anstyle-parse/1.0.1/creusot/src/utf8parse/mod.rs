//! A table-driven UTF-8 Parser
//!
//! This module implements a table-driven UTF-8 parser which should
//! theoretically contain the minimal number of branches (1). The only branch is
//! on the `Action` returned from unpacking a transition.
#![deny(clippy::all, clippy::if_not_else, clippy::enum_glob_use)]
#![cfg_attr(all(feature = "nightly", test), feature(test))]
#![no_std]

use core::char;

mod types;

use types::{Action, State};
// @creusot-begin
#[cfg(creusot)]
use creusot_std::std::{clone::Clone, cmp::PartialEq, default::Default};
use creusot_std::prelude::*;
mod model;
#[cfg(creusot)]
use crate::utf8_spec::{u8_next, u8_outcome, AddOutcome};
// @creusot-end

/// Handles codepoint and invalid sequence events from the parser.
pub trait Receiver {
    /// Called whenever a codepoint is parsed successfully
    fn codepoint(&mut self, _: char);

    /// Called when an invalid_sequence is detected
    fn invalid_sequence(&mut self);
}

/// A parser for Utf8 Characters
///
/// Repeatedly call `advance` with bytes to emit Utf8 characters
#[derive(Clone, Default, PartialEq, Eq, Debug)]
pub struct Parser {
    #[cfg(not(creusot))] // @creusot
    point: u32,
    #[cfg(not(creusot))] // @creusot
    state: State,
    // @creusot-begin
    // Under Creusot the fields are crate-visible so that contracts mentioning them can be used
    // outside this module (Creusot 0.14 makes a type with private fields opaque elsewhere).
    #[cfg(creusot)]
    pub(crate) point: u32,
    #[cfg(creusot)]
    pub(crate) state: State,
    // @creusot-end
}

/// Continuation bytes are masked with this value.
const CONTINUATION_MASK: u8 = 0b0011_1111;

impl Parser {
    /// Create a new Parser
    // @creusot-begin
    #[ensures(result.state == State::Ground && result.point@ == 0)]
    #[ensures(result@ == Seq::empty() && result.inv_u8p())]
    // @creusot-end
    pub fn new() -> Parser {
        Parser { point: 0, state: State::Ground }
    }

    /// Advance the parser
    ///
    /// The provider receiver will be called whenever a codepoint is completed or an invalid
    /// sequence is detected.
    // @creusot-begin
    #[requires(self.inv_u8p())]
    #[ensures((^self).inv_u8p())]
    #[ensures((^self)@ == u8_next(self@, byte))]
    #[ensures(match u8_outcome(self@, byte) {
        AddOutcome::Done(n) => exists<c: char, r: &mut R> c@ == n && *r == *receiver
            && ^r == ^receiver && R::codepoint.postcondition((r, c), ()),
        AddOutcome::Bad => exists<r: &mut R> *r == *receiver && ^r == ^receiver
            && R::invalid_sequence.postcondition((r,), ()),
        AddOutcome::More => ^receiver == *receiver,
    })]
    // @creusot-end
    pub fn advance<R>(&mut self, receiver: &mut R, byte: u8)
    where
        R: Receiver,
    {
        let _old = snapshot!(*self); // @creusot
        let (state, action) = self.state.advance(byte);
        proof_assert!(model::lemma_step(self@, self.state, self.point@, byte) == ()); // @creusot
        self.perform_action(receiver, byte, action);
        self.state = state;
        proof_assert!(model::lemma_view(*self, u8_next((*_old)@, byte)) == ()); // @creusot
    }

    // @creusot-begin
    #[bitwise_proof]
    #[requires(model::action_pre(action, self.point@, byte@))]
    #[ensures((^self).state == (*self).state)]
    #[ensures((^self).point@ == model::action_point(action, self.point@, byte@))]
    #[ensures(match action {
        Action::InvalidSequence => exists<r: &mut R> *r == *receiver && ^r == ^receiver
            && R::invalid_sequence.postcondition((r,), ()),
        Action::EmitByte => exists<c: char, r: &mut R> c@ == byte@ && *r == *receiver
            && ^r == ^receiver && R::codepoint.postcondition((r, c), ()),
        Action::SetByte1 => exists<c: char, r: &mut R> c@ == self.point@ + byte@ % 64
            && *r == *receiver && ^r == ^receiver && R::codepoint.postcondition((r, c), ()),
        _ => ^receiver == *receiver,
    })]
    // @creusot-end
    fn perform_action<R>(&mut self, receiver: &mut R, byte: u8, action: Action)
    where
        R: Receiver,
    {
        match action {
            Action::InvalidSequence => {
                self.point = 0;
                receiver.invalid_sequence();
            },
            Action::EmitByte => {
                receiver.codepoint(byte as char);
            },
            Action::SetByte1 => {
                proof_assert!((self.point >> 6u32)@ == self.point@ / 64); // @creusot
                proof_assert!(((self.point >> 6u32) << 6u32)@ == self.point@); // @creusot
                proof_assert!((self.point >> 6u32) << 6u32 == self.point); // @creusot
                proof_assert!(self.point & 63u32 == 0u32); // @creusot
                proof_assert!(((byte & 63u8) as u32)@ == byte@ % 64); // @creusot
                proof_assert!(self.point | ((byte & 63u8) as u32) == self.point + ((byte & 63u8) as u32)); // @creusot
                let point = self.point | ((byte & CONTINUATION_MASK) as u32);
                let c = unsafe { char::from_u32_unchecked(point) };
                self.point = 0;

                receiver.codepoint(c);
            },
            Action::SetByte2 => {
                proof_assert!((self.point >> 12u32)@ == self.point@ / 4096); // @creusot
                proof_assert!(((self.point >> 12u32) << 12u32)@ == self.point@); // @creusot
                proof_assert!((self.point >> 12u32) << 12u32 == self.point); // @creusot
                proof_assert!(self.point & 4095u32 == 0u32); // @creusot
                proof_assert!((((byte & 63u8) as u32) << 6u32)@ == (byte@ % 64) * 64); // @creusot
                proof_assert!(self.point | (((byte & 63u8) as u32) << 6u32) == self.point + (((byte & 63u8) as u32) << 6u32)); // @creusot
                self.point |= ((byte & CONTINUATION_MASK) as u32) << 6;
            },
            Action::SetByte2Top => {
                self.point |= ((byte & 0b0001_1111) as u32) << 6;
            },
            Action::SetByte3 => {
                proof_assert!((self.point >> 18u32)@ == self.point@ / 262144); // @creusot
                proof_assert!(((self.point >> 18u32) << 18u32)@ == self.point@); // @creusot
                proof_assert!((self.point >> 18u32) << 18u32 == self.point); // @creusot
                proof_assert!(self.point & 262143u32 == 0u32); // @creusot
                proof_assert!((((byte & 63u8) as u32) << 12u32)@ == (byte@ % 64) * 4096); // @creusot
                proof_assert!(self.point | (((byte & 63u8) as u32) << 12u32) == self.point + (((byte & 63u8) as u32) << 12u32)); // @creusot
                self.point |= ((byte & CONTINUATION_MASK) as u32) << 12;
            },
            Action::SetByte3Top => {
                self.point |= ((byte & 0b0000_1111) as u32) << 12;
            },
            Action::SetByte4 => {
                self.point |= ((byte & 0b0000_0111) as u32) << 18;
            },
        }
    }
}

#[cfg(all(feature = "nightly", test))]
mod benches {
    extern crate std;
    extern crate test;

    use super::{Parser, Receiver};

    use self::test::{black_box, Bencher};

    static UTF8_DEMO: &[u8] = include_bytes!("../tests/UTF-8-demo.txt");

    impl Receiver for () {
        fn codepoint(&mut self, c: char) {
            black_box(c);
        }

        fn invalid_sequence(&mut self) {}
    }

    #[bench]
    fn parse_bench_utf8_demo(b: &mut Bencher) {
        let mut parser = Parser::new();

        b.iter(|| {
            for byte in UTF8_DEMO {
                parser.advance(&mut (), *byte);
            }
        })
    }

    #[bench]
    fn std_string_parse_utf8(b: &mut Bencher) {
        b.iter(|| {
            for c in std::str::from_utf8(UTF8_DEMO).unwrap().chars() {
                black_box(c);
            }
        });
    }
}
