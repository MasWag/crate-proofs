//! OID encoder with `const` support.

use crate::{
    Arc, Buffer, Error, ObjectIdentifier, Result,
};

use creusot_std::prelude::*;
const ARC_MAX_FIRST: Arc = 2;
const ARC_MAX_SECOND: Arc = 39;

/// BER/DER encoder.
#[derive(Copy, core::clone::Clone)]
pub(crate) struct Encoder<const MAX_SIZE: usize> {
    /// Current state.
    pub(crate) state: State,

    /// Bytes of the OID being BER-encoded in-progress.
    pub(crate) bytes: [u8; MAX_SIZE],

    /// Current position within the byte buffer.
    pub(crate) cursor: usize,
}

/// Current state of the encoder.
#[derive(Copy, core::clone::Clone)]
pub(crate) enum State {
    /// Initial state - no arcs yet encoded.
    Initial,

    /// First arc has been supplied and stored as the wrapped [`Arc`].
    FirstArc(Arc),

    /// Encoding base 128 body of the OID.
    Body,
}

impl<const MAX_SIZE: usize> Encoder<MAX_SIZE> {
    /// Create a new encoder initialized to an empty default state.
    #[requires(MAX_SIZE@ > 0)]
    #[ensures(result.initialized())]
    #[check(terminates)]
    pub(crate) const fn new() -> Self {
        Self {
            state: State::Initial,
            bytes: [0u8; MAX_SIZE],
            cursor: 0,
        }
    }

    /// Extend an existing OID.
    #[requires(0 < MAX_SIZE@ && oid.ber.length@ <= MAX_SIZE@)]
    #[ensures(result.valid() && result.body_for(oid))]
    #[check(terminates)]
    pub(crate) const fn extend(oid: ObjectIdentifier<MAX_SIZE>) -> Self {
        Self {
            state: State::Body,
            bytes: oid.ber.bytes,
            cursor: oid.ber.length as usize,
        }
    }

    /// Encode an [`Arc`] as base 128 into the internal buffer.
    #[requires(self.valid())]
    #[ensures(self.arc_step(arc, result))]
    #[check(terminates)]
    pub(crate) const fn arc(mut self, arc: Arc) -> Result<Self> {
        match self.state {
            State::Initial => {
                if arc > ARC_MAX_FIRST {
                    return Err(Error::ArcInvalid { arc });
                }

                self.state = State::FirstArc(arc);
                Ok(self)
            }
            State::FirstArc(first_arc) => {
                if arc > ARC_MAX_SECOND {
                    return Err(Error::ArcInvalid { arc });
                }

                self.state = State::Body;
                self.bytes[0] = checked_add!(
                    checked_mul!(checked_add!(ARC_MAX_SECOND, 1), first_arc),
                    arc
                ) as u8;
                self.cursor = 1;
                Ok(self)
            }
            State::Body => self.encode_base128(arc),
        }
    }

    /// Finish encoding an OID.
    #[requires(self.valid())]
    #[ensures(self.finished(result))]
    #[check(terminates)]
    pub(crate) const fn finish(self) -> Result<ObjectIdentifier<MAX_SIZE>> {
        if self.cursor == 0 {
            return Err(Error::Empty);
        }

        proof_assert!(self.cursor@ % 256 <= self.cursor@);
        let ber = Buffer {
            bytes: self.bytes,
            length: (self.cursor % 256) as u8,
        };

        Ok(ObjectIdentifier { ber })
    }

    /// Encode base 128.
    #[requires(self.valid() && self.state == State::Body)]
    #[ensures(self.body_step(arc, result))]
    #[check(terminates)]
    const fn encode_base128(mut self, arc: Arc) -> Result<Self> {
        let nbytes = base128_len(arc);
        let end_pos = checked_add!(self.cursor, nbytes);

        if end_pos > MAX_SIZE {
            return Err(Error::Length);
        }

        #[cfg(creusot)]
        let start = snapshot!(self.cursor@);
        #[cfg(creusot)]
        let initial = snapshot!(self.bytes@);
        let mut i = 0;
        #[invariant(0 <= i@ && i@ <= nbytes@)]
        #[invariant(self.cursor@ == *start + i@)]
        #[invariant(forall<j: Int> *start <= j && j < self.cursor@ ==>
            self.bytes@[j]@ == radix_byte(arc@, j - *start, nbytes@))]
        #[invariant(forall<j: Int> 0 <= j && j < MAX_SIZE@ &&
            (j < *start || self.cursor@ <= j) ==> self.bytes@[j] == (*initial)[j])]
        #[variant(nbytes@ - i@)]
        while i < nbytes {
            // TODO(tarcieri): use `?` when stable in `const fn`
            self.bytes[self.cursor] = match base128_byte(arc, i, nbytes) {
                Ok(byte) => byte,
                Err(e) => return Err(e),
            };
            self.cursor = checked_add!(self.cursor, 1);
            i = checked_add!(i, 1);
        }

        Ok(self)
    }
}

/// Compute the length of an arc when encoded in base 128.
#[ensures(result@ == radix_len(arc@))]
#[check(terminates)]
const fn base128_len(arc: Arc) -> usize {
    match arc {
        0..=0x7f => 1,              // up to 7 bits
        0x80..=0x3fff => 2,         // up to 14 bits
        0x4000..=0x1fffff => 3,     // up to 21 bits
        0x200000..=0x0fffffff => 4, // up to 28 bits
        _ => 5,
    }
}

/// Compute the big endian base 128 encoding of the given [`Arc`] at the given byte.
#[requires(pos@ < total@ && total@ <= 5)]
#[ensures(match result { Ok(byte) => byte@ == radix_byte(arc@, pos@, total@), Err(_) => false })]
#[check(terminates)]
const fn base128_byte(arc: Arc, pos: usize, total: usize) -> Result<u8> {
    debug_assert!(pos < total);
    let last_byte = checked_add!(pos, 1) == total;
    let mask = if last_byte { 0 } else { 0b10000000 };
    let exponent = checked_sub!(checked_sub!(total, pos), 1);
    let divisor = match exponent {
        0 => 1,
        1 => 128,
        2 => 16384,
        3 => 2097152,
        _ => 268435456,
    };
    Ok(((arc / divisor) % 128) as u8 + mask)
}


#[logic(open(crate))]
pub(crate) fn radix_len(arc: Int) -> Int {
    pearlite! {
        if arc < 128 { 1 }
        else if arc < 16384 { 2 }
        else if arc < 2097152 { 3 }
        else if arc < 268435456 { 4 }
        else { 5 }
    }
}

#[logic(open(crate))]
pub(crate) fn radix_byte(arc: Int, pos: Int, total: Int) -> Int {
    pearlite! {
        let exponent = total - pos - 1;
        let divisor = if exponent == 0 { 1 }
            else if exponent == 1 { 128 }
            else if exponent == 2 { 16384 }
            else if exponent == 3 { 2097152 }
            else { 268435456 };
        (arc / divisor) % 128 + if pos + 1 == total { 0 } else { 128 }
    }
}

impl<const N: usize> Encoder<N> {
    #[logic(open(crate))]
    pub(crate) fn valid(self) -> bool {
        pearlite! {
            0 < N@ && self.bytes@.len() == N@ && self.cursor@ <= N@ &&
            match self.state {
                State::Initial => self.cursor@ == 0,
                State::FirstArc(first) => first@ <= 2 && self.cursor@ == 0,
                State::Body => true,
            }
        }
    }

    #[logic(open(crate))]
    pub(crate) fn initialized(self) -> bool {
        pearlite! {
            self.valid() && self.state == State::Initial &&
            forall<i: Int> 0 <= i && i < N@ ==> self.bytes@[i]@ == 0
        }
    }

    #[logic(open(crate))]
    pub(crate) fn body_for(self, oid: ObjectIdentifier<N>) -> bool {
        pearlite! {
            self.state == State::Body &&
            self.bytes@ == oid.ber.bytes@ && self.cursor@ == oid.ber.length@
        }
    }

    #[logic(open(crate))]
    pub(crate) fn arc_step(self, arc: Arc, outcome: Result<Self>) -> bool {
        pearlite! {
            match self.state {
                State::Initial => {
                    if arc@ > 2 { outcome == Err(Error::ArcInvalid { arc }) }
                    else {
                        match outcome {
                            Ok(next) => next.valid() && next.state == State::FirstArc(arc) &&
                                         next.bytes@ == self.bytes@,
                            Err(_) => false,
                        }
                    }
                }
                State::FirstArc(first) => {
                    if arc@ > 39 { outcome == Err(Error::ArcInvalid { arc }) }
                    else {
                        match outcome {
                            Ok(next) => next.valid() && next.state == State::Body &&
                                next.cursor@ == 1 && next.bytes@[0]@ == first@ * 40 + arc@ &&
                                (forall<i: Int> 1 <= i && i < N@ ==>
                                    next.bytes@[i] == self.bytes@[i]),
                            Err(_) => false,
                        }
                    }
                }
                State::Body => self.body_step(arc, outcome),
            }
        }
    }

    #[logic(open(crate))]
    pub(crate) fn body_step(self, arc: Arc, outcome: Result<Self>) -> bool {
        pearlite! {
            let width = radix_len(arc@);
            let end = self.cursor@ + width;
            if end > usize::MAX@ { outcome == Err(Error::Overflow) }
            else if end > N@ { outcome == Err(Error::Length) }
            else {
                match outcome {
                    Ok(next) => next.valid() && next.state == State::Body && next.cursor@ == end &&
                        (forall<i: Int> self.cursor@ <= i && i < end ==>
                            next.bytes@[i]@ == radix_byte(arc@, i - self.cursor@, width)) &&
                        (forall<i: Int> 0 <= i && i < N@ && (i < self.cursor@ || end <= i) ==>
                            next.bytes@[i] == self.bytes@[i]),
                    Err(_) => false,
                }
            }
        }
    }

    #[logic(open(crate))]
    pub(crate) fn finished(self, outcome: Result<ObjectIdentifier<N>>) -> bool {
        pearlite! {
            if self.cursor@ == 0 { outcome == Err(Error::Empty) }
            else {
                match outcome {
                    Ok(oid) => oid.ber.length@ == self.cursor@ % 256 &&
                        oid.ber.bytes@ == self.bytes@ && oid.ber.length@ <= N@,
                    Err(_) => false,
                }
            }
        }
    }
}
