//! Dotted decimal parser with the release's error precedence.

use creusot_std::prelude::*;

use crate::{Arc, Error, ObjectIdentifier, Result, encoder::Encoder};

extern_spec! {
    impl str {
        #[check(ghost)]
        #[ensures(result@ == self@.to_bytes())]
        fn as_bytes(&self) -> &[u8];
    }
}

#[logic(open(self))]
fn submit<const N: usize>(
    encoder: Encoder<N>,
    arc: Arc,
    outcome: Result<ObjectIdentifier<N>>,
) -> bool {
    pearlite! {
        (exists<next: Encoder<N>> encoder.arc_step(arc, Ok(next)) && next.finished(outcome)) ||
        (exists<err: Error> encoder.arc_step(arc, Err(err)) && outcome == Err(err))
    }
}

#[logic(open(self))]
#[variant(bytes.len() - offset)]
fn dotted(
    bytes: Seq<u8>,
    offset: Int,
    current: Option<Arc>,
    encoder: Encoder<39>,
    outcome: Result<ObjectIdentifier>,
) -> bool {
    pearlite! {
        if offset < 0 { false }
        else if offset >= bytes.len() {
            match current {
                Some(arc) => submit(encoder, arc, outcome),
                None => outcome == Err(Error::TrailingDot),
            }
        } else {
            let byte = bytes[offset];
            if 48 <= byte@ && byte@ <= 57 {
                let value = match current { Some(arc) => arc@, None => 0 };
                let next_value = value * 10 + byte@ - 48;
                if next_value > u32::MAX@ { outcome == Err(Error::ArcTooBig) }
                else {
                    exists<next: Arc> next@ == next_value &&
                        dotted(bytes, offset + 1, Some(next), encoder, outcome)
                }
            } else if byte@ == 46 {
                match current {
                    None => outcome == Err(Error::RepeatedDot),
                    Some(arc) => {
                        if offset + 1 == bytes.len() { outcome == Err(Error::TrailingDot) }
                        else {
                            (exists<next: Encoder<39>> encoder.arc_step(arc, Ok(next)) &&
                                dotted(bytes, offset + 1, None, next, outcome)) ||
                            (exists<err: Error> encoder.arc_step(arc, Err(err)) && outcome == Err(err))
                        }
                    }
                }
            } else { outcome == Err(Error::DigitExpected { actual: byte }) }
        }
    }
}

#[logic(open(self))]
fn new_result(bytes: Seq<u8>, outcome: Result<ObjectIdentifier>) -> bool {
    pearlite! {
        if bytes.len() == 0 { outcome == Err(Error::Empty) }
        else if bytes[0]@ < 48 || 57 < bytes[0]@ {
            outcome == Err(Error::DigitExpected { actual: bytes[0] })
        } else {
            exists<encoder: Encoder<39>> encoder.initialized() &&
                dotted(bytes, 0, None, encoder, outcome)
        }
    }
}

#[requires(offset@ <= bytes@.len() && encoder.valid())]
#[ensures(dotted(bytes@, offset@, current, encoder, result))]
#[check(terminates)]
#[variant(bytes@.len() - offset@)]
const fn parse_bytes(
    bytes: &[u8],
    offset: usize,
    current: Option<Arc>,
    encoder: Encoder<39>,
) -> Result<ObjectIdentifier> {
    if offset == bytes.len() {
        return match current {
            Some(arc) => submit_arc(encoder, arc),
            None => Err(Error::TrailingDot),
        };
    }

    let byte = bytes[offset];
    match byte {
        b'0'..=b'9' => {
            let digit = byte.saturating_sub(b'0');
            let arc = match current {
                Some(arc) => arc,
                None => 0,
            };
            let new_arc = match arc.checked_mul(10) {
                Some(arc) => match arc.checked_add(digit as Arc) {
                    Some(arc) => arc,
                    None => return Err(Error::ArcTooBig),
                },
                None => return Err(Error::ArcTooBig),
            };
            let answer = parse_bytes(bytes, offset + 1, Some(new_arc), encoder);
            proof_assert!(exists<next: Arc> next@ == new_arc@ &&
                dotted(bytes@, offset@ + 1, Some(next), encoder, answer));
            answer
        }
        b'.' => match current {
            Some(arc) => {
                if offset + 1 == bytes.len() {
                    return Err(Error::TrailingDot);
                }
                match encoder.arc(arc) {
                    Ok(next) => {
                        let answer = parse_bytes(bytes, offset + 1, None, next);
                        proof_assert!(exists<candidate: Encoder<39>>
                            encoder.arc_step(arc, Ok(candidate)) &&
                            dotted(bytes@, offset@ + 1, None, candidate, answer));
                        answer
                    }
                    Err(err) => Err(err),
                }
            }
            None => Err(Error::RepeatedDot),
        },
        actual => Err(Error::DigitExpected { actual }),
    }
}

#[requires(encoder.valid())]
#[ensures(submit(encoder, arc, result))]
#[check(terminates)]
const fn submit_arc<const N: usize>(encoder: Encoder<N>, arc: Arc) -> Result<ObjectIdentifier<N>> {
    match encoder.arc(arc) {
        Ok(next) => {
            let answer = next.finish();
            proof_assert!(exists<candidate: Encoder<N>>
                encoder.arc_step(arc, Ok(candidate)) && candidate.finished(answer));
            answer
        }
        Err(err) => Err(err),
    }
}

impl ObjectIdentifier {
    #[ensures(new_result(text@.to_bytes(), result))]
    #[check(terminates)]
    pub const fn new(text: &str) -> Result<Self> {
        let bytes = text.as_bytes();
        if bytes.is_empty() {
            return Err(Error::Empty);
        }
        match bytes[0] {
            b'0'..=b'9' => {
                let encoder = Encoder::new();
                let answer = parse_bytes(bytes, 0, None, encoder);
                proof_assert!(exists<candidate: Encoder<39>> candidate.initialized() &&
                    dotted(bytes@, 0, None, candidate, answer));
                answer
            }
            actual => Err(Error::DigitExpected { actual }),
        }
    }
}

#[logic(open(self))]
fn pushed<const N: usize>(
    oid: ObjectIdentifier<N>, arc: Arc, outcome: Result<ObjectIdentifier<N>>,
) -> bool {
    pearlite! {
        exists<encoder: Encoder<N>> encoder.body_for(oid) && encoder.valid() &&
            submit(encoder, arc, outcome)
    }
}

impl<const N: usize> ObjectIdentifier<N> {
    #[requires(0 < N@ && self.ber.length@ <= N@)]
    #[ensures(pushed(self, arc, result))]
    #[check(terminates)]
    pub const fn push_arc(self, arc: Arc) -> Result<Self> {
        let encoder = Encoder::extend(self);
        let answer = submit_arc(encoder, arc);
        proof_assert!(exists<candidate: Encoder<N>> candidate.body_for(self) &&
            candidate.valid() && submit(candidate, arc, answer));
        answer
    }
}

#[logic(open(self))]
#[variant(arcs.len() - offset)]
fn from_sequence(
    arcs: Seq<Arc>,
    offset: Int,
    encoder: Encoder<39>,
    outcome: Result<ObjectIdentifier>,
) -> bool {
    pearlite! {
        if offset < 0 { false }
        else if offset >= arcs.len() { encoder.finished(outcome) }
        else {
            let arc = arcs[offset];
            (exists<next: Encoder<39>> encoder.arc_step(arc, Ok(next)) &&
                from_sequence(arcs, offset + 1, next, outcome)) ||
            (exists<err: Error> encoder.arc_step(arc, Err(err)) && outcome == Err(err))
        }
    }
}

#[logic(open(self))]
fn encoded_arcs(arcs: Seq<Arc>, outcome: Result<ObjectIdentifier>) -> bool {
    pearlite! {
        exists<encoder: Encoder<39>> encoder.initialized() &&
            from_sequence(arcs, 0, encoder, outcome)
    }
}

#[requires(offset@ <= arcs@.len() && encoder.valid())]
#[ensures(from_sequence(arcs@, offset@, encoder, result))]
#[check(terminates)]
#[variant(arcs@.len() - offset@)]
fn encode_arcs(arcs: &[Arc], offset: usize, encoder: Encoder<39>) -> Result<ObjectIdentifier> {
    if offset == arcs.len() {
        return encoder.finish();
    }

    let arc = arcs[offset];
    match encoder.arc(arc) {
        Ok(next) => {
            let answer = encode_arcs(arcs, offset + 1, next);
            proof_assert!(exists<candidate: Encoder<39>> encoder.arc_step(arc, Ok(candidate)) &&
                from_sequence(arcs@, offset@ + 1, candidate, answer));
            answer
        }
        Err(err) => Err(err),
    }
}

impl ObjectIdentifier {
    #[ensures(encoded_arcs(arcs@, result))]
    #[check(terminates)]
    pub fn from_arc_slice(arcs: &[Arc]) -> Result<Self> {
        let encoder = Encoder::new();
        let answer = encode_arcs(arcs, 0, encoder);
        proof_assert!(exists<candidate: Encoder<39>> candidate.initialized() &&
            from_sequence(arcs@, 0, candidate, answer));
        answer
    }
}

impl core::str::FromStr for ObjectIdentifier {
    type Err = Error;

    #[ensures(new_result(text@.to_bytes(), result))]
    fn from_str(text: &str) -> Result<Self> {
        Self::new(text)
    }
}

impl ObjectIdentifier {
    #[requires(forall<err: Error> !new_result(text@.to_bytes(), Err(err)))]
    #[ensures(new_result(text@.to_bytes(), Ok(result)))]
    pub const fn new_unwrap(text: &str) -> Self {
        match Self::new(text) {
            Ok(oid) => oid,
            Err(err) => {
                #[cfg(creusot)]
                {
                    proof_assert!(!new_result(text@.to_bytes(), Err(err)));
                    unreachable!()
                }
                #[cfg(not(creusot))]
                err.panic()
            }
        }
    }
}
