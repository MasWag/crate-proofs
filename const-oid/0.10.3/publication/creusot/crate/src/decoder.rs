use crate::{Arc, Buffer, Error, ObjectIdentifier, Result, encoder::{Encoder, State}};
use creusot_std::prelude::*;

/// Mathematical interpretation of a tail arc, before narrowing to u32.
#[logic(open)]
pub fn digit(byte: Int) -> Int {
    pearlite! { byte % 128 }
}

/// Scans from a position in a tail, stopping at the first finite result.
/// The pair records the unbounded arc value and the first unconsumed byte.
#[logic(open)]
#[variant(bytes.len() - pos)]
pub fn tail_at(
    bytes: Seq<u8>,
    pos: Int,
    prefix: Int,
    pending: bool,
) -> Result<Option<(Int, Int)>> {
    pearlite! {
        if pos >= bytes.len() {
            if pending { Err(Error::Base128) } else { Ok(None) }
        } else {
            let byte = bytes[pos]@;
            let value = 128 * prefix + digit(byte);
            if value > 4294967295 {
                Err(Error::ArcTooBig)
            } else if byte < 128 {
                Ok(Some((value, pos + 1)))
            } else {
                tail_at(bytes, pos + 1, value, true)
            }
        }
    }
}

/// Interprets the entire tail as a sequence of terminated base-128 arcs.
/// Reset the fold after each terminator and report the first malformed arc.
#[logic(open)]
#[variant(bytes.len() - pos)]
pub fn tails_status(bytes: Seq<u8>, pos: Int, prefix: Int, pending: bool) -> Result<()> {
    pearlite! {
        if pos >= bytes.len() {
            if pending { Err(Error::Base128) } else { Ok(()) }
        } else {
            let byte = bytes[pos]@;
            let value = 128 * prefix + digit(byte);
            if value > 4294967295 {
                Err(Error::ArcTooBig)
            } else if byte < 128 {
                tails_status(bytes, pos + 1, 0, false)
            } else {
                tails_status(bytes, pos + 1, value, true)
            }
        }
    }
}

/// Values at the terminators of successive tails. For malformed inputs
/// use tails_status to distinguish exhaustion from an error.
#[logic(open)]
#[variant(bytes.len() - pos)]
pub fn tail_values(bytes: Seq<u8>, pos: Int, prefix: Int) -> Seq<Int> {
    pearlite! {
        if pos >= bytes.len() {
            Seq::empty()
        } else {
            let byte = bytes[pos]@;
            let value = 128 * prefix + digit(byte);
            if byte < 128 {
                Seq::singleton(value).concat(tail_values(bytes, pos + 1, 0))
            } else {
                tail_values(bytes, pos + 1, value)
            }
        }
    }
}

#[logic(open)]
pub fn binary_status(bytes: Seq<u8>) -> Result<()> {
    pearlite! {
        if bytes.len() == 0 {
            Err(Error::Empty)
        } else if bytes[0]@ >= 120 {
            let byte = bytes[0]@;
            let arc = if byte < 160 { 3u32 }
                else if byte < 200 { 4u32 }
                else if byte < 240 { 5u32 }
                else { 6u32 };
            Err(Error::ArcInvalid { arc })
        } else {
            tails_status(bytes, 1, 0, false)
        }
    }
}

#[logic(open)]
fn width_bound(width: Int) -> Int {
    pearlite! {
        if width <= 0 { 1 }
        else if width == 1 { 128 }
        else if width == 2 { 16384 }
        else if width == 3 { 2097152 }
        else if width == 4 { 268435456 }
        else { 4294967296 }
    }
}

/// Tail branch of the release's Arcs::try_next, with the offset and count
/// combined in a single cursor and the fold checked in a widened integer.
#[requires(pos@ <= bytes@.len())]
#[ensures(match result {
    Ok(Some((value, end))) =>
        pos@ < end@ && end@ <= bytes@.len() &&
        crate::encoder::radix_len(value@) <= end@ - pos@ &&
        tail_at(bytes@, pos@, 0, false) == Ok(Some((value@, end@))) &&
        tail_values(bytes@, pos@, 0) ==
            Seq::singleton(value@).concat(tail_values(bytes@, end@, 0)) &&
        tails_status(bytes@, pos@, 0, false) == tails_status(bytes@, end@, 0, false),
    Ok(None) =>
        pos@ == bytes@.len() && tail_at(bytes@, pos@, 0, false) == Ok(None) &&
        tails_status(bytes@, pos@, 0, false) == Ok(()) && tail_values(bytes@, pos@, 0) == Seq::empty(),
    Err(err) =>
        tail_at(bytes@, pos@, 0, false) == Err(err) &&
        tails_status(bytes@, pos@, 0, false) == Err(err),
})]
#[check(terminates)]
pub fn decode_tail(bytes: &[u8], pos: usize) -> Result<Option<(Arc, usize)>> {
    let mut cursor = pos;
    let mut prefix: Arc = 0;

    #[invariant(pos@ <= cursor@ && cursor@ <= bytes@.len())]
    #[invariant(prefix@ < width_bound(cursor@ - pos@))]
    #[invariant(tail_at(bytes@, pos@, 0, false) ==
        tail_at(bytes@, cursor@, prefix@, cursor != pos))]
    #[invariant(tails_status(bytes@, pos@, 0, false) ==
        tails_status(bytes@, cursor@, prefix@, cursor != pos))]
    #[invariant(tail_values(bytes@, pos@, 0) == tail_values(bytes@, cursor@, prefix@))]
    #[variant(bytes@.len() - cursor@)]
    while cursor < bytes.len() {
        let byte = bytes[cursor];
        let low = byte % 128;
        let value = (prefix as u64) * 128 + low as u64;
        if value > u32::MAX as u64 {
            return Err(Error::ArcTooBig);
        }
        proof_assert!(value@ < width_bound(cursor@ - pos@ + 1));
        prefix = value as Arc;
        cursor += 1;
        if byte < 128 {
            proof_assert!(crate::encoder::radix_len(prefix@) <= cursor@ - pos@);
            return Ok(Some((prefix, cursor)));
        }
    }

    if cursor == pos {
        Ok(None)
    } else {
        Err(Error::Base128)
    }
}

/// Sized-reference adapter for the release ObjectIdentifierRef slice DST.
/// It preserves the source slice of a successful validation.
pub struct ValidatedBytes<'a> {
    bytes: &'a [u8],
}

impl<'a> ValidatedBytes<'a> {
    #[logic(open(self))]
    pub fn octets(self) -> Seq<u8> {
        pearlite! { self.bytes@ }
    }

    #[ensures(match result {
        Ok(value) => value.octets() == bytes@ && binary_status(bytes@) == Ok(()),
        Err(err) => binary_status(bytes@) == Err(err),
    })]
    #[check(terminates)]
    pub fn from_bytes(bytes: &'a [u8]) -> Result<Self> {
        if bytes.is_empty() {
            return Err(Error::Empty);
        }

        let first = bytes[0] as Arc / 40;
        if first > 2 {
            return Err(Error::ArcInvalid { arc: first });
        }

        // Both root iterator steps use the same already-validated byte.
        let mut cursor = 1usize;
        #[invariant(1 <= cursor@ && cursor@ <= bytes@.len())]
        #[invariant(binary_status(bytes@) == tails_status(bytes@, cursor@, 0, false))]
        #[variant(bytes@.len() - cursor@)]
        loop {
            match decode_tail(bytes, cursor) {
                Ok(Some((_, end))) => cursor = end,
                Ok(None) => return Ok(Self { bytes }),
                Err(err) => return Err(err),
            }
        }
    }

    #[ensures(result@ == self.octets())]
    #[check(terminates)]
    pub fn as_bytes(&self) -> &[u8] {
        self.bytes
    }
}

impl ValidatedBytes<'_> {
    #[requires(binary_status(self.octets()) == Ok(()))]
    #[requires(self.octets().len() < usize::MAX@)]
    #[ensures(result@ == 2 + tail_values(self.octets(), 1, 0).len())]
    #[check(terminates)]
    pub fn len(&self) -> usize {
        let bytes = self.bytes;
        let mut count = 2usize;
        let mut cursor = 1usize;
        #[invariant(1 <= cursor@ && cursor@ <= bytes@.len())]
        #[invariant(count@ <= cursor@ + 1)]
        #[invariant(tails_status(bytes@, cursor@, 0, false) == Ok(()))]
        #[invariant(count@ + tail_values(bytes@, cursor@, 0).len() ==
            2 + tail_values(bytes@, 1, 0).len())]
        #[variant(bytes@.len() - cursor@)]
        loop {
            match decode_tail(bytes, cursor) {
                Ok(Some((_, end))) => {
                    cursor = end;
                    count += 1;
                }
                Ok(None) => return count,
                Err(_) => unreachable!(),
            }
        }
    }

    #[requires(binary_status(self.octets()) == Ok(()))]
    #[ensures(if index@ == 0 {
        exists<value: Arc> result == Some(value) && value@ == self.octets()[0]@ / 40
    } else if index@ == 1 {
        exists<value: Arc> result == Some(value) && value@ == self.octets()[0]@ % 40
    } else {
        let values = tail_values(self.octets(), 1, 0);
        match result {
            Some(value) => index@ - 2 < values.len() && value@ == values[index@ - 2],
            None => index@ - 2 >= values.len(),
        }
    })]
    #[check(terminates)]
    pub fn arc(&self, index: usize) -> Option<Arc> {
        let bytes = self.bytes;
        let root = bytes[0] as Arc;
        if index == 0 {
            return Some(root / 40);
        }
        if index == 1 {
            return Some(root % 40);
        }

        let mut cursor = 1usize;
        let mut remaining = index - 2;
        #[invariant(1 <= cursor@ && cursor@ <= bytes@.len())]
        #[invariant(tails_status(bytes@, cursor@, 0, false) == Ok(()))]
        #[invariant((remaining@ < tail_values(bytes@, cursor@, 0).len()) ==
            (index@ - 2 < tail_values(bytes@, 1, 0).len()))]
        #[invariant(remaining@ < tail_values(bytes@, cursor@, 0).len() ==>
            tail_values(bytes@, cursor@, 0)[remaining@] == tail_values(bytes@, 1, 0)[index@ - 2])]
        #[variant(bytes@.len() - cursor@)]
        loop {
            match decode_tail(bytes, cursor) {
                Ok(Some((value, end))) => {
                    if remaining == 0 {
                        return Some(value);
                    }
                    remaining -= 1;
                    cursor = end;
                }
                Ok(None) => return None,
                Err(_) => unreachable!(),
            }
        }
    }
}

#[logic(open(crate))]
pub(crate) fn owned_result<const N: usize>(
    bytes: Seq<u8>,
    outcome: Result<ObjectIdentifier<N>>,
) -> bool {
    pearlite! {
        match outcome {
            Ok(oid) => binary_status(bytes) == Ok(()) && bytes.len() <= N@ &&
                oid.ber.length@ == bytes.len() % 256 &&
                oid.ber.bytes@.len() == N@ &&
                oid.ber.bytes@.subsequence(0, bytes.len()) == bytes &&
                (forall<i: Int> bytes.len() <= i && i < N@ ==> oid.ber.bytes@[i] == 0u8),
            Err(err) => binary_status(bytes) == Err(err) ||
                (binary_status(bytes) == Ok(()) && bytes.len() > N@ && err == Error::Length),
        }
    }
}

impl ObjectIdentifier {
    #[ensures(owned_result(bytes@, result))]
    #[check(terminates)]
    pub fn from_bytes(bytes: &[u8]) -> Result<Self> {
        Self::from_bytes_sized(bytes)
    }
}

impl<const N: usize> ObjectIdentifier<N> {
    #[ensures(owned_result(bytes@, result))]
    #[check(terminates)]
    pub fn from_bytes_sized(bytes: &[u8]) -> Result<Self> {
        let validated = match ValidatedBytes::from_bytes(bytes) {
            Ok(value) => value,
            Err(err) => return Err(err),
        };
        let source = validated.as_bytes();
        let len = source.len();
        if len > N {
            return Err(Error::Length);
        }

        let mut storage = [0u8; N];
        let mut i = 0usize;
        #[invariant(i@ <= len@)]
        #[invariant(forall<j: Int> 0 <= j && j < i@ ==> storage@[j] == source@[j])]
        #[invariant(forall<j: Int> i@ <= j && j < N@ ==> storage@[j] == 0u8)]
        #[variant(len@ - i@)]
        while i < len {
            storage[i] = source[i];
            i += 1;
        }

        proof_assert!(storage@.subsequence(0, len@).ext_eq(source@));
        let length = (len % 256) as u8;
        proof_assert!(length@ == len@ % 256);
        Ok(Self { ber: Buffer { bytes: storage, length } })
    }
}


/// Encodes the first count tail values, starting with the packed root.
#[logic(open(self))]
#[variant(count)]
fn encode_prefix<const N: usize>(
    tails: Seq<Int>,
    count: Int,
    encoder: Encoder<N>,
    oid: ObjectIdentifier<N>,
) -> bool {
    pearlite! {
        if count <= 0 {
            encoder.finished(Ok(oid))
        } else {
            exists<arc: Arc, next: Encoder<N>>
                arc@ == tails[0] && encoder.body_step(arc, Ok(next)) &&
                encode_prefix(tails.tail(), count - 1, next, oid)
        }
    }
}

#[requires(cursor@ <= bytes@.len() && bytes@.len() <= N@)]
#[requires(tails_status(bytes@, cursor@, 0, false) == Ok(()))]
#[requires(count@ <= tail_values(bytes@, cursor@, 0).len())]
#[requires(encoder.valid() && encoder.state == State::Body &&
    0 < encoder.cursor@ && encoder.cursor@ <= cursor@)]
#[ensures(match result {
    Some(oid) => encode_prefix(tail_values(bytes@, cursor@, 0), count@, encoder, oid),
    None => false,
})]
#[check(terminates)]
fn encode_parent_tails<const N: usize>(
    bytes: &[u8],
    cursor: usize,
    count: usize,
    encoder: Encoder<N>,
) -> Option<ObjectIdentifier<N>> {
    let mut cursor_now = cursor;
    let mut remaining = count;
    let mut current = encoder;
    #[invariant(cursor_now@ <= bytes@.len())]
    #[invariant(tails_status(bytes@, cursor_now@, 0, false) == Ok(()))]
    #[invariant(remaining@ <= tail_values(bytes@, cursor_now@, 0).len())]
    #[invariant(current.valid() && current.state == State::Body &&
        0 < current.cursor@ && current.cursor@ <= cursor_now@)]
    #[invariant(forall<oid: ObjectIdentifier<N>>
        encode_prefix(tail_values(bytes@, cursor_now@, 0), remaining@, current, oid) ==>
        encode_prefix(tail_values(bytes@, cursor@, 0), count@, encoder, oid))]
    #[variant(remaining@)]
    while remaining > 0 {
        let (value, end) = match decode_tail(bytes, cursor_now) {
            Ok(Some(pair)) => pair,
            _ => return None,
        };
        let next = match current.arc(value) {
            Ok(next) => next,
            Err(_) => return None,
        };
        proof_assert!(tail_values(bytes@, cursor_now@, 0)[0] == value@);
        proof_assert!(tail_values(bytes@, cursor_now@, 0).tail()
            .ext_eq(tail_values(bytes@, end@, 0)));
        proof_assert!(current.body_step(value, Ok(next)));
        proof_assert!(forall<oid: ObjectIdentifier<N>>
            encode_prefix(tail_values(bytes@, end@, 0), remaining@ - 1, next, oid) ==>
            exists<arc: Arc, candidate: Encoder<N>>
                arc@ == tail_values(bytes@, cursor_now@, 0)[0] &&
                current.body_step(arc, Ok(candidate)) &&
                encode_prefix(tail_values(bytes@, cursor_now@, 0).tail(),
                              remaining@ - 1, candidate, oid));

        current = next;
        cursor_now = end;
        remaining -= 1;
    }

    match current.finish() {
        Ok(oid) => Some(oid),
        Err(_) => None,
    }
}

#[logic(open(self))]
fn parent_result<const N: usize>(
    bytes: Seq<u8>,
    outcome: Option<ObjectIdentifier<N>>,
) -> bool {
    pearlite! {
        let tails = tail_values(bytes, 1, 0);
        if tails.len() == 0 { outcome == None }
        else {
            match outcome {
                Some(oid) =>
                    exists<encoder: Encoder<N>>
                        encoder.valid() && encoder.state == State::Body &&
                        encoder.cursor@ == 1 && encoder.bytes@[0] == bytes[0] &&
                        (forall<i: Int> 1 <= i && i < N@ ==> encoder.bytes@[i] == 0u8) &&
                        encode_prefix(tails, tails.len() - 1, encoder, oid),
                None => false,
            }
        }
    }
}

impl<const N: usize> ObjectIdentifier<N> {
    #[requires(self.ber.length@ <= N@)]
    #[requires(binary_status(self.ber.bytes@.subsequence(0, self.ber.length@)) == Ok(()))]
    #[ensures(parent_result(self.ber.bytes@.subsequence(0, self.ber.length@), result))]
    #[check(terminates)]
    pub fn parent(&self) -> Option<Self> {
        let bytes = self.as_bytes();
        let root = bytes[0] as Arc;
        assert!(root < 120, "OID malformed");
        let validated = ValidatedBytes { bytes };
        let len = validated.len();
        if len == 2 {
            return None;
        }
        let encoder = Encoder::new();
        let encoder = match encoder.arc(root / 40) {
            Ok(next) => next,
            Err(_) => return None,
        };
        let encoder = match encoder.arc(root % 40) {
            Ok(next) => next,
            Err(_) => return None,
        };
        let answer = encode_parent_tails(bytes, 1, len - 3, encoder);
        proof_assert!(match answer {
            Some(oid) => exists<candidate: Encoder<N>>
                candidate.valid() && candidate.state == State::Body &&
                candidate.cursor@ == 1 && candidate.bytes@[0] == bytes@[0] &&
                (forall<i: Int> 1 <= i && i < N@ ==> candidate.bytes@[i] == 0u8) &&
                encode_prefix(tail_values(bytes@, 1, 0), tail_values(bytes@, 1, 0).len() - 1,
                              candidate, oid),
            None => false,
        });
        answer
    }
}
