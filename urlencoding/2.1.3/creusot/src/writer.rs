//! Streaming encoder with a modeled observation of chunk requests.
#[cfg(creusot)]
use crate::encode::{escape, safe};
use crate::encode::{hex_digit, is_safe};
use creusot_std::prelude::*;

pub type Requests<E> = Seq<(Int, Int, Seq<u8>, Result<(), E>)>;

/// A sink that models each attempted chunk and its returned result.
pub trait ChunkSink {
    type Error;

    #[logic]
    fn requests(self) -> Requests<Self::Error>;

    #[ensures((^self).requests() == self.requests()
        .push_back(((*coordinates).0, (*coordinates).1, chunk@.to_bytes(), result)))]
    fn write(&mut self, chunk: &str, coordinates: Snapshot<(Int, Int)>) -> Result<(), Self::Error>;
}

#[logic(open)]
pub fn safe_run(data: Seq<u8>, start: Int, end: Int) -> bool {
    pearlite! { forall<i: Int> start <= i && i < end ==> safe(data[i]) }
}

#[logic(open)]
pub fn scheduled_chunk(data: Seq<u8>, start: Int, end: Int, bytes: Seq<u8>) -> bool {
    pearlite! {
        0 <= start && start < end && end <= data.len()
        && if safe(data[start]) {
            (start == 0 || !safe(data[start - 1]))
            && safe_run(data, start, end)
            && (end == data.len() || !safe(data[end]))
            && bytes == data.subsequence(start, end)
        } else {
            end == start + 1 && bytes == escape(data[start])
        }
    }
}

#[logic(open)]
pub fn trace_prefix<E>(
    data: Seq<u8>,
    before: Requests<E>,
    after: Requests<E>,
    consumed: Int,
    status: Result<(), E>,
) -> bool {
    pearlite! {
        before.len() <= after.len()
        && (forall<i: Int> 0 <= i && i < before.len() ==> before[i] == after[i])
        && (if before.len() == after.len() {
            consumed == 0 && status == Ok(())
        } else {
            consumed == after[after.len() - 1].1 && after[after.len() - 1].3 == status
        })
        && (forall<i: Int> before.len() <= i && i < after.len() ==>
            scheduled_chunk(data, after[i].0, after[i].1, after[i].2)
            && after[i].0 == (if i == before.len() { 0 } else { after[i - 1].1 })
            && (i < after.len() - 1 ==> after[i].3 == Ok(())))
    }
}

#[logic(opaque)]
#[requires(trace_prefix(data, before, after, start, Ok(())))]
#[requires(scheduled_chunk(data, start, end, bytes))]
#[ensures(result)]
#[ensures(trace_prefix(data, before, after.push_back((start, end, bytes, status)), end, status))]
fn extend_trace<E>(
    data: Seq<u8>,
    before: Requests<E>,
    after: Requests<E>,
    start: Int,
    end: Int,
    bytes: Seq<u8>,
    status: Result<(), E>,
) -> bool {
    true
}

#[requires(start@ <= data@.len())]
#[ensures(start@ <= result@ && result@ <= data@.len())]
#[ensures(safe_run(data@, start@, result@))]
#[ensures(result@ < data@.len() ==> !safe(data@[result@]))]
fn safe_run_end(data: &[u8], start: usize) -> usize {
    let mut end = start;
    #[invariant(start@ <= end@ && end@ <= data@.len())]
    #[invariant(safe_run(data@, start@, end@))]
    while end < data.len() && is_safe(data[end]) {
        end += 1;
    }
    end
}

#[requires(!safe(byte))]
#[ensures(result@ == escape(byte))]
#[ensures(forall<i: Int> 0 <= i && i < result@.len() ==> result@[i]@ < 128)]
fn triplet(byte: u8) -> [u8; 3] {
    let high = hex_digit(byte / 16);
    let low = hex_digit(byte % 16);
    let result = [b'%', high, low];
    proof_assert!(result@.ext_eq(escape(byte)));
    result
}

#[requires(forall<i: Int> 0 <= i && i < chunk@.len() ==> chunk@[i]@ < 128)]
#[requires(trace_prefix((*_data).0, (*_data).1, sink.requests(), (*_data).2, Ok(())))]
#[requires(scheduled_chunk((*_data).0, (*_data).2, (*_data).3, chunk@))]
#[ensures(trace_prefix((*_data).0, (*_data).1, (^sink).requests(), (*_data).3, result))]
fn send<S: ChunkSink>(
    sink: &mut S,
    chunk: &[u8],
    _data: Snapshot<(Seq<u8>, Requests<S::Error>, Int, Int)>,
) -> Result<(), S::Error> {
    let _previous = snapshot!(sink.requests());
    let text = unsafe { std::str::from_utf8_unchecked(chunk) };
    let result = sink.write(text, snapshot! { ((*_data).2, (*_data).3) });
    proof_assert!(extend_trace((*_data).0, (*_data).1, *_previous, (*_data).2, (*_data).3, chunk@, result));
    result
}

/// Deliver the maximal safe runs and individual escaped bytes in input order.
#[ensures(match result {
    Ok(true) => may_skip_write && safe_run(data@, 0, data@.len())
        && ^sink == *sink,
    Ok(false) => !(may_skip_write && safe_run(data@, 0, data@.len()))
        && trace_prefix(data@, sink.requests(), (^sink).requests(), data@.len(), Ok(()))
        && (data@.len() == 0 ==> ^sink == *sink),
    Err(error) => !(may_skip_write && safe_run(data@, 0, data@.len()))
        && exists<end: Int> 0 < end && end <= data@.len()
            && trace_prefix(data@, sink.requests(), (^sink).requests(), end, Err(error)),
})]
pub fn encode_into<S: ChunkSink>(
    data: &[u8],
    may_skip_write: bool,
    sink: &mut S,
) -> Result<bool, S::Error> {
    let _initial_sink = snapshot!(*sink);
    let _before = snapshot!(sink.requests());
    let mut start = 0;
    #[invariant(start@ <= data@.len())]
    #[invariant(start@ == 0 ==> *sink == *_initial_sink)]
    #[invariant(start@ == 0 || !safe(data@[start@ - 1]))]
    #[invariant(trace_prefix(data@, *_before, sink.requests(), start@, Ok(())))]
    loop {
        let end = safe_run_end(data, start);
        if start == 0 && end == data.len() && may_skip_write {
            return Ok(true);
        }
        proof_assert!(!(may_skip_write && safe_run(data@, 0, data@.len())));
        if start < end {
            let chunk = &data[start..end];
            proof_assert!(scheduled_chunk(data@, start@, end@, chunk@));
            if let Err(error) = send(sink, chunk, snapshot! { (data@, *_before, start@, end@) }) {
                proof_assert!(exists<stop: Int> 0 < stop && stop <= data@.len()
                    && trace_prefix(data@, *_before, sink.requests(), stop, Err(error)));
                return Err(error);
            }
        }
        if end == data.len() {
            break;
        }
        let escaped = triplet(data[end]);
        if let Err(error) = send(
            sink,
            &escaped,
            snapshot! { (data@, *_before, end@, end@ + 1) },
        ) {
            proof_assert!(exists<stop: Int> 0 < stop && stop <= data@.len()
                && trace_prefix(data@, *_before, sink.requests(), stop, Err(error)));
            return Err(error);
        }
        start = end + 1;
    }
    Ok(false)
}

/// A sink that accepts a configurable number of chunks before returning an error.
#[cfg(creusot)]
pub struct LimitedSink {
    remaining: usize,
    error: u32,
    log: Ghost<Requests<u32>>,
}

#[cfg(creusot)]
impl LimitedSink {
    #[ensures(result.remaining == successful_calls && result.error == error)]
    #[ensures(*result.log == Seq::empty())]
    pub fn new(successful_calls: usize, error: u32) -> Self {
        Self {
            remaining: successful_calls,
            error,
            log: Seq::new(),
        }
    }
}

#[cfg(creusot)]
impl ChunkSink for LimitedSink {
    type Error = u32;

    #[logic(open(self))]
    fn requests(self) -> Requests<u32> {
        pearlite! { *self.log }
    }

    #[ensures((^self).error == self.error)]
    #[ensures(if self.remaining@ == 0 {
        (^self).remaining@ == 0 && result == Err(self.error)
    } else {
        (^self).remaining@ == self.remaining@ - 1 && result == Ok(())
    })]
    #[ensures((^self).requests() == self.requests()
        .push_back(((*coordinates).0, (*coordinates).1, chunk@.to_bytes(), result)))]
    fn write(&mut self, chunk: &str, coordinates: Snapshot<(Int, Int)>) -> Result<(), u32> {
        let result = if self.remaining == 0 {
            Err(self.error)
        } else {
            self.remaining -= 1;
            Ok(())
        };
        let bytes = snapshot!(chunk@.to_bytes());
        ghost! {
            let start = (*coordinates.into_ghost()).0;
            let end = (*coordinates.into_ghost()).1;
            self.log.push_back_ghost((start, end, *bytes.into_ghost(), result));
        };
        result
    }
}
