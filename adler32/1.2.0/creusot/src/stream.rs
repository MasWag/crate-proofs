use crate::{Event, outcome, packed, prefix};
use creusot_std::prelude::*;

#[logic]
#[variant(i)]
#[requires(0 <= i && i <= left.len() && i <= right.len())]
#[requires(forall<j> 0 <= j && j < i ==> left[j] == right[j])]
#[ensures(prefix(a, b, left, i) == prefix(a, b, right, i))]
fn agree(a: Int, b: Int, left: Seq<u8>, right: Seq<u8>, i: Int) {
    if i > 0 {
        proof_assert!(agree(a, b, left, right, i - 1) == ());
        proof_assert!(left[i - 1] == right[i - 1]);
    }
}

#[logic]
#[variant(i)]
#[requires(0 <= i && i <= right.len())]
#[ensures({
    let (next_a, next_b) = prefix(a, b, left, left.len());
    prefix(a, b, left.concat(right), left.len() + i)
        == prefix(next_a, next_b, right, i)
})]
pub(crate) fn concat(a: Int, b: Int, left: Seq<u8>, right: Seq<u8>, i: Int) {
    if i == 0 {
        proof_assert!(forall<j> 0 <= j && j < left.len() ==> left.concat(right)[j] == left[j]);
        proof_assert!(agree(a, b, left.concat(right), left, left.len()) == ());
    } else {
        proof_assert!(concat(a, b, left, right, i - 1) == ());
        proof_assert!(left.concat(right)[left.len() + i - 1] == right[i - 1]);
    }
}

#[logic(open)]
#[variant(events.len())]
pub fn bytes(events: Seq<Event>) -> Seq<u8> {
    if events.len() <= 0 {
        Seq::empty()
    } else {
        match events[0] {
            Err(_) => Seq::empty(),
            Ok(chunk) => {
                if chunk.len() <= 0 {
                    Seq::empty()
                } else {
                    chunk.concat(bytes(events.subsequence(1, events.len())))
                }
            }
        }
    }
}

#[logic]
#[variant(events.len())]
#[requires(outcome(a, b, events) == Ok(value))]
#[ensures({
    let all = bytes(events);
    let (end_a, end_b) = prefix(a, b, all, all.len());
    value == packed(end_a, end_b)
})]
pub(crate) fn success(a: Int, b: Int, events: Seq<Event>, value: Int) {
    if events.len() > 0 {
        match events[0] {
            Err(_) => (),
            Ok(chunk) => {
                if chunk.len() > 0 {
                    let tail = events.subsequence(1, events.len());
                    let tail_bytes = bytes(tail);
                    let (next_a, next_b) = prefix(a, b, chunk, chunk.len());
                    proof_assert!(success(next_a, next_b, tail, value) == ());
                    proof_assert!(concat(a, b, chunk, tail_bytes, tail_bytes.len()) == ());
                }
            }
        }
    }
}
