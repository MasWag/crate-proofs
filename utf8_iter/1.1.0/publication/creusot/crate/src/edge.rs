use crate::{scalar, spec::*};
use creusot_std::prelude::*;

#[check(terminates)]
#[ensures(match result { Some(ch) => good(bytes@) && ch@ == scalar(bytes@), None => !good(bytes@) })]
fn accept(bytes: &[u8]) -> Option<char> {
    if bytes.is_empty() || bytes.len() > 4 {
        return None;
    }
    let a = bytes[0];
    if bytes.len() == 1 {
        return if a < 128 {
            Some(scalar::ascii(a))
        } else {
            None
        };
    }
    let b = bytes[1];
    if !(128 <= b && b <= 191) {
        return None;
    }
    if bytes.len() == 2 {
        return if 194 <= a && a <= 223 {
            Some(scalar::two(a, b))
        } else {
            None
        };
    }
    let c = bytes[2];
    if !(128 <= c && c <= 191) {
        return None;
    }
    if bytes.len() == 3 {
        return if 224 <= a && a <= 239 && (a != 224 || 160 <= b) && (a != 237 || b <= 159) {
            Some(scalar::three(a, b, c))
        } else {
            None
        };
    }
    let d = bytes[3];
    if 240 <= a
        && a <= 244
        && (a != 240 || 144 <= b)
        && (a != 244 || b <= 143)
        && 128 <= d
        && d <= 191
    {
        Some(scalar::four(a, b, c, d))
    } else {
        None
    }
}

#[check(terminates)]
#[ensures(result == incomplete(bytes@))]
fn prefix(bytes: &[u8]) -> bool {
    if bytes.is_empty() || bytes.len() > 3 {
        return false;
    }
    let a = bytes[0];
    if bytes.len() == 1 {
        return 194 <= a && a <= 244;
    }
    let b = bytes[1];
    if !(128 <= b && b <= 191) {
        return false;
    }
    let four_prefix = 240 <= a && a <= 244 && (a != 240 || 144 <= b) && (a != 244 || b <= 143);
    if bytes.len() == 2 {
        let three_prefix = 224 <= a && a <= 239 && (a != 224 || 160 <= b) && (a != 237 || b <= 159);
        return three_prefix || four_prefix;
    }
    let c = bytes[2];
    four_prefix && 128 <= c && c <= 191
}

#[check(terminates)]
#[ensures(result@ == bytes@.subsequence(0, end@))]
#[requires(end@ <= bytes@.len())]
fn before(bytes: &[u8], end: usize) -> &[u8] {
    &bytes[..end]
}

#[check(terminates)]
#[ensures(result@ == bytes@.subsequence(start@, bytes@.len()))]
#[requires(start@ <= bytes@.len())]
fn after(bytes: &[u8], start: usize) -> &[u8] {
    &bytes[start..]
}

// Good tokens carry their scalar. Error tokens are distinct from a valid U+FFFD.
pub(crate) type Step<'a> = Option<(Option<char>, &'a [u8])>;

#[check(terminates)]
#[ensures(match result {
    None => bytes@.len() == 0,
    Some((item, rest)) => front_step(bytes@, rest@, item),
})]
pub(crate) fn front(bytes: &[u8]) -> Step<'_> {
    let len = bytes.len();
    if len == 0 {
        return None;
    }
    if let Some(ch) = accept(before(bytes, 1)) {
        return Some((Some(ch), after(bytes, 1)));
    }
    if len >= 2 {
        if let Some(ch) = accept(before(bytes, 2)) {
            return Some((Some(ch), after(bytes, 2)));
        }
    }
    if len >= 3 {
        if let Some(ch) = accept(before(bytes, 3)) {
            return Some((Some(ch), after(bytes, 3)));
        }
    }
    if len >= 4 {
        if let Some(ch) = accept(before(bytes, 4)) {
            return Some((Some(ch), after(bytes, 4)));
        }
    }
    if len >= 3 && prefix(before(bytes, 3)) {
        return Some((None, after(bytes, 3)));
    }
    if len >= 2 && prefix(before(bytes, 2)) {
        return Some((None, after(bytes, 2)));
    }
    Some((None, after(bytes, 1)))
}

#[check(terminates)]
#[ensures(match result {
    None => bytes@.len() == 0,
    Some((item, rest)) => back_step(bytes@, rest@, item),
})]
pub(crate) fn back(bytes: &[u8]) -> Step<'_> {
    let len = bytes.len();
    if len == 0 {
        return None;
    }
    if let Some(ch) = accept(after(bytes, len - 1)) {
        return Some((Some(ch), before(bytes, len - 1)));
    }
    if len >= 2 {
        if let Some(ch) = accept(after(bytes, len - 2)) {
            return Some((Some(ch), before(bytes, len - 2)));
        }
    }
    if len >= 3 {
        if let Some(ch) = accept(after(bytes, len - 3)) {
            return Some((Some(ch), before(bytes, len - 3)));
        }
    }
    if len >= 4 {
        if let Some(ch) = accept(after(bytes, len - 4)) {
            return Some((Some(ch), before(bytes, len - 4)));
        }
    }
    if len >= 3 && prefix(after(bytes, len - 3)) {
        return Some((None, before(bytes, len - 3)));
    }
    if len >= 2 && prefix(after(bytes, len - 2)) {
        return Some((None, before(bytes, len - 2)));
    }
    Some((None, before(bytes, len - 1)))
}

#[check(terminates)]
#[ensures(result@ == crate::partition::token_count(bytes@))]
pub(crate) fn count(bytes: &[u8]) -> usize {
    let _len = bytes.len();
    proof_assert! {
        crate::partition::count_bounds(bytes@);
        true
    };
    let mut rest = bytes;
    let mut count = 0;
    #[invariant(count@ + crate::partition::token_count(rest@) == crate::partition::token_count(bytes@))]
    #[invariant(crate::partition::token_count(bytes@) <= usize::MAX@)]
    #[variant(rest@.len())]
    loop {
        let Some((token, next)) = front(rest) else {
            return count;
        };
        proof_assert! {
            crate::partition::count_step(rest@, next@, token);
            crate::partition::count_bounds(next@);
            true
        };
        count += 1;
        rest = next;
    }
}
