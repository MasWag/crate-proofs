use creusot_std::prelude::*;

pub mod damerau;
pub mod jaro;
mod scalars;
pub use damerau::{damerau_levenshtein, damerau_linear_scalars, damerau_matrix_scalars};
#[cfg(creusot)]
mod distance_model;
#[cfg(creusot)]
use distance_model::{lev, mismatch, osa};

#[derive(Debug, creusot_std::prelude::DeepModel, creusot_std::prelude::PartialEq)]
pub enum StrSimError {
    DifferentLengthArgs,
}

pub type HammingResult = Result<usize, StrSimError>;

#[check(terminates)]
#[ensures(match result {
    Ok(count) => a@.len() == b@.len() && count@ == mismatch(a@, b@, a@.len()),
    Err(StrSimError::DifferentLengthArgs) => a@.len() != b@.len(),
})]
pub fn hamming(a: &str, b: &str) -> HammingResult {
    let _a_bytes = a.as_bytes();
    let mut a_rest = a;
    let mut b_rest = b;
    let mut count = 0;
    let mut i = snapshot!(0int);
    #[invariant(a@.len() <= _a_bytes@.len())]
    #[invariant(0 <= *i && *i <= a@.len() && *i <= b@.len())]
    #[invariant(a_rest@ == a@.subsequence(*i, a@.len()))]
    #[invariant(b_rest@ == b@.subsequence(*i, b@.len()))]
    #[invariant(count@ == mismatch(a@, b@, *i) && count@ <= *i)]
    #[variant(a_rest@.len())]
    loop {
        match (scalars::split_scalar(a_rest), scalars::split_scalar(b_rest)) {
            (Some((x, a_tail)), Some((y, b_tail))) => {
                if x != y {
                    count += 1;
                }
                proof_assert!({
                    scalars::advance(a@, *i, a_rest@, a_tail@);
                    scalars::advance(b@, *i, b_rest@, b_tail@);
                    true
                });
                a_rest = a_tail;
                b_rest = b_tail;
                i = snapshot!(*i + 1);
            }
            (None, None) => return Ok(count),
            _ => return Err(StrSimError::DifferentLengthArgs),
        }
    }
}

#[check(terminates)]
#[requires(a@.len() + b@.len() <= usize::MAX@)]
#[ensures(result@ == lev(a@, b@, a@.len(), b@.len()))]
pub fn levenshtein(a: &str, b: &str) -> usize {
    levenshtein_scalars(&scalars::scalars(a), &scalars::scalars(b))
}

#[check(terminates)]
#[requires(a@.len() + b@.len() <= usize::MAX@)]
#[ensures(result@ == lev(a@, b@, a@.len(), b@.len()))]
fn levenshtein_scalars(a: &[char], b: &[char]) -> usize {
    let b_len = b.len();
    let mut cache: Vec<usize> = Vec::new();
    let mut k = 0;
    #[invariant(k@ <= b_len@ && cache@.len() == k@)]
    #[invariant(forall<l: Int> 0 <= l && l < k@ ==> cache@[l]@ == l + 1)]
    #[variant(b_len@ - k@)]
    while k < b_len {
        k += 1;
        cache.push(k);
    }

    let mut result = b_len;
    let mut i = 0;
    #[invariant(i@ <= a@.len())]
    #[invariant(cache@.len() == b_len@)]
    #[invariant(result@ == lev(a@, b@, i@, b_len@))]
    #[invariant(forall<l: Int> 0 <= l && l < b_len@ ==>
        cache@[l]@ == lev(a@, b@, i@, l + 1) && cache@[l]@ <= i@ + l + 1)]
    #[variant(a@.len() - i@)]
    while i < a.len() {
        let a_elem = a[i];
        result = i + 1;
        let mut distance_b = i;
        let mut j = 0;
        #[invariant(j@ <= b_len@)]
        #[invariant(cache@.len() == b_len@)]
        #[invariant(result@ == lev(a@, b@, i@ + 1, j@) && result@ <= i@ + 1 + j@)]
        #[invariant(distance_b@ == lev(a@, b@, i@, j@) && distance_b@ <= i@ + j@)]
        #[invariant(forall<l: Int> 0 <= l && l < j@ ==>
            cache@[l]@ == lev(a@, b@, i@ + 1, l + 1) && cache@[l]@ <= i@ + l + 2)]
        #[invariant(forall<l: Int> j@ <= l && l < b_len@ ==>
            cache@[l]@ == lev(a@, b@, i@, l + 1) && cache@[l]@ <= i@ + l + 1)]
        #[variant(b_len@ - j@)]
        while j < b_len {
            let b_elem = b[j];
            let cost = if a_elem != b_elem { 1 } else { 0 };
            let distance_a = distance_b + cost;
            distance_b = cache[j];
            let insertion = result + 1;
            let deletion = distance_b + 1;
            let previous = if distance_a <= deletion {
                distance_a
            } else {
                deletion
            };
            result = if insertion <= previous {
                insertion
            } else {
                previous
            };
            cache[j] = result;
            j += 1;
        }
        i += 1;
    }
    result
}

#[check(terminates)]
#[requires(a@.len() + b@.len() <= usize::MAX@ && b@.len() < usize::MAX@)]
#[ensures(result@ == osa(a@, b@, a@.len(), b@.len()))]
pub fn osa_distance(a: &str, b: &str) -> usize {
    osa_distance_scalars(&scalars::scalars(a), &scalars::scalars(b))
}

#[check(terminates)]
#[requires(a@.len() + b@.len() <= usize::MAX@ && b@.len() < usize::MAX@)]
#[ensures(result@ == osa(a@, b@, a@.len(), b@.len()))]
fn osa_distance_scalars(a: &[char], b: &[char]) -> usize {
    let b_len = b.len();
    let width = b_len + 1;
    let mut prev_two_distances: Vec<usize> = Vec::new();
    let mut prev_distances: Vec<usize> = Vec::new();
    let mut curr_distances: Vec<usize> = Vec::new();
    let mut k = 0;
    #[invariant(k@ <= width@)]
    #[invariant(prev_two_distances@.len() == k@)]
    #[invariant(prev_distances@.len() == k@)]
    #[invariant(curr_distances@.len() == k@)]
    #[invariant(forall<l: Int> 0 <= l && l < k@ ==> prev_distances@[l]@ == l)]
    #[variant(width@ - k@)]
    while k < width {
        prev_two_distances.push(k);
        prev_distances.push(k);
        curr_distances.push(0);
        k += 1;
    }

    let mut i = 0;
    #[invariant(i@ <= a@.len())]
    #[invariant(prev_two_distances@.len() == width@)]
    #[invariant(prev_distances@.len() == width@)]
    #[invariant(curr_distances@.len() == width@)]
    #[invariant(forall<l: Int> 0 <= l && l <= b_len@ ==>
        prev_distances@[l]@ == osa(a@, b@, i@, l) && prev_distances@[l]@ <= i@ + l)]
    #[invariant(forall<l: Int> i@ > 0 && 0 <= l && l <= b_len@ ==>
        prev_two_distances@[l]@ == osa(a@, b@, i@ - 1, l) &&
        prev_two_distances@[l]@ <= i@ - 1 + l)]
    #[variant(a@.len() - i@)]
    while i < a.len() {
        let a_char = a[i];
        curr_distances[0] = i + 1;
        let mut j = 0;
        #[invariant(j@ <= b_len@ && curr_distances@.len() == width@)]
        #[invariant(forall<l: Int> 0 <= l && l <= j@ ==>
            curr_distances@[l]@ == osa(a@, b@, i@ + 1, l) &&
            curr_distances@[l]@ <= i@ + 1 + l)]
        #[variant(b_len@ - j@)]
        while j < b_len {
            let b_char = b[j];
            let cost = if a_char != b_char { 1 } else { 0 };
            let mut distance = min_distance(
                curr_distances[j] + 1,
                min_distance(prev_distances[j + 1] + 1, prev_distances[j] + cost),
            );
            if i > 0 && j > 0 && a_char != b_char && a_char == b[j - 1] && b_char == a[i - 1] {
                distance = min_distance(distance, prev_two_distances[j - 1] + 1);
            }
            curr_distances[j + 1] = distance;
            j += 1;
        }
        core::mem::swap(&mut prev_two_distances, &mut prev_distances);
        core::mem::swap(&mut prev_distances, &mut curr_distances);
        i += 1;
    }
    prev_distances[b_len]
}

#[check(terminates)]
#[ensures(result@ == distance_model::lower(x@, y@))]
fn min_distance(x: usize, y: usize) -> usize {
    if x <= y {
        x
    } else {
        y
    }
}
