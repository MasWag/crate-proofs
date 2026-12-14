use creusot_std::prelude::*;

use crate::api::{slice, Result};

#[cfg(creusot)]
use crate::api::slice_diff;

#[logic(open)]
pub fn line_tokens<'a>(input: Seq<char>, tokens: Seq<&'a str>) -> bool {
    pearlite! {
        tokens.len() <= input.len() && exists<starts: Seq<Int>>
            starts.len() == tokens.len() + 1
            && starts[0] == 0 && starts[tokens.len()] == input.len()
            && (forall<k: Int> 0 <= k && k < tokens.len() ==>
                0 <= starts[k] && starts[k] < starts[k + 1]
                && starts[k + 1] <= input.len()
                && (starts[k + 1] < input.len() ==> input[starts[k + 1] - 1]@ == 10)
                && (forall<i: Int> starts[k] <= i && i < starts[k + 1] - 1 ==> input[i]@ != 10)
                && tokens[k]@ == input.subsequence(starts[k],
                    if input[starts[k + 1] - 1]@ != 10 {
                        starts[k + 1]
                    } else if starts[k] + 1 < starts[k + 1]
                        && input[starts[k + 1] - 2]@ == 13 {
                        starts[k + 1] - 2
                    } else {
                        starts[k + 1] - 1
                    }))
    }
}

#[logic(open, inline)]
pub fn has_final_lf(input: Seq<char>) -> bool {
    pearlite! { 0 < input.len() && input[input.len() - 1]@ == 10 }
}

#[cfg(creusot)]
extern_spec! {
    impl str {
        #[ensures(result@ == self@.to_bytes())]
        #[ensures((0 < result@.len() && result@[result@.len() - 1]@ == 10) == has_final_lf(self@))]
        fn as_bytes(&self) -> &[u8];

        #[ensures(mid@ == self@.to_bytes().len() ==> match result {
            Some((head, tail)) => head@ == self@ && tail@ == Seq::empty(),
            None => false,
        })]
        fn split_at_checked(&self, mid: usize) -> Option<(&str, &str)>;
    }
}

// Creusot's Iterator contract requires IteratorSpec, which cannot be
// implemented here for foreign iterator types. These wrappers consist
// solely of standard library tokenization and collection.
#[trusted]
#[ensures(result@ == input@)]
fn collect_chars(input: &str) -> Vec<char> {
    input.chars().collect()
}

#[trusted]
#[ensures(line_tokens(input@, result@))]
fn collect_lines(input: &str) -> Vec<&str> {
    input.lines().collect()
}

#[logic(open)]
pub fn copy_item<T>(item: Result<&T>) -> Result<T> {
    match item {
        Result::Left(value) => Result::Left(*value),
        Result::Both(left, right) => Result::Both(*left, *right),
        Result::Right(value) => Result::Right(*value),
    }
}

#[ensures(result@ == trace@.map(|item| copy_item(item)))]
fn copy_trace<T: Copy>(trace: &[Result<&T>]) -> Vec<Result<T>> {
    let mut output = Vec::with_capacity(trace.len());
    let mut k = 0;
    #[invariant(output@.len() == k@ && k@ <= trace@.len())]
    #[invariant(forall<i: Int> 0 <= i && i < k@ ==> output@[i] == copy_item(trace@[i]))]
    while k < trace.len() {
        let item = match trace[k] {
            Result::Left(value) => Result::Left(*value),
            Result::Both(left, right) => Result::Both(*left, *right),
            Result::Right(value) => Result::Right(*value),
        };
        proof_assert! { item == copy_item(trace@[k@]) };
        output.push(item);
        k += 1;
    }
    proof_assert! { output@.ext_eq(trace@.map(|item| copy_item(item))) };
    output
}

#[logic(open)]
pub fn chars_diff(left: Seq<char>, right: Seq<char>, output: Seq<Result<char>>) -> bool {
    pearlite! {
        exists<lt: &[char], rt: &[char], trace: Seq<Result<&char>>>
            lt@ == left && rt@ == right
            && slice_diff(lt, rt, trace) && output == trace.map(|item| copy_item(item))
    }
}

/// Computes the diff between the Unicode scalar values of two strings.
#[requires(left@.len() + right@.len() <= isize::MAX@)]
#[requires((left@.len() + 1) * (right@.len() + 1) <= usize::MAX@)]
#[ensures(chars_diff(left@, right@, result@))]
pub fn chars(left: &str, right: &str) -> Vec<Result<char>> {
    let left_tokens = collect_chars(left);
    let right_tokens = collect_chars(right);
    let lt = &*left_tokens;
    let rt = &*right_tokens;
    let trace = slice(lt, rt);
    let output = copy_trace(&trace);
    proof_assert! { chars_diff(left@, right@, output@) };
    output
}

#[ensures(result == has_final_lf(input@))]
fn final_lf(input: &str) -> bool {
    let bytes = input.as_bytes();
    let len = bytes.len();
    len > 0 && bytes[len - 1] == 10
}

#[ensures(result@ == Seq::empty())]
fn empty_suffix(input: &str) -> &str {
    input.split_at_checked(input.len()).unwrap().1
}

#[logic(open)]
pub fn line_endings<'a>(left: Seq<char>, right: Seq<char>, markers: Seq<Result<&'a str>>) -> bool {
    pearlite! {
        let l = has_final_lf(left);
        let r = has_final_lf(right);
        if !l && !r {
            markers.len() == 0
        } else {
            markers.len() == 1
            && match markers[0] {
                Result::Left(s) => l && !r && s@.len() == 0,
                Result::Right(s) => !l && r && s@.len() == 0,
                Result::Both(ls, rs) => l && r && ls@.len() == 0 && rs@.len() == 0,
            }
        }
    }
}

#[logic(open)]
pub fn lines_diff<'a>(left: Seq<char>, right: Seq<char>, output: Seq<Result<&'a str>>) -> bool {
    pearlite! {
        exists<lt: &[&'a str], rt: &[&'a str], trace: Seq<Result<&&'a str>>, markers: Seq<Result<&'a str>>>
            line_tokens(left, lt@) && line_tokens(right, rt@) && slice_diff(lt, rt, trace)
            && line_endings(left, right, markers)
            && output == trace.map(|item| copy_item(item)).concat(markers)
    }
}

/// Computes the diff between the lines of two strings, including the final LF marker.
#[requires(left@.len() + right@.len() <= isize::MAX@)]
#[requires((left@.len() + 1) * (right@.len() + 1) <= usize::MAX@)]
#[ensures(lines_diff(left@, right@, result@))]
pub fn lines<'a>(left: &'a str, right: &'a str) -> Vec<Result<&'a str>> {
    let left_tokens = collect_lines(left);
    let right_tokens = collect_lines(right);
    let lt = &*left_tokens;
    let rt = &*right_tokens;
    proof_assert! { lt@.len() <= left@.len() && rt@.len() <= right@.len() };
    proof_assert! { (lt@.len() + 1) * (rt@.len() + 1) <= (left@.len() + 1) * (right@.len() + 1) };
    let trace = slice(lt, rt);
    let mut output = copy_trace(&trace);
    let marker = match (final_lf(left), final_lf(right)) {
        (true, true) => Some(Result::Both(empty_suffix(left), empty_suffix(right))),
        (true, false) => Some(Result::Left(empty_suffix(left))),
        (false, true) => Some(Result::Right(empty_suffix(right))),
        (false, false) => None,
    };
    let markers = snapshot! { match marker {
        Some(item) => Seq::singleton(item),
        None => Seq::empty(),
    } };
    proof_assert! { line_endings(left@, right@, *markers) };
    if let Some(item) = marker {
        output.push(item);
    }
    proof_assert! { output@ == trace@.map(|item| copy_item(item)).concat(*markers) };
    proof_assert! { lines_diff(left@, right@, output@) };
    output
}
