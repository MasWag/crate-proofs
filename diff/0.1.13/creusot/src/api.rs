use creusot_std::prelude::*;

use crate::dp::build;
use crate::reverse::reverse_from;
#[cfg(creusot)]
use crate::dp::table_valid;

/// A fragment of a computed diff.
#[derive(core::clone::Clone, Debug, creusot_std::prelude::PartialEq, DeepModel)]
pub enum Result<T> {
    Left(T),
    Both(T, T),
    Right(T),
}

#[logic(open)]
pub fn prefix_valid<T: DeepModel>(left: Seq<T>, right: Seq<T>, p: Int) -> bool {
    pearlite! {
        0 <= p && p <= left.len() && p <= right.len()
        && (forall<k: Int> 0 <= k && k < p ==> left[k].deep_model() == right[k].deep_model())
        && (p < left.len() && p < right.len() ==> left[p].deep_model() != right[p].deep_model())
    }
}

#[logic(open)]
pub fn suffix_valid<T: DeepModel>(left: Seq<T>, right: Seq<T>, p: Int, s: Int) -> bool {
    pearlite! {
        0 <= p && 0 <= s && p + s <= left.len() && p + s <= right.len()
        && (forall<k: Int> 0 <= k && k < s ==>
            left[left.len() - k - 1].deep_model() == right[right.len() - k - 1].deep_model())
        && (p + s < left.len() && p + s < right.len() ==>
            left[left.len() - s - 1].deep_model() != right[right.len() - s - 1].deep_model())
    }
}

#[ensures(prefix_valid(left@, right@, result@))]
fn prefix<T: DeepModel + PartialEq>(left: &[T], right: &[T]) -> usize {
    let mut p = 0;
    #[invariant(p@ <= left@.len() && p@ <= right@.len())]
    #[invariant(forall<k: Int> 0 <= k && k < p@ ==> left[k].deep_model() == right[k].deep_model())]
    while p < left.len() && p < right.len() && left[p] == right[p] {
        p += 1;
    }
    p
}

#[requires(p@ <= left@.len() && p@ <= right@.len())]
#[ensures(suffix_valid(left@, right@, p@, result@))]
fn suffix<T: DeepModel + PartialEq>(left: &[T], right: &[T], p: usize) -> usize {
    let l = left.len();
    let r = right.len();
    let mut s = 0;
    #[invariant(p@ + s@ <= l@ && p@ + s@ <= r@)]
    #[invariant(forall<k: Int> 0 <= k && k < s@ ==>
        left[l@ - k - 1].deep_model() == right[r@ - k - 1].deep_model())]
    while s < l - p && s < r - p && left[l - s - 1] == right[r - s - 1] {
        s += 1;
    }
    s
}

#[logic(open)]
#[variant(i + j)]
pub fn backwards<'a, T>(
    left: &'a [T], right: &'a [T], table: Seq<usize>, p: Int, width: Int, i: Int, j: Int,
) -> Seq<Result<&'a T>> {
    pearlite! {
        if i < 0 || j < 0 || i == 0 && j == 0 {
            Seq::empty()
        } else if j > 0 && (i == 0 || table[i * width + j] == table[i * width + (j - 1)]) {
            backwards(left, right, table, p, width, i, j - 1)
                .push_front(Result::Right(&right[p + j - 1]))
        } else if i > 0 && (j == 0 || table[i * width + j] == table[(i - 1) * width + j]) {
            backwards(left, right, table, p, width, i - 1, j)
                .push_front(Result::Left(&left[p + i - 1]))
        } else {
            backwards(left, right, table, p, width, i - 1, j - 1)
                .push_front(Result::Both(&left[p + i - 1], &right[p + j - 1]))
        }
    }
}

#[logic(open)]
pub fn suffix_output<'a, T>(
    left: &'a [T], right: &'a [T], output: Seq<Result<&'a T>>, end: Int, s: Int, count: Int,
) -> bool {
    pearlite! {
        forall<x: Int> end <= x && x < end + count ==>
            output[x] == Result::Both(
                &left[left@.len() - s + (x - end)],
                &right[right@.len() - s + (x - end)],
            )
    }
}

#[logic(open)]
pub fn slice_with_witness<'a, T: DeepModel>(
    left: &'a [T], right: &'a [T], output: Seq<Result<&'a T>>,
    p: Int, s: Int, table: Seq<usize>, end: Int,
) -> bool {
    pearlite! {
        prefix_valid(left@, right@, p) && suffix_valid(left@, right@, p, s)
        && table_valid(left@, right@, p, s, table)
        && p <= end && end + s == output.len()
        && (forall<k: Int> 0 <= k && k < p ==> output[k] == Result::Both(&left[k], &right[k]))
        && output.subsequence(p, end) ==
            backwards(left, right, table, p, right@.len() - p - s + 1,
                left@.len() - p - s, right@.len() - p - s).reverse()
        && suffix_output(left, right, output, end, s, s)
    }
}

#[logic(open)]
pub fn slice_diff<'a, T: DeepModel>(
    left: &'a [T], right: &'a [T], output: Seq<Result<&'a T>>,
) -> bool {
    pearlite! {
        exists<p: Int, s: Int, table: Seq<usize>, end: Int>
            slice_with_witness(left, right, output, p, s, table, end)
    }
}

#[logic]
#[requires(prefix_valid(left@, right@, p) && suffix_valid(left@, right@, p, s))]
#[requires(table_valid(left@, right@, p, s, table))]
#[requires(p <= end && end + s == output.len())]
#[requires(forall<k: Int> 0 <= k && k < p ==> output[k] == Result::Both(&left[k], &right[k]))]
#[requires(output.subsequence(p, end) ==
    backwards(left, right, table, p, right@.len() - p - s + 1,
        left@.len() - p - s, right@.len() - p - s).reverse())]
#[requires(suffix_output(left, right, output, end, s, s))]
#[ensures(slice_diff(left, right, output))]
fn conclude_slice<'a, T: DeepModel>(
    left: &'a [T], right: &'a [T], output: Seq<Result<&'a T>>,
    p: Int, s: Int, table: Seq<usize>, end: Int,
) {
    proof_assert! { slice_with_witness(left, right, output, p, s, table, end) };
}

#[requires(rows@ > 0 && width@ > 0 && table@.len() == rows@ * width@)]
#[requires(i@ < rows@ && j@ < width@)]
#[ensures(result == table@[i@ * width@ + j@])]
fn cell(table: &[usize], rows: usize, width: usize, i: usize, j: usize) -> usize {
    table[i * width + j]
}

#[requires(left@.len() + right@.len() <= isize::MAX@)]
#[requires((left@.len() + 1) * (right@.len() + 1) <= usize::MAX@)]
#[ensures(slice_diff(left, right, result@))]
pub fn slice<'a, T: DeepModel + PartialEq>(left: &'a [T], right: &'a [T]) -> Vec<Result<&'a T>> {
    let p = prefix(left, right);
    let s = suffix(left, right, p);
    let i0 = left.len() - p - s;
    let j0 = right.len() - p - s;
    let rows = i0 + 1;
    let width = j0 + 1;
    proof_assert! { rows@ * width@ <= (left@.len() + 1) * (right@.len() + 1) };
    let table = build(left, right, p, s);
    let mut diff = Vec::with_capacity(left.len().max(right.len()));
    let mut k = 0;
    #[invariant(k@ <= p@ && diff@.len() == k@)]
    #[invariant(forall<x: Int> 0 <= x && x < k@ ==> diff@[x] == Result::Both(&left[x], &right[x]))]
    while k < p {
        diff.push(Result::Both(&left[k], &right[k]));
        k += 1;
    }

    trace_back(left, right, &table, p, i0, j0, &mut diff);
    proof_assert! { diff@.subsequence(p@, diff@.len()) ==
        backwards(left, right, table@, p@, width@, i0@, j0@) };
    let trace = snapshot! { backwards(left, right, table@, p@, right@.len() - p@ - s@ + 1,
        left@.len() - p@ - s@, right@.len() - p@ - s@) };
    proof_assert! { diff@.subsequence(p@, diff@.len()) == *trace };
    let end = diff.len();
    proof_assert! { p@ <= end@ };
    reverse_from(&mut diff, p);
    proof_assert! { diff@.len() == end@ && diff@.subsequence(p@, end@) == trace.reverse() };
    let middle = snapshot! { diff@ };
    emit_suffix(left, right, s, &mut diff);
    proof_assert! { diff@.subsequence(0, end@) == *middle };
    proof_assert! { diff@.subsequence(p@, end@).ext_eq(middle.subsequence(p@, end@)) };
    let _ = snapshot! { conclude_slice(left, right, diff@, p@, s@, table@, end@) };
    diff
}

#[requires(p@ + i0@ <= left@.len() && p@ + j0@ <= right@.len())]
#[requires(p@ + i0@ + j0@ <= isize::MAX@)]
#[requires(table@.len() == (i0@ + 1) * (j0@ + 1))]
#[requires(diff@.len() == p@)]
#[ensures(p@ <= (^diff)@.len() && (^diff)@.len() <= p@ + i0@ + j0@)]
#[ensures((^diff)@.subsequence(0, p@) == diff@)]
#[ensures((^diff)@.subsequence(p@, (^diff)@.len()) ==
    backwards(left, right, table@, p@, j0@ + 1, i0@, j0@))]
fn trace_back<'a, T>(
    left: &'a [T], right: &'a [T], table: &[usize], p: usize, i0: usize, j0: usize,
    diff: &mut Vec<Result<&'a T>>,
) {
    let rows = i0 + 1;
    let width = j0 + 1;
    proof_assert! { table@.len() == rows@ * width@ };
    let init = snapshot! { diff@ };
    let mut i = i0;
    let mut j = j0;
    let trace = snapshot! { backwards(left, right, table@, p@, width@, i0@, j0@) };
    #[invariant(table@.len() == rows@ * width@)]
    #[invariant(i@ <= i0@ && j@ <= j0@)]
    #[invariant(p@ <= diff@.len() && diff@.len() <= p@ + i0@ + j0@ - i@ - j@)]
    #[invariant(diff@.subsequence(0, p@) == *init)]
    #[invariant(diff@.subsequence(p@, diff@.len())
        .concat(backwards(left, right, table@, p@, width@, i@, j@)) == *trace)]
    while i > 0 || j > 0 {
        let old = snapshot! { diff@ };
        let remaining = snapshot! { backwards(left, right, table@, p@, width@, i@, j@) };
        let step;
        (step, i, j) = trace_step(left, right, table, p, rows, width, i, j);
        let fragment = snapshot! { step };
        diff.push(step);
        let _ = snapshot! {
            append_trace(*old, diff@, *remaining,
                backwards(left, right, table@, p@, width@, i@, j@), p@, *fragment)
        };

    }
    proof_assert! { backwards(left, right, table@, p@, width@, i@, j@).len() == 0 };
}


#[logic]
#[requires(0 <= p && p <= before.len())]
#[requires(after == before.push_back(step) && remaining == tail.push_front(step))]
#[ensures(after.subsequence(p, after.len()).concat(tail) ==
    before.subsequence(p, before.len()).concat(remaining))]
fn append_trace<T>(before: Seq<T>, after: Seq<T>, remaining: Seq<T>, tail: Seq<T>, p: Int, step: T) {
    proof_assert! {
        after.subsequence(p, after.len()).concat(tail)
        .ext_eq(before.subsequence(p, before.len()).concat(remaining))
    };
}

#[requires(rows@ > 0 && width@ > 0 && table@.len() == rows@ * width@)]
#[requires(i@ < rows@ && j@ < width@ && (i@ > 0 || j@ > 0))]
#[requires(p@ + i@ <= left@.len() && p@ + j@ <= right@.len())]
#[ensures(result.1@ <= i@ && result.2@ <= j@ && result.1@ + result.2@ < i@ + j@)]
#[ensures(backwards(left, right, table@, p@, width@, i@, j@) ==
    backwards(left, right, table@, p@, width@, result.1@, result.2@).push_front(result.0))]
fn trace_step<'a, T>(
    left: &'a [T], right: &'a [T], table: &[usize], p: usize,
    rows: usize, width: usize, i: usize, j: usize,
) -> (Result<&'a T>, usize, usize) {
    if j > 0 && (i == 0 || cell(table, rows, width, i, j) == cell(table, rows, width, i, j - 1)) {
        let step = Result::Right(&right[p + (j - 1)]);
        (step, i, j - 1)
    } else {
        proof_assert! { !(j@ > 0 && (i@ == 0 ||
            table@[i@ * width@ + j@] == table@[i@ * width@ + (j@ - 1)])) };
        if i > 0 && (j == 0 || cell(table, rows, width, i, j) == cell(table, rows, width, i - 1, j)) {
            proof_assert! { i@ > 0 && (j@ == 0 ||
                table@[i@ * width@ + j@] == table@[(i@ - 1) * width@ + j@]) };
            let step = Result::Left(&left[p + (i - 1)]);
            (step, i - 1, j)
        } else {
            proof_assert! { i@ > 0 && j@ > 0 &&
                table@[i@ * width@ + j@] != table@[(i@ - 1) * width@ + j@] };
            let step = Result::Both(&left[p + (i - 1)], &right[p + (j - 1)]);
            (step, i - 1, j - 1)
        }
    }
}


#[requires(s@ <= left@.len() && s@ <= right@.len())]
#[ensures((^diff)@.len() == diff@.len() + s@)]
#[ensures((^diff)@.subsequence(0, diff@.len()) == diff@)]
#[ensures(suffix_output(left, right, (^diff)@, diff@.len(), s@, s@))]
fn emit_suffix<'a, T>(left: &'a [T], right: &'a [T], s: usize, diff: &mut Vec<Result<&'a T>>) {
    let end = diff.len();
    let init = snapshot! { diff@ };
    let mut k = 0;
    #[invariant(k@ <= s@ && diff@.len() == end@ + k@)]
    #[invariant(diff@.subsequence(0, end@) == *init)]
    #[invariant(suffix_output(left, right, diff@, end@, s@, k@))]
    while k < s {
        diff.push(Result::Both(&left[left.len() - s + k], &right[right.len() - s + k]));
        k += 1;
    }
}
