use creusot_std::prelude::*;

#[cfg(creusot)]
use super::distance_model::lower;
use super::{min_distance, scalars};

#[logic(open(crate))]
#[requires(0 <= end && end <= s.len())]
#[variant(end)]
pub(crate) fn latest(s: Seq<char>, key: char, end: Int) -> Int {
    pearlite! {
        if end == 0 { 0 }
        else if s[end - 1] == key { end }
        else { latest(s, key, end - 1) }
    }
}

#[logic(open(crate))]
#[requires(0 <= i && i <= a.len() && 0 <= j && j <= b.len())]
#[variant(i + j)]
pub(crate) fn damerau(a: Seq<char>, b: Seq<char>, i: Int, j: Int) -> Int {
    pearlite! {
        if i == 0 { j } else if j == 0 { i } else {
            let ordinary = lower(
                damerau(a, b, i - 1, j) + 1,
                lower(damerau(a, b, i, j - 1) + 1,
                      damerau(a, b, i - 1, j - 1) + if a[i - 1] == b[j - 1] { 0 } else { 1 }));
            let k = latest(a, b[j - 1], i - 1);
            let l = latest(b, a[i - 1], j - 1);
            if 0 < k && k < i && 0 < l && l < j {
                lower(ordinary, damerau(a, b, k - 1, l - 1) + (i - k - 1) + 1 + (j - l - 1))
            } else { ordinary }
        }
    }
}

#[requires(end@ <= s@.len())]
#[ensures(result@ <= end@ && result@ == latest(s@, key, end@))]
#[check(terminates)]
fn last_position(s: &[char], key: char, end: usize) -> usize {
    let mut cursor = end;
    #[invariant(cursor@ <= end@)]
    #[invariant(latest(s@, key, cursor@) == latest(s@, key, end@))]
    #[variant(cursor@)]
    while cursor != 0 {
        if s[cursor - 1] == key {
            return cursor;
        }
        cursor -= 1;
    }
    0
}

#[requires(a@.len() + b@.len() < usize::MAX@)]
#[ensures(result@ == damerau(a@, b@, a@.len(), b@.len()))]
/// Compute the unrestricted Damerau–Levenshtein prefix recurrence on scalars.
///
/// This verification adaptation scans earlier input positions for the latest
/// row index. Each matrix row is stored separately and a transposition with
/// an absent prior occurrence has no candidate.
#[check(terminates)]
pub fn damerau_matrix_scalars(a: &[char], b: &[char]) -> usize {
    let mut first: Vec<usize> = Vec::new();
    let mut j: usize = 0;
    #[invariant(first@.len() == j@ && j@ <= b@.len() + 1)]
    #[invariant(forall<q> 0 <= q && q < j@ ==> first@[q]@ == q)]
    #[variant(b@.len() + 1 - j@)]
    while j <= b.len() {
        first.push(j);
        j += 1;
    }
    proof_assert!(forall<q> 0 <= q && q <= b@.len() ==>
        first@[q]@ == damerau(a@, b@, 0, q));
    let mut table: Vec<Vec<usize>> = Vec::new();
    table.push(first);
    let mut i: usize = 0;
    #[invariant(i@ <= a@.len() && table@.len() == i@ + 1)]
    #[invariant(forall<p> 0 <= p && p <= i@ ==> table@[p]@.len() == b@.len() + 1)]
    #[invariant(forall<p, q> 0 <= p && p <= i@ && 0 <= q && q <= b@.len() ==>
        table@[p]@[q]@ == damerau(a@, b@, p, q) && table@[p]@[q]@ <= p + q)]
    #[variant(a@.len() - i@)]
    while i < a.len() {
        let mut row: Vec<usize> = Vec::new();
        row.push(i + 1);
        let a_char = a[i];
        let mut db: usize = 0;
        let mut j: usize = 0;
        #[invariant(j@ <= b@.len() && row@.len() == j@ + 1)]
        #[invariant(db@ <= j@ && db@ == latest(b@, a_char, j@))]
        #[invariant(forall<q> 0 <= q && q <= j@ ==>
            row@[q]@ == damerau(a@, b@, i@ + 1, q) && row@[q]@ <= i@ + 1 + q)]
        #[variant(b@.len() - j@)]
        while j < b.len() {
            let b_char = b[j];
            let k = last_position(a, b_char, i);
            let insertion = table[i][j + 1] + 1;
            let deletion = row[j] + 1;
            let substitution = table[i][j] + if a_char == b_char { 0 } else { 1 };
            let mut value = min_distance(insertion, min_distance(deletion, substitution));
            if k != 0 && db != 0 {
                let transposition = table[k - 1][db - 1] + (i - k) + 1 + (j - db);
                value = min_distance(value, transposition);
            }
            proof_assert!(value@ == damerau(a@, b@, i@ + 1, j@ + 1));
            proof_assert!(value@ <= i@ + j@ + 2);
            if a_char == b_char {
                db = j + 1;
            }
            row.push(value);
            j += 1;
        }
        table.push(row);
        i += 1;
    }
    table[i][b.len()]
}

#[logic(open(crate))]
#[requires(0 <= i && i <= a.len() && 0 <= j && j <= b.len())]
#[variant(i + j)]
pub(crate) fn reduced(a: Seq<char>, b: Seq<char>, i: Int, j: Int) -> Int {
    pearlite! {
        if i == 0 { j } else if j == 0 { i } else {
            let ordinary = lower(
                reduced(a, b, i - 1, j) + 1,
                lower(reduced(a, b, i, j - 1) + 1,
                      reduced(a, b, i - 1, j - 1) + if a[i - 1] == b[j - 1] { 0 } else { 1 }));
            let k = latest(a, b[j - 1], i - 1);
            let l = latest(b, a[i - 1], j - 1);
            if a[i - 1] != b[j - 1] && 0 < k && k < i && 0 < l && l < j &&
                (i - k == 1 || j - l == 1)
            {
                lower(ordinary, reduced(a, b, k - 1, l - 1) + (i - k - 1) + 1 + (j - l - 1))
            } else { ordinary }
        }
    }
}

/// Compute the reduced transposition recurrence using the release's rolling row,
/// saved match-column, and saved last-match state transitions.
///
/// This verification adaptation scans earlier scalar positions for the latest
/// row index and uses explicit presence guards in place of sentinels.
#[requires(a@.len() + b@.len() < usize::MAX@)]
#[ensures(result@ == damerau(a@, b@, a@.len(), b@.len()))]
#[check(terminates)]
pub fn damerau_linear_scalars(a: &[char], b: &[char]) -> usize {
    let mut previous: Vec<usize> = Vec::new();
    let mut two_back: Vec<usize> = Vec::new();
    let mut saved: Vec<usize> = Vec::new();
    let mut j: usize = 0;
    #[invariant(j@ <= b@.len() + 1 && previous@.len() == j@ && two_back@.len() == j@ && saved@.len() == j@)]
    #[invariant(forall<q> 0 <= q && q < j@ ==> previous@[q]@ == q)]
    #[variant(b@.len() + 1 - j@)]
    while j <= b.len() {
        previous.push(j);
        two_back.push(0);
        saved.push(0);
        j += 1;
    }
    let mut i: usize = 0;
    #[invariant(i@ <= a@.len() && previous@.len() == b@.len() + 1 && two_back@.len() == b@.len() + 1 && saved@.len() == b@.len() + 1)]
    #[invariant(forall<q> 0 <= q && q <= b@.len() ==>
        previous@[q]@ == reduced(a@, b@, i@, q) && previous@[q]@ <= i@ + q)]
    #[invariant(forall<q> i@ > 0 && 0 <= q && q <= b@.len() ==>
        two_back@[q]@ == reduced(a@, b@, i@ - 1, q) && two_back@[q]@ <= i@ - 1 + q)]
    #[invariant(forall<q> 1 <= q && q < b@.len() ==>
                0 < latest(a@, b@[q], i@) && latest(a@, b@[q], i@) <= i@ ==>
            saved@[q]@ == reduced(a@, b@, latest(a@, b@[q], i@) - 1, q - 1) &&
            saved@[q]@ <= latest(a@, b@[q], i@) + q - 2)]
    #[variant(a@.len() - i@)]
    while i < a.len() {
        // Overwrite the row from two iterations ago, saving its current
        // diagonal before replacing the next cell.
        let a_char = a[i];
        let mut db: usize = 0;
        let mut t: usize = 0;
        let mut old_diag = two_back[0];
        two_back[0] = i + 1;
        let mut j: usize = 0;
        #[invariant(j@ <= b@.len() && two_back@.len() == b@.len() + 1 && saved@.len() == b@.len() + 1)]
        #[invariant(db@ <= j@ && db@ == latest(b@, a_char, j@))]
        #[invariant(i@ > 0 ==> old_diag@ == reduced(a@, b@, i@ - 1, j@) && old_diag@ <= i@ - 1 + j@)]
        #[invariant(i@ > 0 && db@ > 0 ==>
            t@ == reduced(a@, b@, i@ - 1, db@ - 1) && t@ <= i@ + db@ - 2)]
        #[invariant(forall<q> 0 <= q && q <= j@ ==>
            two_back@[q]@ == reduced(a@, b@, i@ + 1, q) && two_back@[q]@ <= i@ + 1 + q)]
        #[invariant(forall<q> i@ > 0 && j@ < q && q <= b@.len() ==>
            two_back@[q]@ == reduced(a@, b@, i@ - 1, q) && two_back@[q]@ <= i@ - 1 + q)]
        #[invariant(forall<q> 1 <= q && q < j@ ==>
                        0 < latest(a@, b@[q], i@ + 1) && latest(a@, b@[q], i@ + 1) <= i@ + 1 ==>
            saved@[q]@ == reduced(a@, b@, latest(a@, b@[q], i@ + 1) - 1, q - 1) &&
            saved@[q]@ <= latest(a@, b@[q], i@ + 1) + q - 2)]
        #[invariant(forall<q> 1 <= q && j@ <= q && q < b@.len() ==>
                        0 < latest(a@, b@[q], i@) && latest(a@, b@[q], i@) <= i@ ==>
            saved@[q]@ == reduced(a@, b@, latest(a@, b@[q], i@) - 1, q - 1) &&
            saved@[q]@ <= latest(a@, b@[q], i@) + q - 2)]
        #[variant(b@.len() - j@)]
        while j < b.len() {
            let b_char = b[j];
            let insertion = previous[j + 1] + 1;
            let deletion = two_back[j] + 1;
            let substitution = previous[j] + if a_char == b_char { 0 } else { 1 };
            let mut value = min_distance(insertion, min_distance(deletion, substitution));
            let k = last_position(a, b_char, i);
            if a_char == b_char {
                if j > 0 {
                    // The latest matching row will supply the saved match
                    // column's starting distance until another match occurs.
                    saved[j] = previous[j - 1];
                }
                t = old_diag;
                db = j + 1;
            } else if k != 0 && db != 0 {
                if db == j {
                    value = min_distance(value, saved[j] + (i + 1 - k));
                } else if k == i {
                    value = min_distance(value, t + (j + 1 - db));
                }
            }
            proof_assert!(value@ == reduced(a@, b@, i@ + 1, j@ + 1));
            proof_assert!(value@ <= i@ + j@ + 2);
            old_diag = two_back[j + 1];
            two_back[j + 1] = value;
            j += 1;
        }
        core::mem::swap(&mut two_back, &mut previous);
        i += 1;
    }
    proof_assert!(reduction_equivalence(a@, b@, a@.len(), b@.len()));
    previous[b.len()]
}

#[logic]
#[requires(0 <= p && p <= i && i <= a.len() && 0 <= q && q <= j && j <= b.len())]
#[ensures(damerau(a, b, i, j) <= damerau(a, b, p, q) + if i - p >= j - q { i - p } else { j - q })]
#[variant(i + j - p - q)]
fn ordinary_path_bound(a: Seq<char>, b: Seq<char>, p: Int, q: Int, i: Int, j: Int) {
    if pearlite! { p < i && q < j } {
        ordinary_path_bound(a, b, p, q, pearlite! { i - 1 }, pearlite! { j - 1 });
        proof_assert!(damerau(a, b, i, j) <= damerau(a, b, i - 1, j - 1) + 1);
    } else if pearlite! { p < i } {
        ordinary_path_bound(a, b, p, q, pearlite! { i - 1 }, j);
        proof_assert!(damerau(a, b, i, j) <= damerau(a, b, i - 1, j) + 1);
    } else if pearlite! { q < j } {
        ordinary_path_bound(a, b, p, q, i, pearlite! { j - 1 });
        proof_assert!(damerau(a, b, i, j) <= damerau(a, b, i, j - 1) + 1);
    }
}

#[logic]
#[requires(0 <= i && i <= a.len() && 0 <= j && j <= b.len())]
#[ensures(result && damerau(a, b, i, j) == reduced(a, b, i, j))]
#[variant(i + j)]
fn reduction_equivalence(a: Seq<char>, b: Seq<char>, i: Int, j: Int) -> bool {
    if pearlite! { i > 0 && j > 0 } {
        reduction_equivalence(a, b, pearlite! { i - 1 }, j);
        reduction_equivalence(a, b, i, pearlite! { j - 1 });
        reduction_equivalence(a, b, pearlite! { i - 1 }, pearlite! { j - 1 });
        let k = pearlite! { latest(a, b[j - 1], i - 1) };
        let l = pearlite! { latest(b, a[i - 1], j - 1) };
        if pearlite! { 0 < k && k < i && 0 < l && l < j } {
            let p = pearlite! { k - 1 };
            let q = pearlite! { l - 1 };
            if pearlite! { a[i - 1] == b[j - 1] } {
                ordinary_path_bound(a, b, p, q, pearlite! { i - 1 }, pearlite! { j - 1 });
                proof_assert!(
                    damerau(a, b, i - 1, j - 1) <= damerau(a, b, p, q) + i - k + j - l - 1
                );
            } else if pearlite! { i - k > 1 && j - l > 1 } {
                ordinary_path_bound(a, b, p, q, pearlite! { i - 1 }, pearlite! { j - 1 });
                proof_assert!(
                    damerau(a, b, i - 1, j - 1) + 1 <= damerau(a, b, p, q) + i - k + j - l - 1
                );
            } else {
                reduction_equivalence(a, b, p, q);
            }
        }
    }
    true
}

/// Compute the Damerau–Levenshtein prefix recurrence over UTF-8 scalars
/// using the verified rolling-row adaptation.
#[requires(a@.len() + b@.len() < usize::MAX@)]
#[ensures(result@ == damerau(a@, b@, a@.len(), b@.len()))]
#[check(terminates)]
pub fn damerau_levenshtein(a: &str, b: &str) -> usize {
    damerau_linear_scalars(&scalars::scalars(a), &scalars::scalars(b))
}
