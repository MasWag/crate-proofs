use creusot_std::prelude::*;

#[logic(open(crate))]
pub(crate) fn lower(x: Int, y: Int) -> Int {
    pearlite! { if x <= y { x } else { y } }
}

#[logic(open(crate))]
#[requires(0 <= i && i <= a.len() && i <= b.len())]
#[variant(i)]
pub(crate) fn mismatch(a: Seq<char>, b: Seq<char>, i: Int) -> Int {
    pearlite! {
        if i == 0 { 0 } else {
            mismatch(a, b, i - 1) + if a[i - 1] == b[i - 1] { 0 } else { 1 }
        }
    }
}

#[logic(open(crate))]
#[requires(0 <= i && i <= a.len() && 0 <= j && j <= b.len())]
#[variant(i + j)]
pub(crate) fn lev(a: Seq<char>, b: Seq<char>, i: Int, j: Int) -> Int {
    pearlite! {
        if i == 0 { j } else if j == 0 { i } else {
            let cost = if a[i - 1] == b[j - 1] { 0 } else { 1 };
            lower(lev(a, b, i - 1, j) + 1,
                lower(lev(a, b, i, j - 1) + 1, lev(a, b, i - 1, j - 1) + cost))
        }
    }
}

#[logic(open(crate))]
#[requires(0 <= i && i <= a.len() && 0 <= j && j <= b.len())]
#[variant(i + j)]
pub(crate) fn osa(a: Seq<char>, b: Seq<char>, i: Int, j: Int) -> Int {
    pearlite! {
        if i == 0 { j } else if j == 0 { i } else {
            let cost = if a[i - 1] == b[j - 1] { 0 } else { 1 };
            let ordinary = lower(osa(a, b, i - 1, j) + 1,
                lower(osa(a, b, i, j - 1) + 1, osa(a, b, i - 1, j - 1) + cost));
            if 2 <= i && 2 <= j && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                lower(ordinary, osa(a, b, i - 2, j - 2) + 1)
            } else { ordinary }
        }
    }
}
