use crate::spec::*;
use creusot_std::prelude::*;

// A suffix is a candidate final token if a forward step starting at its
// head would consume it completely, including the lone illegal byte case.
#[logic(open(crate))]
pub fn candidate(s: Seq<u8>) -> bool {
    pearlite! { s.len() == 1 || good(s) || incomplete(s) }
}

// A token can contain continuation bytes only after its first byte.
#[logic]
#[requires(candidate(s))]
#[requires(0 < i && i < s.len())]
#[ensures(continuation(s[i]@))]
pub fn interior(s: Seq<u8>, i: Int) {
    proof_assert!(i == 1 || i == 2 || i == 3);
}

#[logic]
#[requires(continuation(s[0]@) && 1 < s.len())]
#[ensures(!candidate(s))]
pub fn continuation_cannot_start(s: Seq<u8>) {}

// When a front step leaves bytes behind, the entire input cannot form one token.
#[logic]
#[requires(front_step(s, rest, item) && rest.len() > 0)]
#[ensures(!candidate(s))]
pub fn front_proper(s: Seq<u8>, rest: Seq<u8>, item: Option<char>) {
    let k = s.len() - rest.len();
    let word = s.subsequence(0, k);
    proof_assert!(word[0] == s[0]);
    if s.len() <= 4 {
        proof_assert!(s.subsequence(0, s.len()).ext_eq(s));
        proof_assert!(s.subsequence(0, s.len()) == s);
    }
}

#[logic]
#[requires(front_step(s, rest, item))]
#[requires(0 < i && i < s.len() - rest.len())]
#[ensures(continuation(s[i]@))]
pub fn front_interior(s: Seq<u8>, rest: Seq<u8>, item: Option<char>, i: Int) {
    let word = s.subsequence(0, s.len() - rest.len());
    interior(word, i);
}

#[logic(open(crate))]
pub fn front_width(s: Seq<u8>) -> Int {
    pearlite! {
        if s.len() >= 4 && candidate(s.subsequence(0, 4)) { 4 }
        else if s.len() >= 3 && candidate(s.subsequence(0, 3)) { 3 }
        else if s.len() >= 2 && candidate(s.subsequence(0, 2)) { 2 }
        else if s.len() > 0 { 1 } else { 0 }
    }
}

#[logic]
#[requires(front_step(s, rest, item))]
#[ensures(front_width(s) == s.len() - rest.len())]
pub fn front_span(s: Seq<u8>, rest: Seq<u8>, item: Option<char>) {
    let k = s.len() - rest.len();
    let word = s.subsequence(0, k);
    proof_assert!(word[0] == s[0]);
    if s.len() >= 2 {
        proof_assert!(s.subsequence(0, 2)[0] == word[0]);
    }
    if s.len() >= 3 {
        proof_assert!(s.subsequence(0, 3)[0] == word[0]);
    }
    if s.len() >= 4 {
        proof_assert!(s.subsequence(0, 4)[0] == word[0]);
    }
}

#[logic(open(crate))]
#[variant(s.len())]
pub fn token_count(s: Seq<u8>) -> Int {
    pearlite! {
        if s.len() == 0 { 0 } else {
            1 + token_count(s.subsequence(front_width(s), s.len()))
        }
    }
}

#[logic]
#[requires(front_step(s, rest, item))]
#[ensures(token_count(s) == 1 + token_count(rest))]
#[ensures(rest.len() < s.len())]
pub fn count_step(s: Seq<u8>, rest: Seq<u8>, item: Option<char>) {
    front_span(s, rest, item);
}

#[logic]
#[variant(s.len())]
#[ensures(0 <= token_count(s) && token_count(s) <= s.len())]
#[ensures(s.len() <= 4 * token_count(s))]
pub fn count_bounds(s: Seq<u8>) {
    if s.len() > 0 {
        count_bounds(s.subsequence(front_width(s), s.len()));
    }
}

#[logic(open(crate))]
pub fn back_width(s: Seq<u8>) -> Int {
    pearlite! {
        let n = s.len();
        if n >= 4 && candidate(s.subsequence(n - 4, n)) { 4 }
        else if n >= 3 && candidate(s.subsequence(n - 3, n)) { 3 }
        else if n >= 2 && candidate(s.subsequence(n - 2, n)) { 2 }
        else if n > 0 { 1 } else { 0 }
    }
}

#[logic]
#[requires(0 < s.len())]
#[ensures(1 <= back_width(s) && back_width(s) <= s.len())]
#[ensures(candidate(s.subsequence(s.len() - back_width(s), s.len())))]
pub fn back_candidate(s: Seq<u8>) {}

#[logic]
#[requires(0 <= i && i < s.len())]
#[requires(candidate(s.subsequence(i, s.len())))]
#[ensures(s.len() - i <= back_width(s))]
pub fn back_maximal(s: Seq<u8>, i: Int) {
    proof_assert!(s.len() - i <= 4);
    proof_assert!(s.len() - i == 1 || s.len() - i == 2 || s.len() - i == 3 || s.len() - i == 4);
}

#[logic]
#[requires(back_step(s, rest, item))]
#[ensures(back_width(s) == s.len() - rest.len())]
pub fn back_span(s: Seq<u8>, rest: Seq<u8>, item: Option<char>) {
    let n = s.len();
    let k = n - rest.len();
    let word = s.subsequence(n - k, n);
    back_maximal(s, n - k);
    back_candidate(s);
    let i = n - back_width(s);
    let longer = s.subsequence(i, n);
    if k < back_width(s) {
        match item {
            Some(_) => {
                interior(longer, n - k - i);
                proof_assert!(continuation(word[0]@));
                proof_assert!(width(word[0]@) == 0);
            }
            None => {
                proof_assert!(back_width(s) == 2 || back_width(s) == 3 || back_width(s) == 4);
            }
        }
    }
}

#[logic]
#[requires(0 <= start && start <= cut && cut <= s.len())]
#[ensures(s.subsequence(start,s.len()).subsequence(cut-start,s.len()-start) == s.subsequence(cut,s.len()))]
pub fn subsuffix(s: Seq<u8>, start: Int, cut: Int) {
    proof_assert!(s
        .subsequence(start, s.len())
        .subsequence(cut - start, s.len() - start)
        .ext_eq(s.subsequence(cut, s.len())));
}

#[logic]
#[requires(0 < s.len())]
#[ensures(candidate(s.subsequence(0,front_width(s))))]
#[ensures(1 <= front_width(s) && front_width(s) <= s.len())]
pub fn front_candidate(s: Seq<u8>) {}

#[logic]
#[requires(candidate(s))]
#[ensures(front_width(s) == s.len())]
pub fn front_whole(s: Seq<u8>) {
    proof_assert!(s.subsequence(0, s.len()).ext_eq(s));
    proof_assert!(1 <= s.len() && s.len() <= 4);
}

#[logic]
#[requires(0 < front_width(s) && front_width(s) < s.len())]
#[ensures(back_width(s) == back_width(s.subsequence(front_width(s), s.len())))]
pub fn back_skip_front(s: Seq<u8>) {
    let n = s.len();
    let f = front_width(s);
    let r = s.subsequence(f, n);
    let i = n - back_width(s);
    let j = n - back_width(r);
    back_candidate(s);
    back_candidate(r);
    front_candidate(s);
    if i < f {
        if i == 0 {
            proof_assert!(s.subsequence(0, n).ext_eq(s));
            front_whole(s);
        } else {
            interior(s.subsequence(0, f), i);
            proof_assert!(continuation(s.subsequence(i,n)[0]@));
            continuation_cannot_start(s.subsequence(i, n));
        }
    }
    subsuffix(s, f, i);
    back_maximal(r, i - f);
    subsuffix(s, f, j);
    back_maximal(s, j);
}

/// Every element is one token's exact bytes in forward order. Its validity
/// and scalar follow from good and scalar on those bytes.
#[logic(open(crate))]
#[variant(s.len())]
pub fn words(s: Seq<u8>) -> Seq<Seq<u8>> {
    pearlite! {
        if s.len() == 0 { Seq::empty() } else {
            let f = front_width(s);
            words(s.subsequence(f, s.len())).push_front(s.subsequence(0, f))
        }
    }
}

#[logic]
#[requires(front_step(s, rest, item))]
#[ensures(words(s) == words(rest).push_front(s.subsequence(0, s.len()-rest.len())))]
#[ensures((match item { Some(_) => true, None => false }) == good(s.subsequence(0, s.len()-rest.len())))]
pub fn front_partition(s: Seq<u8>, rest: Seq<u8>, item: Option<char>) {
    front_span(s, rest, item);
    proof_assert!(1 <= s.len() - rest.len() && s.len() - rest.len() <= 4);
}

#[logic]
#[requires(0 <= start && start <= cut && cut <= s.len())]
#[ensures(s.subsequence(0,cut).subsequence(0,start) == s.subsequence(0,start))]
#[ensures(s.subsequence(0,cut).subsequence(start,cut) == s.subsequence(start,s.len()).subsequence(0,cut-start))]
pub fn subprefix(s: Seq<u8>, start: Int, cut: Int) {
    proof_assert!(s
        .subsequence(0, cut)
        .subsequence(0, start)
        .ext_eq(s.subsequence(0, start)));
    proof_assert!(s
        .subsequence(0, cut)
        .subsequence(start, cut)
        .ext_eq(s.subsequence(start, s.len()).subsequence(0, cut - start)));
}

// Truncating at a later token boundary leaves the first token intact.
#[logic]
#[requires(front_width(s) <= cut && cut <= s.len())]
#[ensures(front_width(s.subsequence(0,cut)) == front_width(s))]
pub fn front_truncate(s: Seq<u8>, cut: Int) {
    if cut >= 4 {
        subprefix(s, 4, cut);
    }
    if cut >= 3 {
        subprefix(s, 3, cut);
    }
    if cut >= 2 {
        subprefix(s, 2, cut);
    }
}

#[logic]
#[ensures(middle.push_back(last).push_front(head) == middle.push_front(head).push_back(last))]
pub fn ends_commute(middle: Seq<Seq<u8>>, head: Seq<u8>, last: Seq<u8>) {
    let left = middle.push_back(last).push_front(head);
    let right = middle.push_front(head).push_back(last);
    proof_assert!(left.len() == right.len() && left.len() == middle.len() + 2);
    proof_assert!(left[0] == head && right[0] == head);
    proof_assert!(left[middle.len() + 1] == last && right[middle.len() + 1] == last);
    proof_assert!(forall<i: Int> 0 < i && i <= middle.len() ==> left[i] == middle[i-1] && right[i] == middle[i-1]);
    proof_assert!(forall<i: Int> 0 <= i && i < left.len() ==> left[i] == right[i]);
    proof_assert!(left.ext_eq(right));
}

#[logic]
#[requires(0 < s.len())]
#[variant(s.len())]
#[ensures({
    let i = s.len()-back_width(s);
    words(s) == words(s.subsequence(0,i)).push_back(s.subsequence(i,s.len()))
})]
pub fn last_partition(s: Seq<u8>) {
    let n = s.len();
    let f = front_width(s);
    let head = s.subsequence(0, f);
    let r = s.subsequence(f, n);
    let i = n - back_width(s);
    let before = s.subsequence(0, i);
    let last = s.subsequence(i, n);
    front_candidate(s);
    back_candidate(s);
    if f == n {
        proof_assert!(s.subsequence(0, n).ext_eq(s));
        back_maximal(s, 0);
        proof_assert!(words(r).len() == 0 && words(before).len() == 0);
        proof_assert!(words(r)
            .push_front(head)
            .ext_eq(words(before).push_back(last)));
    } else {
        back_skip_front(s);
        back_candidate(r);
        last_partition(r);
        subsuffix(s, f, i);
        subprefix(s, f, i);
        front_truncate(s, i);
        let middle = words(r.subsequence(0, i - f));
        proof_assert!(words(r) == middle.push_back(last));
        proof_assert!(words(before) == middle.push_front(head));
        ends_commute(middle, head, last);
    }
}

#[logic]
#[requires(back_step(s, rest, item))]
#[ensures(words(s) == words(rest).push_back(s.subsequence(rest.len(),s.len())))]
#[ensures((match item { Some(_) => true, None => false }) == good(s.subsequence(rest.len(),s.len())))]
pub fn back_partition(s: Seq<u8>, rest: Seq<u8>, item: Option<char>) {
    back_span(s, rest, item);
    last_partition(s);
    proof_assert!(1 <= s.len() - rest.len() && s.len() - rest.len() <= 4);
}

#[logic]
#[requires(front_step(s, rest, token))]
#[requires(1 <= w && w <= s.len())]
#[requires(good(s.subsequence(0,w)) && scalar(s.subsequence(0,w)) == c@)]
#[ensures(token == Some(c) && s.len() - rest.len() == w)]
pub fn front_well_formed(s: Seq<u8>, rest: Seq<u8>, token: Option<char>, c: char, w: Int) {
    let k = s.len() - rest.len();
    proof_assert!(s.subsequence(0, k)[0] == s.subsequence(0, w)[0]);
    proof_assert!(w == 1 || w == 2 || w == 3 || w == 4);
}

#[logic]
#[requires(back_step(s, rest, token))]
#[requires(1 <= w && w <= s.len())]
#[requires(good(s.subsequence(s.len()-w,s.len())) && scalar(s.subsequence(s.len()-w,s.len())) == c@)]
#[ensures(token == Some(c) && s.len() - rest.len() == w)]
pub fn back_well_formed(s: Seq<u8>, rest: Seq<u8>, token: Option<char>, c: char, w: Int) {
    let n = s.len();
    let k = n - rest.len();
    let word = s.subsequence(n - w, n);
    let selected = s.subsequence(n - k, n);
    proof_assert!(w == 1 || w == 2 || w == 3 || w == 4);
    match token {
        Some(_) => {
            if k < w {
                interior(word, w - k);
                proof_assert!(continuation(selected[0]@));
            }
            if w < k {
                interior(selected, k - w);
                proof_assert!(continuation(word[0]@));
            }
        }
        None => {}
    }
}

#[logic]
#[variant(s.len())]
#[ensures(token_count(s) == words(s).len())]
pub fn count_is_partition_length(s: Seq<u8>) {
    if s.len() > 0 {
        count_is_partition_length(s.subsequence(front_width(s), s.len()));
    }
}
