use creusot_std::prelude::*;

#[logic(open(self))]
fn eligible(a: Seq<char>, b: Seq<char>, r: Int, i: Int, j: Int) -> bool {
    pearlite! {
        0 <= j && j < b.len() && i - r <= j && j <= i + r && a[i] == b[j]
    }
}

#[logic(open(self))]
fn used(pairs: Seq<usize>, i: Int, j: Int) -> bool {
    pearlite! {
        exists<k: Int> 0 <= k && k < i && pairs[k]@ == j
    }
}

#[logic(open(self))]
fn greedy(a: Seq<char>, b: Seq<char>, r: Int, pairs: Seq<usize>, i: Int) -> bool {
    pearlite! {
        let j = pairs[i]@;
        if j == b.len() {
            forall<k: Int> eligible(a, b, r, i, k) ==> used(pairs, i, k)
        } else {
            eligible(a, b, r, i, j) && !used(pairs, i, j)
            && (forall<k: Int> eligible(a, b, r, i, k) && k < j ==> used(pairs, i, k))
        }
    }
}

#[logic(open(self))]
fn radius(m: Int, n: Int) -> Int {
    pearlite! {
        let h = (if m > n { m } else { n }) / 2;
        if h > 0 { h - 1 } else { 0 }
    }
}

/// Selects the least unused eligible right index for each left index.
/// A value equal to `b.len()` marks an unmatched left index.
#[check(terminates)]
#[requires(a@.len() <= isize::MAX@ / 8 && b@.len() <= isize::MAX@)]
#[requires(a@.len() + radius(a@.len(), b@.len()) <= usize::MAX@)]
#[ensures(result@.len() == a@.len())]
#[ensures(forall<i: Int> 0 <= i && i < a@.len() ==> greedy(a@, b@, radius(a@.len(), b@.len()), result@, i))]
pub fn jaro_pairs(a: &[char], b: &[char]) -> Vec<usize> {
    let m = a.len();
    let n = b.len();
    let half = (if m > n { m } else { n }) / 2;
    let r = if half > 0 { half - 1 } else { 0 };
    proof_assert!(r@ == radius(a@.len(), b@.len()));
    let mut pairs = Vec::new();
    let mut taken = Vec::new();
    #[invariant(taken@.len() <= n@)]
    #[invariant(forall<k: Int> 0 <= k && k < taken@.len() ==> !taken@[k])]
    #[variant(n@ - taken@.len())]
    while taken.len() < n {
        taken.push(false);
    }
    let mut i = 0;
    #[invariant(m@ == a@.len() && n@ == b@.len())]
    #[invariant(r@ == radius(m@, n@) && 0 <= r@ && r@ <= m@ + n@)]
    #[invariant(0 <= i@ && i@ <= m@ && pairs@.len() == i@)]
    #[invariant(taken@.len() == n@)]
    #[invariant(forall<k: Int> 0 <= k && k < i@ ==> greedy(a@, b@, r@, pairs@, k))]
    #[invariant(forall<k: Int> 0 <= k && k < n@ ==> taken@[k] == used(pairs@, i@, k))]
    #[variant(m@ - i@)]
    while i < m {
        let start = if i > r { i - r } else { 0 };
        proof_assert!(i@ + r@ + 1 <= usize::MAX@);
        let high = i + r + 1;
        let end = if high < n { high } else { n };
        let mut j = start;
        #[invariant(j@ >= start@ && (j@ <= end@ || j@ == start@))]
        #[invariant(forall<k: Int> eligible(a@, b@, r@, i@, k) && k < j@ ==> taken@[k])]
        #[variant(if j@ < end@ { end@ - j@ } else { 0 })]
        while j < end && (a[i] != b[j] || taken[j]) {
            j += 1;
        }
        let selected = if j < end {
            j
        } else {
            n
        };
        let old_pairs = snapshot!(pairs@);
        let old_taken = snapshot!(taken@);
        proof_assert!(selected@ == n@ ||
            (eligible(a@, b@, r@, i@, selected@) && !used(*old_pairs, i@, selected@)));
        if selected != n {
            taken[selected] = true;
        }
        pairs.push(selected);
        proof_assert!(forall<k: Int> 0 <= k && k < i@ ==> pairs@[k] == (*old_pairs)[k]);
        proof_assert!(forall<k: Int> 0 <= k && k <= i@ ==>
            forall<l: Int> used(pairs@, k, l) == used(*old_pairs, k, l));
        proof_assert!(forall<k: Int> 0 <= k && k < i@ ==>
            greedy(a@, b@, r@, pairs@, k));
        proof_assert!(greedy(a@, b@, r@, pairs@, i@));
        proof_assert!(forall<k: Int> 0 <= k && k < n@ ==>
            used(pairs@, i@ + 1, k) == (used(*old_pairs, i@, k) || selected@ == k));
        proof_assert!(forall<k: Int> 0 <= k && k < n@ ==>
            taken@[k] == ((*old_taken)[k] || selected@ == k));
        i += 1;
    }
    pairs
}
