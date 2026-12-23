use creusot_std::prelude::*;

#[requires(start@ <= values@.len())]
#[ensures((^values)@ == values@.subsequence(0, start@)
    .concat(values@.subsequence(start@, values@.len()).reverse()))]
pub(crate) fn reverse_from<T>(values: &mut [T], start: usize) {
    let original = snapshot! { values@ };
    let mut front = start;
    let mut back = values.len();
    let end = back;
    #[invariant(start@ <= front@ && front@ <= back@ && back@ <= end@)]
    #[invariant(front@ - start@ == end@ - back@)]
    #[invariant(values@.len() == end@)]
    #[invariant(forall<k: Int> 0 <= k && k < start@ ==> values@[k] == original[k])]
    #[invariant(forall<k: Int> front@ <= k && k < back@ ==> values@[k] == original[k])]
    #[invariant(forall<k: Int> start@ <= k && k < front@ || back@ <= k && k < end@ ==>
        values@[k] == original[start@ + end@ - k - 1])]
    while back - front > 1 {
        back -= 1;
        let old = snapshot! { values@ };
        proof_assert! { old[front@] == original[front@] && old[back@] == original[back@] };
        values.swap(front, back);
        proof_assert! { values@[front@] == original[back@] && values@[back@] == original[front@] };
        proof_assert! { forall<x: Int> 0 <= x && x < end@ && x != front@ && x != back@ ==>
            values@[x] == old[x] };
        front += 1;
    }
    proof_assert! { values@.ext_eq(original.subsequence(0, start@)
        .concat(original.subsequence(start@, end@).reverse())) };
}
