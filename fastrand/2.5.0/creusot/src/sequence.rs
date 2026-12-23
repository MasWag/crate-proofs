use creusot_std::prelude::*;

#[logic(open)]
pub fn fill_words(length: Int) -> Int {
    (length + 7) / 8
}

#[logic(open)]
pub fn little_endian_byte(word: u64, offset: Int) -> Int {
    pearlite! { (word@ / (8 * offset).pow2()) % 256 }
}

#[requires(offset@ < 8)]
#[ensures(result@ == little_endian_byte(word, offset@))]
#[check(terminates)]
fn word_byte(word: u64, offset: usize) -> u8 {
    // A right shift by a multiple of eight is division by that power of two.
    let divisor = match offset {
        0 => 1,
        1 => 0x100,
        2 => 0x1_0000,
        3 => 0x100_0000,
        4 => 0x1_0000_0000,
        5 => 0x100_0000_0000,
        6 => 0x1_0000_0000_0000,
        _ => 0x100_0000_0000_0000,
    };
    proof_assert!(divisor@ == (8 * offset@).pow2());
    ((word / divisor) % 256) as u8
}

#[requires(words@.len() == fill_words(slice@.len()))]
#[ensures((^slice)@.len() == slice@.len())]
#[ensures(forall<k: Int> 0 <= k && k < slice@.len() ==>
    (^slice)@[k]@ == little_endian_byte(words@[k / 8], k % 8))]
#[check(terminates)]
pub fn fill(slice: &mut [u8], words: &[u64]) {
    let mut pos = 0;
    let length = slice.len();
    #[invariant(pos@ <= length@ && length@ == slice@.len())]
    #[invariant(pos@ < length@ ==> pos@ % 8 == 0)]
    #[invariant(forall<k: Int> 0 <= k && k < pos@ ==>
        slice@[k]@ == little_endian_byte(words@[k / 8], k % 8))]
    #[variant(length@ - pos@)]
    while pos < length {
        let block = pos / 8;
        let word = words[block];
        let mut offset = 0;
        #[invariant(pos@ <= length@ && length@ == slice@.len())]
        #[invariant(offset@ <= 8 && pos@ == block@ * 8 + offset@)]
        #[invariant(word == words@[block@] && block@ < words@.len())]
        #[invariant(forall<k: Int> 0 <= k && k < pos@ ==>
            slice@[k]@ == little_endian_byte(words@[k / 8], k % 8))]
        #[variant(8 - offset@)]
        while offset < 8 && pos < length {
            proof_assert!(pos@ / 8 == block@ && pos@ % 8 == offset@);
            slice[pos] = word_byte(word, offset);
            pos += 1;
            offset += 1;
        }
    }
}

#[requires(indices@.len() == if source@.len() == 0 { 0 } else { 1 })]
#[requires(source@.len() > 0 ==> indices@[0]@ < source@.len())]
#[ensures(result == if source@.len() == 0 { None } else { Some(&source@[indices@[0]@]) })]
#[check(terminates)]
pub fn choice<'a, T>(source: &'a [T], indices: &[usize]) -> Option<&'a T> {
    if source.is_empty() {
        None
    } else {
        Some(&source[indices[0]])
    }
}

#[logic(open)]
pub fn shuffle_steps(length: Int) -> Int {
    if length == 0 { 0 } else { length - 1 }
}

/// Trace a final position backwards through the specified swaps.
#[logic(open)]
#[variant(steps)]
pub fn shuffled_position(indices: Seq<usize>, steps: Int, slot: Int) -> Int {
    pearlite! {
        if steps <= 0 {
            slot
        } else {
            let index = indices[steps - 1]@;
            let prev = if slot == steps { index } else if slot == index { steps } else { slot };
            shuffled_position(indices, steps - 1, prev)
        }
    }
}

#[requires(indices@.len() == shuffle_steps(slice@.len()))]
#[requires(forall<k: Int> 0 <= k && k < indices@.len() ==> indices@[k]@ <= k + 1)]
#[ensures((^slice)@.len() == slice@.len())]
#[ensures((^slice)@.permutation_of(slice@))]
#[ensures(forall<slot: Int> 0 <= slot && slot < slice@.len() ==>
    (^slice)@[slot] == slice@[shuffled_position(indices@, indices@.len(), slot)])]
#[check(terminates)]
pub fn shuffle<T>(slice: &mut [T], indices: &[usize]) {
    let _initial = snapshot!(slice@);
    let count = indices.len();
    let mut step = 0;
    #[invariant(step@ <= count@)]
    #[invariant(slice@.len() == _initial.len())]
    #[invariant(slice@.permutation_of(*_initial))]
    #[invariant(forall<slot: Int> 0 <= slot && slot < _initial.len() ==>
        slice@[slot] == _initial[shuffled_position(indices@, step@, slot)])]
    #[variant(count@ - step@)]
    while step < count {
        let position = step + 1;
        let index = indices[step];
        let _previous = snapshot!(slice@);
        slice.swap(position, index);
        proof_assert!(forall<slot: Int> 0 <= slot && slot < _initial.len() ==>
            shuffled_position(indices@, position@, slot)
                == shuffled_position(indices@, step@,
                    if slot == position@ { index@ } else if slot == index@ { position@ } else { slot }));
        proof_assert!(slice@.permutation_of(*_previous));
        step += 1;
    }
}

#[logic(open)]
pub fn reservoir_size(length: Int, amount: Int) -> Int {
    if length < amount { length } else { amount }
}

/// Trace a reservoir slot to the last replacing draw, or its original position.
#[logic(open)]
#[variant(seen - filled)]
pub fn reservoir_position(indices: Seq<usize>, filled: Int, seen: Int, slot: Int) -> Int {
    pearlite! {
        if seen <= filled {
            slot
        } else if indices[seen - filled - 1]@ == slot {
            seen - 1
        } else {
            reservoir_position(indices, filled, seen - 1, slot)
        }
    }
}

#[requires(indices@.len() == source@.len() - reservoir_size(source@.len(), amount@))]
#[requires(forall<k: Int> 0 <= k && k < indices@.len() ==> indices@[k]@ <= amount@ + k)]
#[requires(amount@ * creusot_std::std::mem::size_of_logic::<T>() <= isize::MAX@)]
#[requires(source@.len() < amount@ ==> 3 * source@.len() <= usize::MAX@)]
#[ensures(result@.len() == reservoir_size(source@.len(), amount@))]
#[ensures(forall<slot: Int> 0 <= slot && slot < result@.len() ==>
    result@[slot] == source@[reservoir_position(indices@, result@.len(), source@.len(), slot)])]
#[ensures(forall<slot: Int> 0 <= slot && slot < result@.len() ==>
    0 <= reservoir_position(indices@, result@.len(), source@.len(), slot)
    && reservoir_position(indices@, result@.len(), source@.len(), slot) < source@.len())]
#[ensures(forall<a: Int, b: Int> 0 <= a && a < b && b < result@.len() ==>
    reservoir_position(indices@, result@.len(), source@.len(), a)
        != reservoir_position(indices@, result@.len(), source@.len(), b))]
#[check(terminates)]
pub fn choose_multiple<T: Copy>(source: &[T], amount: usize, indices: &[usize]) -> Vec<T> {
    let mut reservoir = Vec::with_capacity(amount);
    let length = source.len();
    let filled = if length < amount { length } else { amount };
    let mut pos = 0;
    #[invariant(pos@ <= filled@ && reservoir@.len() == pos@)]
    #[invariant(forall<slot: Int> 0 <= slot && slot < pos@ ==> reservoir@[slot] == source@[slot])]
    #[variant(filled@ - pos@)]
    while pos < filled {
        reservoir.push(source[pos]);
        pos += 1;
    }

    if filled == amount {
        #[invariant(filled@ <= pos@ && pos@ <= length@ && reservoir@.len() == filled@)]
        #[invariant(forall<slot: Int> 0 <= slot && slot < filled@ ==>
            reservoir@[slot] == source@[reservoir_position(indices@, filled@, pos@, slot)])]
        #[invariant(forall<slot: Int> 0 <= slot && slot < filled@ ==>
            0 <= reservoir_position(indices@, filled@, pos@, slot)
            && reservoir_position(indices@, filled@, pos@, slot) < pos@)]
        #[invariant(forall<a: Int, b: Int> 0 <= a && a < b && b < filled@ ==>
            reservoir_position(indices@, filled@, pos@, a) != reservoir_position(indices@, filled@, pos@, b))]
        #[variant(length@ - pos@)]
        while pos < length {
            let index = indices[pos - amount];
            if index < amount {
                reservoir[index] = source[pos];
            }
            proof_assert!(forall<slot: Int> 0 <= slot && slot < filled@ ==>
                reservoir_position(indices@, filled@, pos@ + 1, slot)
                    == if index@ == slot { pos@ } else { reservoir_position(indices@, filled@, pos@, slot) });
            pos += 1;
        }
    } else if reservoir.capacity() > 3 * reservoir.len() {
        reservoir.shrink_to_fit();
    }
    reservoir
}
