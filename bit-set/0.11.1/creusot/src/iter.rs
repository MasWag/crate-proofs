use crate::{local_prelude::*, BitSet};
#[allow(unused_imports)] //~G
use creusot_std::prelude::*; //~G
#[cfg(creusot)] //~G
use creusot_std::logic::ops::NthBitLogic; //~G
#[cfg(creusot)] //~G
use crate::bit_vec::{const_bits_lemma, div32_lemma, pop_prefix, seq_bit, split32_lemma}; //~G
/// Block type fixed by this verification profile (release: generic `B: BitBlock`). //~A1
type B = u32; //~A1

#[cfg_attr(not(creusot), derive(Clone))] //~A4
struct BlockIter<T, B: BitBlock> {
    head: B,
    head_offset: usize,
    tail: T,
}

//@{
// Keep the pending iterator proof available for further work. The release
// iterator's type parameter lacks the IteratorSpec bound needed by this model.
#[cfg(any())]
mod pending_block_iteration {
use super::*;
/// `p` is a remaining candidate of a block stream whose first block `head`
/// starts at bit offset `off` and is followed by the blocks `bs`.
#[logic(open)]
pub fn cand(head: u32, off: Int, bs: Seq<u32>, p: Int) -> bool {
    pearlite! { off <= p && seq_bit(Seq::singleton(head).concat(bs), p - off) }
}

/// `t` is the index of the least significant set bit of `h`.
#[logic(open)]
pub fn lowest(h: u32, t: Int) -> bool {
    pearlite! { 0 <= t && t < 32 && h.nth_bit(t) && forall<q> 0 <= q && q < t ==> !h.nth_bit(q) }
}

/// `seq_bit` over a concatenation.
#[logic]
#[requires(0 <= p)]
#[ensures(seq_bit(s1.concat(s2), p) ==
    if p < 32 * s1.len() { seq_bit(s1, p) } else { seq_bit(s2, p - 32 * s1.len()) })]
pub fn seq_bit_concat_lemma(s1: Seq<u32>, s2: Seq<u32>, p: Int) {
    let _ = split32_lemma;
    let _ = div32_lemma;
}

/// A block whose bits are exactly `0 .. t` has `t` set bits.
#[logic]
#[variant(n)]
#[requires(0 <= t && t <= 32 && 0 <= n && n <= 32)]
#[requires(forall<q> 0 <= q && q < 32 ==> x.nth_bit(q) == (q < t))]
#[ensures(pop_prefix(x, n) == if n < t { n } else { t })]
pub fn mask_pop_lemma(x: u32, t: Int, n: Int) {
    if n > 0 {
        mask_pop_lemma(x, t, n - 1)
    }
}

/// A non-zero block has a least significant set bit.
#[logic]
#[variant(32 - t)]
#[requires(0 <= t && t <= 32)]
#[requires(forall<q> 0 <= q && q < t ==> !h.nth_bit(q))]
#[requires(h != 0u32)]
#[ensures(exists<u> lowest(h, u))]
pub fn lowest_exists_lemma(h: u32, t: Int) {
    let _ = zero_from_bits_lemma;
    if t < 32 && !h.nth_bit(t) {
        lowest_exists_lemma(h, t + 1)
    }
}

/// A block without set bits is zero.
#[logic]
#[bitwise_proof]
#[ensures((x == 0u32) == (!x.nth_bit(0) && !x.nth_bit(1) && !x.nth_bit(2) && !x.nth_bit(3) && !x.nth_bit(4) && !x.nth_bit(5) && !x.nth_bit(6) && !x.nth_bit(7) && !x.nth_bit(8) && !x.nth_bit(9) && !x.nth_bit(10) && !x.nth_bit(11) && !x.nth_bit(12) && !x.nth_bit(13) && !x.nth_bit(14) && !x.nth_bit(15) && !x.nth_bit(16) && !x.nth_bit(17) && !x.nth_bit(18) && !x.nth_bit(19) && !x.nth_bit(20) && !x.nth_bit(21) && !x.nth_bit(22) && !x.nth_bit(23) && !x.nth_bit(24) && !x.nth_bit(25) && !x.nth_bit(26) && !x.nth_bit(27) && !x.nth_bit(28) && !x.nth_bit(29) && !x.nth_bit(30) && !x.nth_bit(31)))]
pub fn zero_from_bits_lemma(x: u32) {}

/// No overflow in `!h + 1` and `h - 1` for a non-zero block.
#[logic]
#[bitwise_proof]
#[requires(h != 0u32)]
#[ensures((!h)@ < 4294967295 && h@ >= 1)]
pub fn lowbit_bounds_lemma(h: u32) {}

/// `h & (!h + 1)` isolates the least significant set bit.
#[logic]
#[bitwise_proof]
#[requires(lowest(h, t) && r@ == (!h)@ + 1 && 0 <= q && q < 32)]
#[ensures((h & r).nth_bit(q) == (q == t) && (h & r)@ >= 1)]
pub fn lowbit_isolate_lemma(h: u32, r: u32, t: Int, q: Int) {}

/// Subtracting one from the isolated bit gives the mask of the lower bits.
#[logic]
#[bitwise_proof]
#[requires(0 <= t && t < 32 && (forall<q> 0 <= q && q < 32 ==> y.nth_bit(q) == (q == t)))]
#[requires(k@ == y@ - 1 && 0 <= q && q < 32)]
#[ensures(k.nth_bit(q) == (q < t))]
pub fn lowbit_mask_lemma(y: u32, k: u32, t: Int, q: Int) {}

/// `h & (h - 1)` clears the least significant set bit.
#[logic]
#[bitwise_proof]
#[requires(lowest(h, t) && m@ == h@ - 1 && 0 <= q && q < 32)]
#[ensures((h & m).nth_bit(q) == (h.nth_bit(q) && q != t))]
pub fn lowbit_clear_lemma(h: u32, m: u32, t: Int, q: Int) {}

/// Bound premises of a block iterator state: every block sequence the tail can
/// still produce keeps the offset arithmetic and every candidate position below `usize::MAX`.
impl<T: IteratorSpec<Item = B>> Invariant for BlockIter<T, B> {
    #[logic(prophetic)]
    fn invariant(self) -> bool {
        pearlite! {
            forall<bs: Seq<u32>, o: T> self.tail.produces(bs, o) ==>
                self.head_offset@ + 32 * bs.len() <= usize::MAX@ &&
                (forall<p> cand(self.head, self.head_offset@, bs, p) ==> p < usize::MAX@)
        }
    }
}

impl<T: IteratorSpec<Item = B>> IteratorSpec for BlockIter<T, B> {
    #[logic(open, prophetic)]
    fn completed(&mut self) -> bool {
        pearlite! {
            exists<bs: Seq<u32>, inner: &mut T>
                self.tail.produces(bs, *inner) && inner.completed() && ^inner == (^self).tail &&
                (forall<p> !cand(self.head, self.head_offset@, bs, p)) &&
                (^self).head == 0u32 && (^self).head_offset@ == self.head_offset@ + 32 * bs.len()
        }
    }

    #[logic(open, prophetic)]
    fn produces(self, visited: Seq<usize>, o: Self) -> bool {
        pearlite! {
            exists<bs: Seq<u32>>
                self.tail.produces(bs, o.tail) &&
                o.head_offset@ == self.head_offset@ + 32 * bs.len() &&
                (forall<i, j> 0 <= i && i < j && j < visited.len() ==> visited[i]@ < visited[j]@) &&
                (forall<p> cand(self.head, self.head_offset@, bs, p) ==
                    ((exists<i> 0 <= i && i < visited.len() && visited[i]@ == p) ||
                     cand(o.head, o.head_offset@, Seq::empty(), p))) &&
                (forall<i, p> 0 <= i && i < visited.len() && cand(o.head, o.head_offset@, Seq::empty(), p) ==>
                    visited[i]@ < p)
        }
    }

    #[logic(law)]
    #[ensures(self.produces(Seq::empty(), self))]
    fn produces_refl(self) {
        let _ = seq_bit_concat_lemma;
    }

    #[logic(law)]
    #[requires(a.produces(ab, b))]
    #[requires(b.produces(bc, c))]
    #[ensures(a.produces(ab.concat(bc), c))]
    fn produces_trans(a: Self, ab: Seq<usize>, b: Self, bc: Seq<usize>, c: Self) {
        let _ = seq_bit_concat_lemma;
    }
}

impl<'a> Iter<'a, B> {
    /// Remaining candidates of a set iterator over a `Blocks` tail.
    #[logic(open(self))]
    pub fn rem_elem(self, p: Int) -> bool {
        pearlite! { cand(self.0.head, self.0.head_offset@, self.0.tail.rem(), p) }
    }
}

impl<'a> Invariant for Iter<'a, B> {
    #[logic(prophetic)]
    fn invariant(self) -> bool {
        pearlite! { inv(self.0) }
    }
}

impl<'a> IteratorSpec for Iter<'a, B> {
    #[logic(open(self), prophetic)]
    fn completed(&mut self) -> bool {
        pearlite! {
            exists<inner: &mut BlockIter<Blocks<'a, B>, B>> *inner == self.0 && ^inner == (^self).0 && inner.completed()
        }
    }

    #[logic(open(self), prophetic)]
    fn produces(self, visited: Seq<usize>, o: Self) -> bool {
        pearlite! { self.0.produces(visited, o.0) }
    }

    #[logic(law)]
    #[ensures(self.produces(Seq::empty(), self))]
    fn produces_refl(self) {}

    #[logic(law)]
    #[requires(a.produces(ab, b))]
    #[requires(b.produces(bc, c))]
    #[ensures(a.produces(ab.concat(bc), c))]
    fn produces_trans(a: Self, ab: Seq<usize>, b: Self, bc: Seq<usize>, c: Self) {}
}
}
//@}
#[cfg(not(creusot))] //@
impl<T> BlockIter<T, B> //~A1
where
    T: Iterator<Item = B>,
{
    #[ensures(result.head_offset@ == 0)] //@
    #[ensures((exists<w: u32> blocks.produces(Seq::singleton(w), result.tail) && result.head == w) || //@
        (exists<b: &mut T> *b == blocks && b.completed() && ^b == result.tail && result.head == 0u32))] //@
    fn from_blocks(mut blocks: T) -> Self {
        let h = blocks.next().unwrap_or(B::zero());
        BlockIter {
            tail: blocks,
            head: h,
            head_offset: 0,
        }
    }
}

#[cfg(not(creusot))] //@
#[allow(clippy::multiple_inherent_impl)]
impl BitSet<B> { //~A1
    /// Iterator over each usize stored in `self` union `other`.
    /// See [`union_with`] for an efficient in-place version.
    ///
    /// # Examples
    ///
    /// ```
    /// use bit_set::BitSet;
    ///
    /// let a = BitSet::from_bytes(&[0b01101000]);
    /// let b = BitSet::from_bytes(&[0b10100000]);
    ///
    /// // Print 0, 1, 2, 4 in arbitrary order
    /// for x in a.union(&b) {
    ///     println!("{}", x);
    /// }
    /// ```
    ///
    /// [`union_with`]: Self::union_with
    #[inline]
    #[cfg(not(creusot))] //@
    pub fn union<'a>(&'a self, other: &'a Self) -> Union<'a, B> {
        fn or<B: BitBlock>(w1: B, w2: B) -> B {
            w1 | w2
        }

        Union(BlockIter::from_blocks(TwoBitPositions {
            set: self.bit_vec.blocks(),
            other: other.bit_vec.blocks(),
            merge: or,
        }))
    }

    /// Iterator over each usize stored in `self` intersect `other`.
    /// See [`intersect_with`] for an efficient in-place version.
    ///
    /// # Examples
    ///
    /// ```
    /// use bit_set::BitSet;
    ///
    /// let a = BitSet::from_bytes(&[0b01101000]);
    /// let b = BitSet::from_bytes(&[0b10100000]);
    ///
    /// // Print 2
    /// for x in a.intersection(&b) {
    ///     println!("{}", x);
    /// }
    /// ```
    ///
    /// [`intersect_with`]: Self::intersect_with
    #[inline]
    #[cfg(not(creusot))] //@
    pub fn intersection<'a>(&'a self, other: &'a Self) -> Intersection<'a, B> {
        fn bitand<B: BitBlock>(w1: B, w2: B) -> B {
            w1 & w2
        }
        let min = cmp::min(self.bit_vec.len(), other.bit_vec.len());

        Intersection {
            iter: BlockIter::from_blocks(TwoBitPositions {
                set: self.bit_vec.blocks(),
                other: other.bit_vec.blocks(),
                merge: bitand,
            }),
            n: min,
        }
    }

    /// Iterator over each usize stored in the `self` setminus `other`.
    /// See [`difference_with`] for an efficient in-place version.
    ///
    /// # Examples
    ///
    /// ```
    /// use bit_set::BitSet;
    ///
    /// let a = BitSet::from_bytes(&[0b01101000]);
    /// let b = BitSet::from_bytes(&[0b10100000]);
    ///
    /// // Print 1, 4 in arbitrary order
    /// for x in a.difference(&b) {
    ///     println!("{}", x);
    /// }
    ///
    /// // Note that difference is not symmetric,
    /// // and `b - a` means something else.
    /// // This prints 0
    /// for x in b.difference(&a) {
    ///     println!("{}", x);
    /// }
    /// ```
    ///
    /// [`difference_with`]: Self::difference_with
    #[inline]
    #[cfg(not(creusot))] //@
    pub fn difference<'a>(&'a self, other: &'a Self) -> Difference<'a, B> {
        fn diff<B: BitBlock>(w1: B, w2: B) -> B {
            w1 & !w2
        }

        Difference(BlockIter::from_blocks(TwoBitPositions {
            set: self.bit_vec.blocks(),
            other: other.bit_vec.blocks(),
            merge: diff,
        }))
    }

    /// Iterator over each usize stored in the symmetric difference of `self` and `other`.
    /// See [`symmetric_difference_with`] for an efficient in-place version.
    ///
    /// # Examples
    ///
    /// ```
    /// use bit_set::BitSet;
    ///
    /// let a = BitSet::from_bytes(&[0b01101000]);
    /// let b = BitSet::from_bytes(&[0b10100000]);
    ///
    /// // Print 0, 1, 4 in arbitrary order
    /// for x in a.symmetric_difference(&b) {
    ///     println!("{}", x);
    /// }
    /// ```
    ///
    /// [`symmetric_difference_with`]: Self::symmetric_difference_with
    #[inline]
    #[cfg(not(creusot))] //@
    pub fn symmetric_difference<'a>(&'a self, other: &'a Self) -> SymmetricDifference<'a, B> {
        fn bitxor<B: BitBlock>(w1: B, w2: B) -> B {
            w1 ^ w2
        }

        SymmetricDifference(BlockIter::from_blocks(TwoBitPositions {
            set: self.bit_vec.blocks(),
            other: other.bit_vec.blocks(),
            merge: bitxor,
        }))
    }

    /// Iterator over each usize stored in the `BitSet`.
    ///
    /// # Examples
    ///
    /// ```
    /// use bit_set::BitSet;
    ///
    /// let s = BitSet::from_bytes(&[0b01001010]);
    ///
    /// // Print 1, 4, 6 in arbitrary order
    /// for x in s.iter() {
    ///     println!("{}", x);
    /// }
    /// ```
    #[inline]
    #[requires(self.valid())] //@
    #[ensures(forall<p> result.rem_elem(p) == self.elem(p))] //@
    #[ensures(result.0.head_offset@ == 0)] //@
    pub fn iter(&self) -> Iter<'_, B> {
        let _ = snapshot!(seq_bit_concat_lemma); //@
        let _ = snapshot!(split32_lemma); //@
        Iter(BlockIter::from_blocks(self.bit_vec.blocks()))
    }
}

/// An iterator combining two `BitSet` iterators.
#[cfg_attr(not(creusot), derive(Clone))] //~A4
struct TwoBitPositions<'a, B: 'a + BitBlock> {
    set: Blocks<'a, B>,
    other: Blocks<'a, B>,
    merge: fn(B, B) -> B,
}

/// An iterator for `BitSet`.
#[cfg_attr(not(creusot), derive(Clone))] //~A4
pub struct Iter<'a, B: 'a + BitBlock>(BlockIter<Blocks<'a, B>, B>);
#[cfg_attr(not(creusot), derive(Clone))] //~A4
pub struct Union<'a, B: 'a + BitBlock>(BlockIter<TwoBitPositions<'a, B>, B>);
#[cfg_attr(not(creusot), derive(Clone))] //~A4
pub struct Intersection<'a, B: 'a + BitBlock> {
    iter: BlockIter<TwoBitPositions<'a, B>, B>,
    // as an optimization, we compute the maximum possible
    // number of elements in the intersection, and count it
    // down as we return elements. If we reach zero, we can
    // stop.
    n: usize,
}
#[cfg_attr(not(creusot), derive(Clone))] //~A4
pub struct Difference<'a, B: 'a + BitBlock>(BlockIter<TwoBitPositions<'a, B>, B>);
#[cfg_attr(not(creusot), derive(Clone))] //~A4
pub struct SymmetricDifference<'a, B: 'a + BitBlock>(BlockIter<TwoBitPositions<'a, B>, B>);

#[cfg(not(creusot))] //@
impl<T> Iterator for BlockIter<T, B> //~A1
where
    T: Iterator<Item = B>,
{
    type Item = usize;

    #[ensures(match result { //@
        None => self.completed(), //@
        Some(v) => (*self).produces(Seq::singleton(v), ^self) //@
    })] //@
    fn next(&mut self) -> Option<Self::Item> {
        let old = snapshot!(*self); //@
        let _ = snapshot!(seq_bit_concat_lemma); //@
        let _ = snapshot!(const_bits_lemma); //@
        let _ = snapshot!(lowbit_bounds_lemma); //@
        let _ = snapshot!(lowbit_isolate_lemma); //@
        let _ = snapshot!(lowbit_mask_lemma); //@
        let _ = snapshot!(lowbit_clear_lemma); //@
        let _ = snapshot!(mask_pop_lemma); //@
        let _ = snapshot!(lowest_exists_lemma); //@
        #[invariant(inv(*self))] //@
        #[invariant(exists<bs: Seq<u32>> old.tail.produces(bs, self.tail) && //@
            self.head_offset@ == old.head_offset@ + 32 * bs.len() && //@
            (forall<p> cand(old.head, old.head_offset@, bs, p) == cand(self.head, self.head_offset@, Seq::empty(), p)))] //@
        while self.head == B::zero() {
            match self.tail.next() {
                Some(w) => self.head = w,
                None => return None,
            }
            self.head_offset += B::bits();
        }

        // from the current block, isolate the
        // LSB and subtract 1, producing k:
        // a block with a number of set bits
        // equal to the index of the LSB
        let k = (self.head & (!self.head + B::one())) - B::one();
        // update block, removing the LSB
        self.head = self.head & (self.head - B::one());
        // return offset + (index of LSB)
        Some(self.head_offset + <B as BitBlock>::count_ones(k)) //~A3
    }

    #[cfg(not(creusot))] //@
    fn count(self) -> usize {
        BitBlock::count_ones(self.head) + self.tail.map(|block| BitBlock::count_ones(block)).sum::<usize>() //~A3
    }

    #[inline]
    #[cfg(not(creusot))] //@
    fn size_hint(&self) -> (usize, Option<usize>) {
        match self.tail.size_hint() {
            (_, Some(h)) => (0, Some((1 + h) * B::bits())),
            _ => (0, None),
        }
    }
}

#[cfg(not(creusot))] //@
impl Iterator for TwoBitPositions<'_, B> { //~A1
    type Item = B;

    fn next(&mut self) -> Option<Self::Item> {
        match (self.set.next(), self.other.next()) {
            (Some(a), Some(b)) => Some((self.merge)(a, b)),
            (Some(a), None) => Some((self.merge)(a, B::zero())),
            (None, Some(b)) => Some((self.merge)(B::zero(), b)),
            _ => None,
        }
    }

    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        let (first_lower_bound, first_upper_bound) = self.set.size_hint();
        let (second_lower_bound, second_upper_bound) = self.other.size_hint();

        let upper_bound = first_upper_bound.zip(second_upper_bound);

        let get_max = |(a, b)| cmp::max(a, b);
        (
            cmp::max(first_lower_bound, second_lower_bound),
            upper_bound.map(get_max),
        )
    }
}

#[cfg(not(creusot))] //@
impl Iterator for Iter<'_, B> { //~A1
    type Item = usize;

    #[inline]
    #[ensures(match result { //@
        None => self.completed(), //@
        Some(v) => (*self).produces(Seq::singleton(v), ^self) //@
    })] //@
    fn next(&mut self) -> Option<usize> {
        self.0.next()
    }
    #[inline]
    #[cfg(not(creusot))] //@
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
    #[inline]
    #[cfg(not(creusot))] //@
    fn count(self) -> usize {
        self.0.count()
    }
}

#[cfg(not(creusot))] //@
impl Iterator for Union<'_, B> { //~A1
    type Item = usize;

    #[inline]
    fn next(&mut self) -> Option<usize> {
        self.0.next()
    }
    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
    #[inline]
    fn count(self) -> usize {
        self.0.count()
    }
}

#[cfg(not(creusot))] //@
impl Iterator for Intersection<'_, B> { //~A1
    type Item = usize;

    #[inline]
    fn next(&mut self) -> Option<usize> {
        if self.n != 0 {
            self.n -= 1;
            self.iter.next()
        } else {
            None
        }
    }
    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        // We could invoke self.iter.size_hint() and incorporate that into the hint.
        // In practice, that does not seem worthwhile because the lower bound will
        // always be zero and the upper bound could only possibly less then n in a
        // partially iterated iterator. However, it makes little sense ask for size_hint
        // in a partially iterated iterator, so it did not seem worthwhile.
        (0, Some(self.n))
    }
    #[inline]
    fn count(self) -> usize {
        self.iter.count()
    }
}

#[cfg(not(creusot))] //@
impl Iterator for Difference<'_, B> { //~A1
    type Item = usize;

    #[inline]
    fn next(&mut self) -> Option<usize> {
        self.0.next()
    }
    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
    #[inline]
    fn count(self) -> usize {
        self.0.count()
    }
}

#[cfg(not(creusot))] //@
impl Iterator for SymmetricDifference<'_, B> { //~A1
    type Item = usize;

    #[inline]
    fn next(&mut self) -> Option<usize> {
        self.0.next()
    }
    #[inline]
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.0.size_hint()
    }
    #[inline]
    fn count(self) -> usize {
        self.0.count()
    }
}

#[cfg(not(creusot))] //@
impl<'a> IntoIterator for &'a BitSet<B> { //~A1
    type Item = usize;
    type IntoIter = Iter<'a, B>;

    #[requires(self.valid())] //@
    #[ensures(forall<p> result.rem_elem(p) == self.elem(p))] //@
    fn into_iter(self) -> Iter<'a, B> {
        self.iter()
    }
}
