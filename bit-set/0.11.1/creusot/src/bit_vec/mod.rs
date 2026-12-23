#![allow(clippy::all)] //~G
#[allow(unused_imports)] //~G
use creusot_std::prelude::{bitwise_proof, ensures, invariant, logic, pearlite, proof_assert, requires, snapshot, variant}; //~G
#[allow(unused_imports)] //~G
use creusot_std::prelude::{Int, IteratorSpec, Seq}; //~G
#[cfg(creusot)] //~G
use creusot_std::prelude::resolve; //~G
#[cfg(creusot)] //~G
use creusot_std::logic::ops::NthBitLogic; //~G
use alloc::vec::Vec; //~G
use core::ops::*; //~G
use core::{cmp, hash, iter, slice}; //~G
mod util; //~G
#[cfg(creusot)] //~G
mod std_models; //~G
/// Block type fixed by this verification profile (release: generic `B: BitBlock`). //~A1
type B = u32; //~A1
//@{
/// Number of set bits among the `n` least significant bits of `x`.
#[logic(open)]
#[variant(n)]
#[requires(0 <= n)]
#[ensures(0 <= result && result <= n)]
pub fn pop_prefix<T: NthBitLogic>(x: T, n: Int) -> Int {
    pearlite! { if n == 0 { 0 } else { pop_prefix(x, n - 1) + if x.nth_bit(n - 1) { 1 } else { 0 } } }
}

/// `ceil(a / w)` as computed by `blocks_for_bits`.
#[logic(open)]
pub fn ceil_div(a: Int, w: Int) -> Int {
    pearlite! { if a % w == 0 { a / w } else { a / w + 1 } }
}

/// Bit `p` of a byte string in `from_bytes` order: byte `p / 8`, most significant bit first.
#[logic(open)]
pub fn byte_bit(bytes: Seq<u8>, p: Int) -> bool {
    pearlite! { 0 <= p && p < 8 * bytes.len() && bytes[p / 8].nth_bit(7 - p % 8) }
}

/// Bit `i` of a block sequence: bit `i % 32` (from the least significant bit) of block `i / 32`.
#[logic(open)]
pub fn seq_bit(s: Seq<u32>, i: Int) -> bool {
    pearlite! { 0 <= i && i < 32 * s.len() && s[i / 32].nth_bit(i % 32) }
}

/// Translate a particular padding position to the last block's local index.
#[logic]
#[requires(0 <= n && s.len() == ceil_div(n, 32) && n <= i && i < 32 * s.len())]
#[ensures(0 < n % 32 && n % 32 <= i % 32 && i % 32 < 32)]
#[ensures(seq_bit(s, i) == s[s.len()-1].nth_bit(i % 32))]
fn padding_position(s: Seq<u32>, n: Int, i: Int) {
    split32_lemma(n);
    div32_lemma(i, s.len() - 1)
}

/// Instantiate the global padding invariant at a specific unused bit.
#[logic]
#[requires(0 <= n && s.len() == ceil_div(n, 32) && 0 < n % 32 && n % 32 <= k && k < 32)]
#[requires(forall<i> n <= i && i < 32 * s.len() ==> !seq_bit(s, i))]
#[ensures(!s[s.len() - 1].nth_bit(k))]
fn unused_last_bit(s: Seq<u32>, n: Int, k: Int) {
    split32_lemma(n);
    let i = 32 * (s.len() - 1) + k;
    div32_lemma(i, s.len() - 1);
    padding_position(s, n, i)
}

/// I2 through the last block: the padding bits of a block sequence with
/// `ceil(n / 32)` blocks are exactly the bits `n % 32 ..` of its last block.
#[logic]
#[requires(0 <= n && s.len() == ceil_div(n, 32))]
#[ensures((forall<i> n <= i && i < 32 * s.len() ==> !seq_bit(s, i)) ==
    (n % 32 == 0 || forall<k> n % 32 <= k && k < 32 ==> !s[s.len() - 1].nth_bit(k)))]
pub fn padding_lemma(s: Seq<u32>, n: Int) {
    let _ = padding_position;
    let _ = unused_last_bit;
    split32_lemma(n)
}

/// Quotient and remainder of `i` by 32 inside block `q`.
#[logic]
#[requires(0 <= q && 32 * q <= i && i < 32 * q + 32)]
#[ensures(i / 32 == q && i % 32 == i - 32 * q)]
pub fn div32_lemma(i: Int, q: Int) {}

/// Euclidean decomposition by 4.
#[logic]
#[requires(0 <= k)]
#[ensures(k == 4 * (k / 4) + k % 4 && 0 <= k % 4 && k % 4 < 4 && 0 <= k / 4)]
pub fn split4_lemma(k: Int) {}

/// Euclidean decomposition by 8.
#[logic]
#[requires(0 <= p)]
#[ensures(p == 8 * (p / 8) + p % 8 && 0 <= p % 8 && p % 8 < 8 && 0 <= p / 8)]
pub fn split8_lemma(p: Int) {}

/// Block count of `from_bytes` for `m` bytes.
#[logic]
#[requires(0 <= m)]
#[ensures(ceil_div(8 * m, 32) == if m % 4 == 0 { m / 4 } else { m / 4 + 1 })]
pub fn bytes_blocks_lemma(m: Int) {
    let _ = split4_lemma;
    let _ = div32_lemma;
}

/// `seq_bit` at a position given as block `w`, byte `b`, bit `t`.
#[logic]
#[requires(0 <= w && w < s.len() && 0 <= b && b < 4 && 0 <= t && t < 8)]
#[ensures(seq_bit(s, 32 * w + 8 * b + t) == s[w].nth_bit(8 * b + t))]
pub fn seq_bit_lemma(s: Seq<u32>, w: Int, b: Int, t: Int) {
    let _ = div32_lemma;
}

/// Zero extension of a byte into a block keeps its bits.
#[logic]
#[bitwise_proof]
#[requires(y@ == r@ && 0 <= t && t < 32)]
#[ensures(y.nth_bit(t) == (t < 8 && r.nth_bit(t)))]
pub fn zext_lemma(y: u32, r: u8, t: Int) {}

/// Or-ing a byte-sized value shifted by `8·b0`.
#[logic]
#[bitwise_proof]
#[requires(y@ < 256 && s@ == 8 * b0 && 0 <= b0 && b0 < 4 && 0 <= q && q < 32)]
#[ensures((acc | (y << s)).nth_bit(q) ==
    (acc.nth_bit(q) || (8 * b0 <= q && q < 8 * b0 + 8 && y.nth_bit(q - 8 * b0))))]
pub fn shl_or_lemma(acc: u32, y: u32, s: usize, b0: Int, q: Int) {}

/// Keep the bit-level definition private so the iterator proof works with
/// whole words. The three operations expose initialization, one byte of
/// progress, and the conversion to the public bit-index contract.
mod byte_packing {
    use super::*;

    #[logic]
    #[ensures(packed(0u32, bytes, off, 0))]
    pub(super) fn packed_empty(bytes: Seq<u8>, off: Int) {
        let _ = const_bits_lemma;
    }

    #[logic]
    #[requires(v.nbits_l() == 8 * bytes.len())]
    #[requires(v.storage@.len() == ceil_div(8 * bytes.len(), 32))]
    #[requires(forall<w> 0 <= w && w < bytes.len() / 4 ==> packed(v.storage@[w], bytes, 4 * w, 4))]
    #[requires(bytes.len() % 4 != 0 ==> packed(v.storage@[bytes.len() / 4], bytes, 4 * (bytes.len() / 4), bytes.len() % 4))]
    #[ensures(v.valid())]
    #[ensures(forall<k, j> 0 <= k && k < bytes.len() && 0 <= j && j < 8 ==>
        v.elem(8 * k + j) == bytes[k].nth_bit(7 - j))]
    pub(super) fn finish_packed(v: BitVec<B>, bytes: Seq<u8>) {
        split4_lemma(bytes.len());
        bytes_blocks_lemma(bytes.len());
        finish_bytes(v, bytes)
    }

    /// The first count bytes are reversed into the word, with all higher bits zero.
    #[logic]
    pub(super) fn packed(x: u32, bytes: Seq<u8>, off: Int, count: Int) -> bool {
        pearlite! { forall<b, t> 0 <= b && b < 4 && 0 <= t && t < 8 ==>
            x.nth_bit(8 * b + t) == (b < count && bytes[off + b].nth_bit(7 - t)) }
    }

    #[logic]
    #[requires(packed(acc, bytes, off, idx))]
    #[requires(0 <= idx && idx < 4)]
    #[requires(0 <= off && off + idx < bytes.len())]
    #[requires(y@ == r@ && s@ == 8 * idx)]
    #[requires(forall<t> 0 <= t && t < 8 ==> r.nth_bit(t) == bytes[off + idx].nth_bit(7 - t))]
    #[ensures(packed(acc | (y << s), bytes, off, idx + 1))]
    fn add_byte(acc: u32, bytes: Seq<u8>, off: Int, idx: Int, y: u32, r: u8, s: usize) {
        let _ = zext_lemma;
        let _ = place_bit;
    }

    #[logic]
    #[requires(packed(acc, bytes, off, idx))]
    #[requires(0 <= idx && idx < 4)]
    #[requires(0 <= off && off + idx < bytes.len())]
    #[ensures(forall<y: u32, r: u8, s: usize> y@ == r@ && s@ == 8 * idx &&
        (forall<t> 0 <= t && t < 8 ==> r.nth_bit(t) == bytes[off + idx].nth_bit(7 - t)) ==>
        packed(acc | (y << s), bytes, off, idx + 1))]
    pub(super) fn byte_step(acc: u32, bytes: Seq<u8>, off: Int, idx: Int) {
        let _ = add_byte;
    }
}
use byte_packing::*;

/// For each queried byte, a shift can affect only the destination byte.
#[logic]
#[requires(y@ < 256 && s@ < 32 && s@ % 8 == 0)]
#[requires(0 <= b && b < 4 && 0 <= t && t < 8)]
#[ensures((acc | (y << s)).nth_bit(8 * b + t) ==
    (acc.nth_bit(8 * b + t) || (s@ == 8 * b && y.nth_bit(t))))]
fn place_bit(acc: u32, y: u32, s: usize, b: Int, t: Int) {
    split8_lemma(pearlite! { s@ });
    shl_or_lemma(acc, y, s, pearlite! { s@ } / 8, 8 * b + t)
}

#[logic]
#[requires(0 <= k && k < bytes.len() && 0 <= j && j < 8)]
#[requires(s.len() == ceil_div(8 * bytes.len(), 32))]
#[requires(forall<w, b, t> 0 <= w && w < s.len() && 0 <= b && b < 4 && 0 <= t && t < 8 ==>
    s[w].nth_bit(8 * b + t) == (4 * w + b < bytes.len() && bytes[4 * w + b].nth_bit(7 - t)))]
#[ensures(seq_bit(s, 8 * k + j) == bytes[k].nth_bit(7 - j))]
fn read_packed(s: Seq<u32>, bytes: Seq<u8>, k: Int, j: Int) {
    split4_lemma(k);
    split4_lemma(bytes.len());
    bytes_blocks_lemma(bytes.len());
    seq_bit_lemma(s, k / 4, k % 4, j)
}

#[logic]
#[requires(8 * bytes.len() <= i && i < 32 * s.len())]
#[requires(forall<w, b, t> 0 <= w && w < s.len() && 0 <= b && b < 4 && 0 <= t && t < 8 ==>
    s[w].nth_bit(8 * b + t) == (4 * w + b < bytes.len() && bytes[4 * w + b].nth_bit(7 - t)))]
#[ensures(!seq_bit(s, i))]
fn packed_zero(s: Seq<u32>, bytes: Seq<u8>, i: Int) {
    split8_lemma(i);
    split4_lemma(i / 8);
    seq_bit_lemma(s, (i / 8) / 4, (i / 8) % 4, i % 8)
}

#[logic]
#[requires(v.nbits_l() == 8 * bytes.len())]
#[requires(v.storage@.len() == ceil_div(8 * bytes.len(), 32))]
#[requires(forall<w, b, t> 0 <= w && w < v.storage@.len() && 0 <= b && b < 4 && 0 <= t && t < 8 ==>
    v.storage@[w].nth_bit(8 * b + t) == (4 * w + b < bytes.len() && bytes[4 * w + b].nth_bit(7 - t)))]
#[ensures(v.valid())]
#[ensures(forall<k, j> 0 <= k && k < bytes.len() && 0 <= j && j < 8 ==>
    v.elem(8 * k + j) == bytes[k].nth_bit(7 - j))]
fn finish_bytes(v: BitVec<B>, bytes: Seq<u8>) {
    let _ = read_packed;
    let _ = packed_zero;
}

/// Euclidean decomposition by 32.
#[logic]
#[requires(0 <= n)]
#[ensures(n == 32 * (n / 32) + n % 32 && 0 <= n % 32 && n % 32 < 32 && 0 <= n / 32)]
pub fn split32_lemma(n: Int) {}

/// A block is zero iff none of its 32 bits is set.
#[logic]
#[bitwise_proof]
#[ensures((x == 0u32) == (!x.nth_bit(0) && !x.nth_bit(1) && !x.nth_bit(2) && !x.nth_bit(3) && !x.nth_bit(4) && !x.nth_bit(5) && !x.nth_bit(6) && !x.nth_bit(7) && !x.nth_bit(8) && !x.nth_bit(9) && !x.nth_bit(10) && !x.nth_bit(11) && !x.nth_bit(12) && !x.nth_bit(13) && !x.nth_bit(14) && !x.nth_bit(15) && !x.nth_bit(16) && !x.nth_bit(17) && !x.nth_bit(18) && !x.nth_bit(19) && !x.nth_bit(20) && !x.nth_bit(21) && !x.nth_bit(22) && !x.nth_bit(23) && !x.nth_bit(24) && !x.nth_bit(25) && !x.nth_bit(26) && !x.nth_bit(27) && !x.nth_bit(28) && !x.nth_bit(29) && !x.nth_bit(30) && !x.nth_bit(31)))]
pub fn zero_bits_lemma(x: u32) {}

/// Combine the finite expansion with the bit behavior of the all-zero block.
#[logic]
#[ensures((x == 0u32) == (forall<k> 0 <= k && k < 32 ==> !x.nth_bit(k)))]
fn zero_iff_no_bits(x: u32) {
    zero_bits_lemma(x);
    let _ = const_bits_lemma;
}

/// Test whether any masked-off bit is set.
#[logic]
#[bitwise_proof]
#[requires(0 <= k && k < 32)]
#[ensures((x & !mask).nth_bit(k) == (x.nth_bit(k) && !mask.nth_bit(k)))]
fn masked_bit(x: u32, mask: u32, k: Int) {}

/// A low-bit mask leaves exactly the padding when complemented.
#[logic]
#[requires(0 < r && r < 32)]
#[requires(forall<k> 0 <= k && k < 32 ==> mask.nth_bit(k) == (k < r))]
#[ensures(((x & !mask) == 0u32) == (forall<k> r <= k && k < 32 ==> !x.nth_bit(k)))]
fn masked_padding(x: u32, mask: u32, r: Int) {
    zero_iff_no_bits(x & !mask);
    let _ = masked_bit;
}

/// Bits of the constant blocks `0` and `!0`.
#[logic]
#[bitwise_proof]
#[requires(0 <= k && k < 32)]
#[ensures(!0u32.nth_bit(k))]
#[ensures((!0u32).nth_bit(k))]
pub fn const_bits_lemma(k: Int) {}

impl BitVec<B> {
    /// `nbits`
    #[logic(open(self))]
    pub fn nbits_l(self) -> Int {
        pearlite! { self.nbits@ }
    }

    /// `storage` as a sequence of blocks.
    #[logic(open(self))]
    pub fn blocks_l(self) -> Seq<u32> {
        pearlite! { self.storage@ }
    }

    /// Raw bit `i` of the storage (including padding bits).
    #[logic(open)]
    pub fn bit_l(self, i: Int) -> bool {
        pearlite! { seq_bit(self.blocks_l(), i) }
    }

    /// `i` is a member: `i < nbits` and its bit is set.
    #[logic(open)]
    pub fn elem(self, i: Int) -> bool {
        pearlite! { 0 <= i && i < self.nbits_l() && self.bit_l(i) }
    }

    /// Invariant I (I1: block count, I2: zero padding).
    #[logic(open)]
    pub fn valid(self) -> bool {
        pearlite! {
            self.blocks_l().len() == ceil_div(self.nbits_l(), 32) &&
            forall<i> self.nbits_l() <= i && i < 32 * self.blocks_l().len() ==> !self.bit_l(i)
        }
    }
}
//@}
/// Abstracts over a pile of bits (basically unsigned primitives)
pub trait BitBlock:
    Copy
    + Add<Self, Output = Self>
    + Sub<Self, Output = Self>
    + Shl<usize, Output = Self>
    + Shr<usize, Output = Self>
    + Not<Output = Self>
    + BitAnd<Self, Output = Self>
    + BitOr<Self, Output = Self>
    + BitXor<Self, Output = Self>
    + Rem<Self, Output = Self>
    + BitOrAssign<Self>
    + Eq
    + Ord
    + hash::Hash
{
//@{
    /// Logical block width.
    #[logic]
    fn bits_l() -> Int;

    /// Block widths of the supported block types.
    #[logic(law)]
    #[ensures(8 <= Self::bits_l() && Self::bits_l() <= 64)]
    fn bits_l_range();
//@}
    /// How many bits it has
    #[ensures(result@ == Self::bits_l())] //@
    fn bits() -> usize;
    /// How many bytes it has
    #[inline]
    #[ensures(result@ == Self::bits_l() / 8)] //@
    fn bytes() -> usize {
        Self::bits() / 8
    }
    /// Convert a byte into this type (lowest-order bits set)
    fn from_byte(byte: u8) -> Self;
    /// Count the number of 1's in the bitwise repr
    #[ensures(result@ <= Self::bits_l())] //@
    fn count_ones(self) -> usize;
    /// Count the number of 0's in the bitwise repr
    fn count_zeros(self) -> usize {
        Self::bits() - self.count_ones()
    }
    /// Get `0`
    fn zero() -> Self;
    /// Get `1`
    fn one() -> Self;
}

macro_rules! bit_block_impl {
    ($(($t: ident, $size: expr)),*) => ($(
        impl BitBlock for $t {
//@{
            #[logic(open)]
            fn bits_l() -> Int {
                pearlite! { $size }
            }

            #[logic(law)]
            #[ensures(8 <= Self::bits_l() && Self::bits_l() <= 64)]
            fn bits_l_range() {}
//@}
            #[inline]
            #[ensures(result@ == $size)] //@
            fn bits() -> usize { $size }
            #[inline]
            #[ensures(result@ == byte@)] //@
            fn from_byte(byte: u8) -> Self { $t::from(byte) }
            #[inline]
            #[ensures(result@ == pop_prefix(self, $size))] //@
            fn count_ones(self) -> usize { self.count_ones() as usize }
            #[inline]
            #[ensures(result@ == $size - pop_prefix(self, $size))] //@
            fn count_zeros(self) -> usize { self.count_zeros() as usize }
            #[inline]
            #[ensures(result@ == 1)] //@
            fn one() -> Self { 1 }
            #[inline]
            #[ensures(result@ == 0)] //@
            fn zero() -> Self { 0 }
        }
    )*)
}

bit_block_impl! {
    (u8, 8),
    (u32, 32) //~A0
}

/// The bitvector type.
///
/// # Examples
///
/// ```
/// use bit_vec::BitVec;
///
/// let mut bv = BitVec::from_elem(10, false);
///
/// // insert all primes less than 10
/// bv.set(2, true);
/// bv.set(3, true);
/// bv.set(5, true);
/// bv.set(7, true);
/// println!("{:?}", bv);
/// println!("total bits set to true: {}", bv.iter().filter(|x| *x).count());
///
/// // flip all values in bitvector, producing non-primes less than 10
/// bv.negate();
/// println!("{:?}", bv);
/// println!("total bits set to true: {}", bv.iter().filter(|x| *x).count());
///
/// // reset bitvector to empty
/// bv.fill(false);
/// println!("{:?}", bv);
/// println!("total bits set to true: {}", bv.iter().filter(|x| *x).count());
/// ```
#[cfg_attr(feature = "serde", derive(serde::Serialize))]
#[cfg_attr(feature = "borsh", derive(borsh::BorshSerialize))]
#[cfg_attr(feature = "miniserde", derive(miniserde::Serialize))]
pub struct BitVec<B = u32> {
    /// Internal representation of the bit vector
    storage: Vec<B>,
    /// The number of valid bits in the internal representation
    nbits: usize,
}

// FIXME(Gankro): NopeNopeNopeNopeNope (wait for IndexGet to be a thing)
impl Index<usize> for BitVec<B> { //~A1
    type Output = bool;

    #[inline]
    #[requires(self.valid() && i@ < self.nbits_l())] //@
    #[ensures(*result == self.bit_l(i@))] //@
    fn index(&self, i: usize) -> &bool {
        if self.get(i).expect("index out of bounds") {
            &true
        } else {
            &false
        }
    }
}

/// Computes how many blocks are needed to store that many bits
#[ensures(result@ == ceil_div(bits@, B::bits_l()))] //@
fn blocks_for_bits<B: BitBlock>(bits: usize) -> usize {
    // If we want 17 bits, dividing by 32 will produce 0. So we add 1 to make sure we
    // reserve enough. But if we want exactly a multiple of 32, this will actually allocate
    // one too many. So we need to check if that's the case. We can do that by computing if
    // bitwise AND by `32 - 1` is 0. But LLVM should be able to optimize the semantically
    // superior modulo operator on a power of two to this.
    //
    // Note that we can technically avoid this branch with the expression
    // `(nbits + U32_BITS - 1) / 32::BITS`, but if nbits is almost usize::MAX this will overflow.
    if bits % B::bits() == 0 {
        bits / B::bits()
    } else {
        bits / B::bits() + 1
    }
}

/// Computes the bitmask for the final word of the vector
#[bitwise_proof] //@
#[ensures(forall<k> 0 <= k && k < 32 ==> result.nth_bit(k) == (bits@ % 32 == 0 || k < bits@ % 32))] //@
fn mask_for_bits(bits: usize) -> B { //~A1
    // Note especially that a perfect multiple of U32_BITS should mask all 1s.
    (!B::zero()) >> ((B::bits() - bits % B::bits()) % B::bits())
}

impl BitVec<u32> {
    /// Creates a `BitVec` that holds `nbits` elements, setting each element
    /// to `bit`.
    ///
    /// # Examples
    ///
    /// ```
    /// use bit_vec::BitVec;
    ///
    /// let mut bv = BitVec::from_elem(10, false);
    /// assert_eq!(bv.len(), 10);
    /// for x in bv.iter() {
    ///     assert_eq!(x, false);
    /// }
    /// ```
    #[inline]
    #[ensures(result.valid() && result.nbits_l() == len@)] //@
    #[ensures(forall<i> result.elem(i) == (bit && 0 <= i && i < len@))] //@
    pub fn from_elem(len: usize, bit: bool) -> Self {
        BitVec::<u32>::from_elem_general(len, bit)
    }

    /// Transforms a byte-vector into a `BitVec`. Each byte becomes eight bits,
    /// with the most significant bits of each byte coming first. Each
    /// bit becomes `true` if equal to 1 or `false` if equal to 0.
    ///
    /// # Examples
    ///
    /// ```
    /// use bit_vec::BitVec;
    ///
    /// let bv = BitVec::from_bytes(&[0b10100000, 0b00010010]);
    /// assert!(bv.eq_vec(&[true, false, true, false,
    ///                     false, false, false, false,
    ///                     false, false, false, true,
    ///                     false, false, true, false]));
    /// ```
    #[requires(8 * bytes@.len() <= usize::MAX@)] //@
    #[ensures(result.valid() && result.nbits_l() == 8 * bytes@.len())] //@
    #[ensures(forall<k, j> 0 <= k && k < bytes@.len() && 0 <= j && j < 8 ==> //@
        result.elem(8 * k + j) == bytes@[k].nth_bit(7 - j))] //@
    pub fn from_bytes(bytes: &[u8]) -> Self {
        BitVec::<u32>::from_bytes_general(bytes)
    }
}

impl BitVec<B> { //~A1
    /// Creates an empty `BitVec`.
    ///
    /// # Examples
    ///
    /// ```
    /// use bit_vec::BitVec;
    /// let mut bv = BitVec::<usize>::new_general();
    /// ```
    #[inline]
    #[ensures(result.valid() && result.nbits_l() == 0 && result.blocks_l().len() == 0)] //@
    pub fn new_general() -> Self {
        Default::default()
    }

    /// Creates a `BitVec` that holds `nbits` elements, setting each element
    /// to `bit`.
    ///
    /// # Examples
    ///
    /// ```
    /// use bit_vec::BitVec;
    ///
    /// let mut bv = BitVec::<usize>::from_elem_general(10, false);
    /// assert_eq!(bv.len(), 10);
    /// for x in bv.iter() {
    ///     assert_eq!(x, false);
    /// }
    /// ```
    #[inline]
    #[ensures(result.valid() && result.nbits_l() == len@)] //@
    #[ensures(forall<i> result.elem(i) == (bit && 0 <= i && i < len@))] //@
    pub fn from_elem_general(len: usize, bit: bool) -> Self {
        let _ = snapshot!(const_bits_lemma); //@
        let nblocks = blocks_for_bits::<B>(len);
        let mut bit_vec = BitVec {
            storage: vec![if bit { !B::zero() } else { B::zero() }; nblocks],
            nbits: len,
        };
        bit_vec.fix_last_block();
        bit_vec
    }

    /// Constructs a new, empty `BitVec` with the specified capacity.
    ///
    /// The bitvector will be able to hold at least `capacity` bits without
    /// reallocating. If `capacity` is 0, it will not allocate.
    ///
    /// It is important to note that this function does not specify the
    /// *length* of the returned bitvector, but only the *capacity*.
    #[inline]
    #[ensures(result.valid() && result.nbits_l() == 0 && result.blocks_l().len() == 0)] //@
    pub fn with_capacity_general(capacity: usize) -> Self {
        BitVec {
            storage: Vec::with_capacity(blocks_for_bits::<B>(capacity)),
            nbits: 0,
        }
    }

    /// Transforms a byte-vector into a `BitVec`. Each byte becomes eight bits,
    /// with the most significant bits of each byte coming first. Each
    /// bit becomes `true` if equal to 1 or `false` if equal to 0.
    ///
    /// # Examples
    ///
    /// ```
    /// use bit_vec::BitVec;
    ///
    /// let bv = BitVec::<usize>::from_bytes_general(&[0b10100000, 0b00010010]);
    /// assert!(bv.eq_vec(&[true, false, true, false,
    ///                     false, false, false, false,
    ///                     false, false, false, true,
    ///                     false, false, true, false]));
    /// ```
    #[requires(8 * bytes@.len() <= usize::MAX@)] //@
    #[ensures(result.valid() && result.nbits_l() == 8 * bytes@.len())] //@
    #[ensures(forall<k, j> 0 <= k && k < bytes@.len() && 0 <= j && j < 8 ==> //@
        result.elem(8 * k + j) == bytes@[k].nth_bit(7 - j))] //@
    pub fn from_bytes_general(bytes: &[u8]) -> Self {
        let _ = snapshot!(const_bits_lemma); //@
        let _ = snapshot!(split4_lemma); //@
        let _ = snapshot!(bytes_blocks_lemma); //@
        let len = bytes
            .len()
            .checked_mul(u8::bits())
            .expect("capacity overflow");
        let mut bit_vec = BitVec::with_capacity_general(len);
        let complete_words = bytes.len() / B::bytes();
        let extra_bytes = bytes.len() % B::bytes();

        bit_vec.nbits = len;

        #[invariant(bit_vec.nbits@ == len@ && bit_vec.storage@.len() == produced.len())] //@
        #[invariant(forall<w> 0 <= w && w < produced.len() ==> packed(bit_vec.storage@[w], bytes@, 4 * w, 4))] //@
        for i in 0..complete_words {
            let mut accumulator = B::zero();
            let _ = snapshot!(packed_empty(bytes@, 4 * i@)); //@
            #[invariant(packed(accumulator, bytes@, 4 * i@, produced.len()))] //@
            for idx in 0..B::bytes() {
                let _ = snapshot!(byte_step(accumulator, bytes@, 4 * i@, idx@)); //@
                accumulator |=
                    B::from_byte(util::reverse_bits(bytes[i * B::bytes() + idx])) << (idx * 8)
            }
            bit_vec.storage.push(accumulator);
        }

        if extra_bytes > 0 {
            let mut last_word = B::zero();
            let _ = snapshot!(packed_empty(bytes@, 4 * complete_words@)); //@
            #[invariant(packed(last_word, bytes@, 4 * complete_words@, produced.len()))] //@
            for (i, &byte) in bytes[complete_words * B::bytes()..].iter().enumerate() {
//@{
                proof_assert!(i@ < extra_bytes@);
                proof_assert!(byte == bytes@[4 * complete_words@ + i@]);
//@}
                let _ = snapshot!(byte_step(last_word, bytes@, 4 * complete_words@, i@)); //@
                last_word |= B::from_byte(util::reverse_bits(byte)) << (i * 8);
            }
//@{
            proof_assert!(packed(last_word, bytes@, 4 * complete_words@, extra_bytes@));
//@}
            bit_vec.storage.push(last_word);
        }

        let _ = snapshot!(finish_packed(bit_vec, bytes@)); //@
        bit_vec
    }

    /// Iterator over the underlying blocks of data
    #[inline]
    #[ensures(result.rem() == self.blocks_l())] //@
    pub fn blocks(&self) -> Blocks<'_, B> {
        // (2)
        Blocks {
            iter: self.storage.iter(),
        }
    }

    /// Exposes the raw block storage of this `BitVec`.
    ///
    /// Only really intended for `BitSet`.
    #[inline]
    #[ensures(result@ == self.blocks_l())] //@
    pub fn storage(&self) -> &[B] {
        &self.storage
    }

    /// Exposes the raw block storage of this `BitVec`.
    ///
    /// # Safety
    ///
    /// Can break the structure's invariants despite not
    /// giving real memory unsafety. Only really intended for `BitSet`.
    #[inline]
    #[ensures((*result)@ == self.blocks_l() && (^result)@ == (^self).blocks_l())] //@
    #[ensures((^self).nbits_l() == self.nbits_l())] //@
    pub unsafe fn storage_mut(&mut self) -> &mut Vec<B> {
        &mut self.storage
    }

    /// Helper for procedures involving spare space in the last block.
    #[inline]
    #[requires(self.blocks_l().len() == ceil_div(self.nbits_l(), 32))] //@
    #[ensures(match result { //@
        None => self.nbits_l() % 32 == 0, //@
        Some((last, mask)) => self.nbits_l() % 32 > 0 && last == self.blocks_l()[self.blocks_l().len() - 1] && //@
            forall<k> 0 <= k && k < 32 ==> mask.nth_bit(k) == (k < self.nbits_l() % 32) //@
    })] //@
    #[bitwise_proof] //@
    fn last_block_with_mask(&self) -> Option<(B, B)> {
        let extra_bits = self.len() % B::bits();
        if extra_bits > 0 {
            let mask = (B::one() << extra_bits) - B::one();
            let storage_len = self.storage.len();
            Some((self.storage[storage_len - 1], mask))
        } else {
            None
        }
    }

    /// Helper for procedures involving spare space in the last block.
    #[inline]
    #[requires(self.blocks_l().len() == ceil_div(self.nbits_l(), 32))] //@
    #[ensures(match result { //@
        None => self.nbits_l() % 32 == 0 && ^self == *self, //@
        Some(_) => self.nbits_l() % 32 > 0, //@
    })] //@
    #[ensures(match result { //@
        None => true, //@
        Some((_, mask)) => forall<k> 0 <= k && k < 32 ==> mask.nth_bit(k) == (k < self.nbits_l() % 32), //@
    })] //@
    #[ensures(match result { //@
        None => true, //@
        Some((last, _)) => *last == self.blocks_l()[self.blocks_l().len() - 1] && //@
            (^self).nbits_l() == self.nbits_l() && //@
            (^self).blocks_l().len() == self.blocks_l().len() && //@
            (^self).blocks_l()[self.blocks_l().len() - 1] == ^last, //@
    })] //@
    #[ensures(match result { //@
        None => true, //@
        Some(_) => forall<j> 0 <= j && j < self.blocks_l().len() - 1 ==> (^self).blocks_l()[j] == self.blocks_l()[j], //@
    })] //@
    #[bitwise_proof] //@
    fn last_block_mut_with_mask(&mut self) -> Option<(&mut B, B)> {
        let extra_bits = self.len() % B::bits();
        if extra_bits > 0 {
            let mask = (B::one() << extra_bits) - B::one();
            let storage_len = self.storage.len();
            Some((&mut self.storage[storage_len - 1], mask))
        } else {
            None
        }
    }

    /// An operation might screw up the unused bits in the last block of the
    /// `BitVec`. As per (3), it's assumed to be all 0s. This method fixes it up.
    #[requires(self.blocks_l().len() == ceil_div(self.nbits_l(), 32))] //@
    #[ensures((^self).nbits_l() == self.nbits_l() && (^self).blocks_l().len() == self.blocks_l().len())] //@
    #[ensures((^self).valid())] //@
    #[ensures(forall<i> 0 <= i && i < self.nbits_l() ==> (^self).bit_l(i) == self.bit_l(i))] //@
    #[bitwise_proof] //@
    fn fix_last_block(&mut self) {
        if let Some((last_block, used_bits)) = self.last_block_mut_with_mask() {
            *last_block = *last_block & used_bits;
        }
    }

    /// Check whether last block's invariant is fine.
    #[requires(self.blocks_l().len() == ceil_div(self.nbits_l(), 32))] //@
    #[ensures(result == self.valid())] //@
    fn is_last_block_fixed(&self) -> bool {
        let _ = snapshot!(padding_lemma); //@
        let _ = snapshot!(masked_padding); //@
        if let Some((last_block, used_bits)) = self.last_block_with_mask() {
            last_block & !used_bits == B::zero()
        } else {
            true
        }
    }

    /// Checks whether our `nbits` fits within our storage.
    #[ensures(result == (self.blocks_l().len() == ceil_div(self.nbits_l(), 32)))] //@
    fn storage_len_matches_nbits(&self) -> bool {
        self.storage.len() == blocks_for_bits::<B>(self.nbits)
    }

    /// Ensure the invariant for the last block.
    ///
    /// An operation might screw up the unused bits in the last block of the
    /// `BitVec`.
    ///
    /// This method fails in case the last block is not fixed. The check
    /// is skipped outside testing.
    #[inline]
    fn ensure_invariant(&self) {
        if cfg!(test) {
            debug_assert!(self.storage_len_matches_nbits());
            debug_assert!(self.is_last_block_fixed());
        }
    }

    /// Retrieves the value at index `i`, or `None` if the index is out of bounds.
    ///
    /// # Examples
    ///
    /// ```
    /// use bit_vec::BitVec;
    ///
    /// let bv = BitVec::from_bytes(&[0b01100000]);
    /// assert_eq!(bv.get(0), Some(false));
    /// assert_eq!(bv.get(1), Some(true));
    /// assert_eq!(bv.get(100), None);
    ///
    /// // Can also use array indexing
    /// assert_eq!(bv[1], true);
    /// ```
    #[inline]
    #[requires(self.valid())] //@
    #[ensures(result == if i@ < self.nbits_l() { Some(self.bit_l(i@)) } else { None })] //@
    #[bitwise_proof] //@
    pub fn get(&self, i: usize) -> Option<bool> {
        self.ensure_invariant();
        if i >= self.nbits {
            return None;
        }
        let w = i / B::bits();
        let b = i % B::bits();
        self.storage
            .get(w)
            .map(|&block| (block & (B::one() << b)) != B::zero())
    }

    /// Sets the value of a bit at an index `i`.
    ///
    /// # Panics
    ///
    /// Panics if `i` is out of bounds.
    ///
    /// # Examples
    ///
    /// ```
    /// use bit_vec::BitVec;
    ///
    /// let mut bv = BitVec::from_elem(5, false);
    /// bv.set(3, true);
    /// assert_eq!(bv[3], true);
    /// ```
    #[inline]
    #[requires(self.valid() && i@ < self.nbits_l())] //@
    #[ensures((^self).valid() && (^self).nbits_l() == self.nbits_l())] //@
    #[ensures(forall<j> (^self).bit_l(j) == if j == i@ { x } else { self.bit_l(j) })] //@
    #[bitwise_proof] //@
    pub fn set(&mut self, i: usize, x: bool) {
        self.ensure_invariant();
        assert!(
            i < self.nbits,
            "index out of bounds: {:?} >= {:?}",
            i,
            self.nbits
        );
        let w = i / B::bits();
        let b = i % B::bits();
        let flag = B::one() << b;
        let val = if x {
            self.storage[w] | flag
        } else {
            self.storage[w] & !flag
        };
        self.storage[w] = val;
    }

    /// Returns `true` if all bits are 0.
    ///
    /// # Examples
    ///
    /// ```
    /// use bit_vec::BitVec;
    ///
    /// let mut bv = BitVec::from_elem(10, false);
    /// assert_eq!(bv.none(), true);
    ///
    /// bv.set(3, true);
    /// assert_eq!(bv.none(), false);
    /// ```
    #[inline]
    #[cfg(not(creusot))] //@
    pub fn none(&self) -> bool {
        self.blocks().all(|w| w == B::zero())
    }

    /// Shortens a `BitVec`, dropping excess elements.
    ///
    /// If `len` is greater than the vector's current length, this has no
    /// effect.
    ///
    /// # Examples
    ///
    /// ```
    /// use bit_vec::BitVec;
    ///
    /// let mut bv = BitVec::from_bytes(&[0b01001011]);
    /// bv.truncate(2);
    /// assert!(bv.eq_vec(&[false, true]));
    /// ```
    #[inline]
    #[requires(self.valid())] //@
    #[ensures((^self).valid())] //@
    #[ensures((^self).nbits_l() == if len@ < self.nbits_l() { len@ } else { self.nbits_l() })] //@
    #[ensures(forall<j> (^self).elem(j) == (self.elem(j) && j < len@))] //@
    #[ensures(len@ >= self.nbits_l() ==> ^self == *self)] //@
    pub fn truncate(&mut self, len: usize) {
        self.ensure_invariant();
        if len < self.len() {
            self.nbits = len;
            // This fixes (2).
            self.storage.truncate(blocks_for_bits::<B>(len));
            self.fix_last_block();
        }
    }

    /// Reserves capacity for at least `additional` more bits to be inserted in the given
    /// `BitVec`. The collection may reserve more space to avoid frequent reallocations.
    ///
    /// # Panics
    ///
    /// Panics if the new capacity overflows `usize`.
    ///
    /// # Examples
    ///
    /// ```
    /// use bit_vec::BitVec;
    ///
    /// let mut bv = BitVec::from_elem(3, false);
    /// bv.reserve(10);
    /// assert_eq!(bv.len(), 3);
    /// assert!(bv.capacity() >= 13);
    /// ```
    #[inline]
    #[requires(self.valid() && self.nbits_l() + additional@ <= usize::MAX@)] //@
    #[ensures((^self).nbits_l() == self.nbits_l() && (^self).blocks_l() == self.blocks_l())] //@
    pub fn reserve(&mut self, additional: usize) {
        let desired_cap = self
            .len()
            .checked_add(additional)
            .expect("capacity overflow");
        let storage_len = self.storage.len();
        if desired_cap > self.capacity() {
            self.storage
                .reserve(blocks_for_bits::<B>(desired_cap) - storage_len);
        }
    }

    /// Reserves the minimum capacity for exactly `additional` more bits to be inserted in the
    /// given `BitVec`. Does nothing if the capacity is already sufficient.
    ///
    /// Note that the allocator may give the collection more space than it requests. Therefore
    /// capacity can not be relied upon to be precisely minimal. Prefer `reserve` if future
    /// insertions are expected.
    ///
    /// # Panics
    ///
    /// Panics if the new capacity overflows `usize`.
    ///
    /// # Examples
    ///
    /// ```
    /// use bit_vec::BitVec;
    ///
    /// let mut bv = BitVec::from_elem(3, false);
    /// bv.reserve(10);
    /// assert_eq!(bv.len(), 3);
    /// assert!(bv.capacity() >= 13);
    /// ```
    #[inline]
    #[requires(self.valid() && self.nbits_l() + additional@ <= usize::MAX@)] //@
    #[ensures((^self).nbits_l() == self.nbits_l() && (^self).blocks_l() == self.blocks_l())] //@
    pub fn reserve_exact(&mut self, additional: usize) {
        let desired_cap = self
            .len()
            .checked_add(additional)
            .expect("capacity overflow");
        let storage_len = self.storage.len();
        if desired_cap > self.capacity() {
            self.storage
                .reserve_exact(blocks_for_bits::<B>(desired_cap) - storage_len);
        }
    }

    /// Returns the capacity in bits for this bit vector. Inserting any
    /// element less than this amount will not trigger a resizing.
    ///
    /// # Examples
    ///
    /// ```
    /// use bit_vec::BitVec;
    ///
    /// let mut bv = BitVec::new();
    /// bv.reserve(10);
    /// assert!(bv.capacity() >= 10);
    /// ```
    #[inline]
    #[requires(self.valid())] //@
    #[ensures(result@ >= self.nbits_l())] //@
    pub fn capacity(&self) -> usize {
        self.storage.capacity().saturating_mul(B::bits())
    }

    /// Grows the `BitVec` in-place, adding `n` copies of `value` to the `BitVec`.
    ///
    /// # Panics
    ///
    /// Panics if the new len overflows a `usize`.
    ///
    /// # Examples
    ///
    /// ```
    /// use bit_vec::BitVec;
    ///
    /// let mut bv = BitVec::from_bytes(&[0b01001011]);
    /// bv.grow(2, true);
    /// assert_eq!(bv.len(), 10);
    /// assert_eq!(bv.to_bytes(), [0b01001011, 0b11000000]);
    /// ```
    #[requires(self.valid() && self.nbits_l() + n@ <= usize::MAX@)] //@
    #[ensures((^self).valid() && (^self).nbits_l() == self.nbits_l() + n@)] //@
    #[ensures(!value ==> forall<j> (^self).elem(j) == self.elem(j))] //@
    pub fn grow(&mut self, n: usize, value: bool) {
        let _ = snapshot!(const_bits_lemma); //@
        self.ensure_invariant();

        // Note: we just bulk set all the bits in the last word in this fn in multiple places
        // which is technically wrong if not all of these bits are to be used. However, at the end
        // of this fn we call `fix_last_block` at the end of this fn, which should fix this.

        let new_nbits = self.nbits.checked_add(n).expect("capacity overflow");
        let new_nblocks = blocks_for_bits::<B>(new_nbits);
        let full_value = if value { !B::zero() } else { B::zero() };

        // Correct the old tail word, setting or clearing formerly unused bits
        let num_cur_blocks = blocks_for_bits::<B>(self.nbits);
        if self.nbits % B::bits() > 0 {
            let mask = mask_for_bits(self.nbits); //~A1
            if value {
                let block = &mut self.storage[num_cur_blocks - 1];
                *block |= !mask;
            } else {
                // Extra bits are already zero by invariant.
            }
        }

        // Fill in words after the old tail word
        let stop_idx = cmp::min(self.storage.len(), new_nblocks);
        let before_fill = snapshot!(*self); //@
        #[invariant(*self == *before_fill)] //@
        for idx in num_cur_blocks..stop_idx {
            self.storage[idx] = full_value;
        }

        // Allocate new words, if needed
        if new_nblocks > self.storage.len() {
            let to_add = new_nblocks - self.storage.len();
            self.storage.extend(iter::repeat(full_value).take(to_add)); //~A2
        }

        // Adjust internal bit count
        self.nbits = new_nbits;

        self.fix_last_block();
    }

    /// Returns the total number of bits in this vector
    #[inline]
    #[ensures(result@ == self.nbits_l())] //@
    pub fn len(&self) -> usize {
        self.nbits
    }

    /// Sets the number of bits that this `BitVec` considers initialized.
    ///
    /// # Safety
    ///
    /// Almost certainly can cause bad stuff. Only really intended for `BitSet`.
    #[inline]
    #[ensures((^self).nbits_l() == len@ && (^self).blocks_l() == self.blocks_l())] //@
    pub unsafe fn set_len(&mut self, len: usize) {
        self.nbits = len;
    }

    /// Assigns all bits in this vector to the given boolean value.
    ///
    /// # Invariants
    ///
    /// - After a call to `.fill(true)`, the result of [`all`] is `true`.
    /// - After a call to `.fill(false)`, the result of [`none`] is `true`.
    ///
    /// [`all`]: Self::all
    /// [`none`]: Self::none
    #[inline]
    #[requires(self.valid())] //@
    #[ensures((^self).valid() && (^self).nbits_l() == self.nbits_l() && (^self).blocks_l().len() == self.blocks_l().len())] //@
    #[ensures(forall<j> (^self).elem(j) == (bit && 0 <= j && j < self.nbits_l()))] //@
    pub fn fill(&mut self, bit: bool) {
        let _ = snapshot!(const_bits_lemma); //@
        self.ensure_invariant();
        let block = if bit { !B::zero() } else { B::zero() };
        #[invariant(forall<j> 0 <= j && j < produced.len() ==> ^produced[j] == block)] //@
        for w in &mut self.storage {
            *w = block;
        }
        if bit {
            self.fix_last_block();
        }
    }

    /// Shrinks the capacity of the underlying storage as much as
    /// possible.
    ///
    /// It will drop down as close as possible to the length but the
    /// allocator may still inform the underlying storage that there
    /// is space for a few more elements/bits.
    #[ensures((^self).nbits_l() == self.nbits_l() && (^self).blocks_l() == self.blocks_l())] //@
    pub fn shrink_to_fit(&mut self) {
        self.storage.shrink_to_fit();
    }

    /// Removes all bits in this vector.
    ///
    /// Note: this method is not named [`clear`] to avoid confusion whenever [`.fill(false)`]
    /// is needed.
    ///
    /// [`clear`]: Self::clear
    /// [`.fill(false)`]: Self::fill
    #[ensures((^self).valid() && (^self).nbits_l() == 0 && (^self).blocks_l().len() == 0)] //@
    pub fn remove_all(&mut self) {
        self.storage.clear();
        self.nbits = 0;
    }
}

impl Default for BitVec<B> { //~A1
    #[inline]
    #[ensures(result.valid() && result.nbits_l() == 0 && result.blocks_l().len() == 0)] //@
    fn default() -> Self {
        BitVec {
            storage: Vec::new(),
            nbits: 0,
        }
    }
}

impl Clone for BitVec<B> { //~A1
    #[inline]
    #[ensures(result.nbits_l() == self.nbits_l() && result.blocks_l() == self.blocks_l())] //@
    fn clone(&self) -> Self {
        self.ensure_invariant();
        BitVec {
            storage: self.storage.clone(),
            nbits: self.nbits,
        }
    }

    #[inline]
    #[requires(source.valid())] //@
    #[ensures((^self).nbits_l() == source.nbits_l() && (^self).blocks_l() == source.blocks_l())] //@
    fn clone_from(&mut self, source: &Self) {
        debug_assert!(source.is_last_block_fixed());
        self.nbits = source.nbits;
        self.storage.clone_from(&source.storage);
    }
}

/// An iterator over the blocks of a `BitVec`.
#[derive(Clone)]
pub struct Blocks<'a, B: 'a> {
    iter: slice::Iter<'a, B>,
}

//@{
impl<'a> Blocks<'a, B> {
    /// Blocks not yet yielded.
    #[logic(open(self))]
    pub fn rem(self) -> Seq<u32> {
        pearlite! { self.iter@@ }
    }
}

impl<'a> IteratorSpec for Blocks<'a, B> {
    #[logic(open, prophetic)]
    fn completed(&mut self) -> bool {
        pearlite! { resolve(self) && (*self).rem().len() == 0 }
    }

    /// `self.rem() == visited ++ o.rem()`, stated pointwise.
    #[logic(open)]
    fn produces(self, visited: Seq<u32>, o: Self) -> bool {
        pearlite! {
            self.rem().len() == visited.len() + o.rem().len() &&
            (forall<i> 0 <= i && i < visited.len() ==> self.rem()[i] == visited[i]) &&
            (forall<i> 0 <= i && i < o.rem().len() ==> self.rem()[visited.len() + i] == o.rem()[i])
        }
    }

    #[logic(law)]
    #[ensures(self.produces(Seq::empty(), self))]
    fn produces_refl(self) {}

    #[logic(law)]
    #[requires(a.produces(ab, b))]
    #[requires(b.produces(bc, c))]
    #[ensures(a.produces(ab.concat(bc), c))]
    fn produces_trans(a: Self, ab: Seq<u32>, b: Self, bc: Seq<u32>, c: Self) {}
}
//@}
impl Iterator for Blocks<'_, B> { //~A1
    type Item = B;

    #[inline]
    #[ensures(match result { //@
        None => self.completed(), //@
        Some(v) => (*self).produces(Seq::singleton(v), ^self) //@
    })] //@
    fn next(&mut self) -> Option<B> {
        self.iter.next().cloned()
    }

    #[inline]
    #[ensures(result.0@ == self.rem().len() && result.1 == Some(result.0))] //@
    fn size_hint(&self) -> (usize, Option<usize>) {
        self.iter.size_hint()
    }
}

#[cfg(not(creusot))] //@
impl DoubleEndedIterator for Blocks<'_, B> { //~A1
    #[inline]
    fn next_back(&mut self) -> Option<B> {
        self.iter.next_back().cloned()
    }
}

#[cfg(not(creusot))] //@
impl ExactSizeIterator for Blocks<'_, B> {} //~A1
