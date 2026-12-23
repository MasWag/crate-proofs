use creusot_std::{prelude::*, std::iter::IteratorSpec};
#[cfg(creusot)]
use creusot_std::logic::{ops::NthBitLogic, such_that, Mapping, Set};

// These contracts are the interface obligations for an implementation of Flags.
pub trait Flags: Sized + 'static {
    type Bits: LawfulBits;
    const FLAGS: &'static [Flag<Self>];

    #[logic]
    fn mask(&self) -> Set<Int>;

    #[check(terminates)]
    #[ensures(result.mask() == self.mask())]
    fn bits(&self) -> Self::Bits;

    #[check(terminates)]
    #[ensures(result.mask() == bits.mask())]
    fn from_bits_retain(bits: Self::Bits) -> Self;

    #[check(terminates)]
    #[ensures(result.mask().is_empty())]
    fn empty() -> Self {
        Self::from_bits_retain(Self::Bits::empty())
    }

    #[check(terminates)]
    #[ensures(result == self.mask().is_empty())]
    fn is_empty(&self) -> bool {
        self.bits().is_empty()
    }

    #[check(terminates)]
    #[ensures(result == subset(other.mask(), self.mask()))]
    fn contains(&self, other: Self) -> bool {
        self.bits().contains(other.bits())
    }

    #[check(terminates)]
    #[ensures(result == intersects(self.mask(), other.mask()))]
    fn intersects(&self, other: Self) -> bool {
        self.bits().intersects(other.bits())
    }

    #[check(terminates)]
    #[ensures(result.mask() == difference(self.mask(), other.mask()))]
    fn difference(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits().difference(other.bits()))
    }

    #[check(terminates)]
    #[ensures(result.mask() == self.mask().union(other.mask()))]
    fn union(self, other: Self) -> Self {
        Self::from_bits_retain(self.bits().union(other.bits()))
    }

    #[check(terminates)]
    #[ensures((^self).mask() == (*self).mask().union(other.mask()))]
    fn insert(&mut self, other: Self) {
        *self = Self::from_bits_retain(self.bits()).union(other);
    }

    #[check(terminates)]
    #[ensures((^self).mask() == difference((*self).mask(), other.mask()))]
    fn remove(&mut self, other: Self) {
        *self = Self::from_bits_retain(self.bits()).difference(other);
    }

    #[check(terminates)]
    #[ensures(union_of(Self::FLAGS@, Self::FLAGS@.len(), false, result.mask()))]
    fn all() -> Self {
        let mut truncated = Self::Bits::empty();
        let mut i = 0;
        #[invariant(i@ <= Self::FLAGS@.len())]
        #[invariant(union_of(Self::FLAGS@, i@, false, truncated.mask()))]
        #[variant(Self::FLAGS@.len() - i@)]
        while i < Self::FLAGS.len() {
            let flag = &Self::FLAGS[i];
            truncated = truncated.union(flag.value().bits());
            i += 1;
        }
        Self::from_bits_retain(truncated)
    }

    #[check(terminates)]
    #[ensures(union_of(Self::FLAGS@, Self::FLAGS@.len(), true, result.mask()))]
    fn all_named() -> Self {
        let mut truncated = Self::empty().bits();
        let mut i = 0;
        #[invariant(i@ <= Self::FLAGS@.len())]
        #[invariant(union_of(Self::FLAGS@, i@, true, truncated.mask()))]
        #[variant(Self::FLAGS@.len() - i@)]
        while i < Self::FLAGS.len() {
            let flag = &Self::FLAGS[i];
            if !flag.name().is_empty() {
                truncated = truncated.union(flag.value().bits());
            }
            i += 1;
        }
        Self::from_bits_retain(truncated)
    }

    #[check(terminates)]
    #[ensures(lookup(Self::FLAGS@, name@, result))]
    fn from_name(name: &str) -> Option<Self> {
        if name.is_empty() {
            return None;
        }

        let mut i = 0;
        #[invariant(i@ <= Self::FLAGS@.len())]
        #[invariant(forall<j> 0 <= j && j < i@ ==> Self::FLAGS@[j].name_model() != name@)]
        #[variant(Self::FLAGS@.len() - i@)]
        while i < Self::FLAGS.len() {
            let flag = &Self::FLAGS[i];
            if <str as PartialEq>::eq(flag.name(), name) {
                return Some(Self::from_bits_retain(flag.value().bits()));
            }
            i += 1;
        }
        None
    }

    #[check(terminates)]
    #[ensures(result.named().catalogue() == Self::FLAGS@)]
    #[ensures(result.named().cursor() == 0 && !result.done())]
    #[ensures(result.named().source() == self.mask() && result.named().remainder() == self.mask())]
    fn iter(&self) -> Iter<Self> {
        Iter::new(self)
    }

    #[check(terminates)]
    #[ensures(result.catalogue() == Self::FLAGS@)]
    #[ensures(result.cursor() == 0)]
    #[ensures(result.source() == self.mask() && result.remainder() == self.mask())]
    fn iter_names(&self) -> IterNames<Self> {
        IterNames::new(self)
    }

    #[check(terminates)]
    #[ensures(result.catalogue() == Self::FLAGS@ && result.cursor() == 0)]
    fn iter_defined_names() -> IterDefinedNames<Self> {
        IterDefinedNames::new()
    }

    #[check(terminates)]
    #[ensures(result.catalogue() == Self::FLAGS@ && result.cursor() == 0)]
    #[ensures(result.query() == self.mask())]
    fn iter_equal_names(&self) -> IterEqualNames<Self> {
        IterEqualNames::new(self)
    }
}

pub trait LawfulBits: Copy {
    #[logic]
    fn mask(self) -> Set<Int>;

    #[check(terminates)]
    #[ensures(result.mask().is_empty())]
    fn empty() -> Self;

    #[check(terminates)]
    #[ensures(result == self.mask().is_empty())]
    fn is_empty(self) -> bool;

    #[check(terminates)]
    #[ensures(result == subset(other.mask(), self.mask()))]
    fn contains(self, other: Self) -> bool;

    #[check(terminates)]
    #[ensures(result == intersects(self.mask(), other.mask()))]
    fn intersects(self, other: Self) -> bool;

    #[check(terminates)]
    #[ensures(result == (self.mask() == other.mask()))]
    fn equal(self, other: Self) -> bool;

    #[check(terminates)]
    #[ensures(result.mask() == difference(self.mask(), other.mask()))]
    fn difference(self, other: Self) -> Self;

    #[check(terminates)]
    #[ensures(result.mask() == self.mask().union(other.mask()))]
    fn union(self, other: Self) -> Self;
}

#[logic(open)]
pub fn subset(a: Set<Int>, b: Set<Int>) -> bool {
    pearlite! { forall<i> a.contains(i) ==> b.contains(i) }
}

#[logic(open)]
pub fn intersects(a: Set<Int>, b: Set<Int>) -> bool {
    pearlite! { exists<i> a.contains(i) && b.contains(i) }
}

#[logic(open)]
pub fn difference(a: Set<Int>, b: Set<Int>) -> Set<Int> {
    pearlite! { Set::from_predicate(|i: Int| a.contains(i) && !b.contains(i)) }
}

#[logic(open)]
fn union_of<B: Flags>(flags: Seq<Flag<B>>, end: Int, named: bool, mask: Set<Int>) -> bool {
    pearlite! {
        forall<bit> mask.contains(bit) ==
            (exists<j> 0 <= j && j < end
                && (!named || flags[j].name_model().len() != 0)
                && flags[j].mask_model().contains(bit))
    }
}

#[logic(open)]
fn lookup<B: Flags>(flags: Seq<Flag<B>>, name: Seq<char>, value: Option<B>) -> bool {
    pearlite! {
        match value {
            Some(value) => name.len() != 0 &&
                exists<i> 0 <= i && i < flags.len() && flags[i].name_model() == name
                    && value.mask() == flags[i].mask_model()
                    && (forall<j> 0 <= j && j < i ==> flags[j].name_model() != name),
            None => name.len() == 0 ||
                forall<i> 0 <= i && i < flags.len() ==> flags[i].name_model() != name,
        }
    }
}

pub struct Flag<B> {
    name: &'static str,
    value: B,
}

impl<B: Flags> Flag<B> {
    #[logic(open(self))]
    pub fn mask_model(&self) -> Set<Int> {
        pearlite! { self.value_model().mask() }
    }
}

impl<B> Flag<B> {
    #[logic(open(self))]
    pub fn value_model(&self) -> B {
        pearlite! { self.value }
    }

    #[logic(open(self))]
    pub fn name_model(&self) -> Seq<char> {
        pearlite! { self.name@ }
    }

    #[check(terminates)]
    #[ensures(result.name_model() == name@ && result.value_model() == value)]
    pub const fn new(name: &'static str, value: B) -> Self {
        Flag { name, value }
    }

    #[check(terminates)]
    #[ensures(result@ == self.name_model())]
    pub const fn name(&self) -> &'static str {
        self.name
    }

    #[check(terminates)]
    #[ensures(result == &self.value)]
    #[ensures(*result == self.value_model())]
    pub const fn value(&self) -> &B {
        &self.value
    }

    #[check(terminates)]
    #[ensures(result == (self.name_model().len() != 0))]
    pub const fn is_named(&self) -> bool {
        !self.name.is_empty()
    }

    #[check(terminates)]
    #[ensures(result == (self.name_model().len() == 0))]
    pub const fn is_unnamed(&self) -> bool {
        self.name.is_empty()
    }
}

extern_spec! {
    impl str {
        #[check(terminates)]
        #[ensures(result == (self@.len() == 0))]
        fn is_empty(&self) -> bool;
    }
    impl PartialEq for str {
        #[check(terminates)]
        #[ensures(result == (self@ == other@))]
        fn eq(&self, other: &str) -> bool;
    }
}

macro_rules! verified_iterator {
    ($iter:ident, $item:ty) => {
        impl<B: Flags> Iterator for $iter<B> {
            type Item = $item;
        
            #[check(terminates)]
            #[ensures((*self).step(^self, result))]
            #[ensures(match result {
                Some(value) => (*self).produces(Seq::singleton(value), ^self),
                None => self.completed(),
            })]
            fn next(&mut self) -> Option<Self::Item> {
                let _old = snapshot! { *self };
                let value = self.next_core();
                if let Some(ref _item) = value {
                    proof_assert!(_old.step(*self, Some(*_item)));
                    proof_assert!(Self::transition().get((*_old, *self, *_item)));
                    proof_assert! {
                        let edges = trace_one(Self::transition(), *_old, *_item, *self);
                        trace(Self::transition(), *_old, Seq::singleton(*_item), *self, edges)
                    };
                }
                value
            }
        }
    };
}

pub struct IterNames<B: Flags> {
    flags: &'static [Flag<B>],
    idx: usize,
    source: B,
    remaining: B,
}

impl<B: Flags> IterNames<B> {
    #[logic(open(self))]
    pub fn catalogue(self) -> Seq<Flag<B>> {
        pearlite! { self.flags@ }
    }

    #[logic(open(self))]
    pub fn cursor(self) -> Int {
        pearlite! { self.idx@ }
    }

    #[logic(open(self))]
    pub fn source(self) -> Set<Int> {
        pearlite! { self.source.mask() }
    }

    #[logic(open(self))]
    pub fn remainder(self) -> Set<Int> {
        pearlite! { self.remaining.mask() }
    }

    #[check(terminates)]
    #[ensures(result.catalogue() == B::FLAGS@)]
    #[ensures(result.cursor() == 0)]
    #[ensures(result.source() == flags.mask() && result.remainder() == flags.mask())]
    pub fn new(flags: &B) -> Self {
        IterNames {
            flags: B::FLAGS,
            idx: 0,
            remaining: B::from_bits_retain(flags.bits()),
            source: B::from_bits_retain(flags.bits()),
        }
    }

    #[doc(hidden)]
    #[check(terminates)]
    #[ensures(result.catalogue() == flags@ && result.cursor() == 0)]
    #[ensures(result.source() == source.mask() && result.remainder() == remaining.mask())]
    pub const fn __private_const_new(flags: &'static [Flag<B>], source: B, remaining: B) -> Self {
        IterNames {
            flags,
            idx: 0,
            remaining,
            source,
        }
    }

    #[check(terminates)]
    #[ensures(result.mask() == self.remainder())]
    pub fn remaining(&self) -> &B {
        &self.remaining
    }

    #[logic(open)]
    pub fn eligible(self, i: Int) -> bool {
        pearlite! {
            let flag = self.catalogue()[i];
            flag.name_model().len() != 0
                && subset(flag.mask_model(), self.source())
                && intersects(self.remainder(), flag.mask_model())
        }
    }

    #[logic(open)]
    pub fn step(self, next: Self, value: Option<(&'static str, B)>) -> bool {
        pearlite! {
            self.catalogue() == next.catalogue() &&
            self.source() == next.source() &&
            match value {
                Some((name, value)) => {
                    let i = next.cursor() - 1;
                    let flag = self.catalogue()[i];
                    self.cursor() <= i && i < self.catalogue().len() &&
                    (forall<j> self.cursor() <= j && j < i ==> !self.eligible(j)) &&
                    self.eligible(i) &&
                    name@ == flag.name_model() && value.mask() == flag.mask_model() &&
                    next.remainder() == difference(self.remainder(), flag.mask_model())
                }
                None => {
                    (forall<j> self.cursor() <= j && j < self.catalogue().len() ==> !self.eligible(j)) &&
                    next.remainder() == self.remainder() &&
                    next.cursor() == if self.remainder().is_empty() || self.cursor() >= self.catalogue().len()
                        { self.cursor() } else { self.catalogue().len() }
                }
            }
        }
    }

    #[logic(open)]
    pub fn transition() -> Mapping<(Self, Self, (&'static str, B)), bool> {
        pearlite! { |(a, b, item): (Self, Self, (&'static str, B))| a.step(b, Some(item)) }
    }
}

verified_iterator!(IterNames, (&'static str, B));

impl<B: Flags> IterNames<B> {
    #[check(terminates)]
    #[ensures((*self).step(^self, result))]
    fn next_core(&mut self) -> Option<(&'static str, B)> {
        let _start = snapshot! { *self };
        #[invariant(_start.catalogue() == self.catalogue() && _start.source() == self.source())]
        #[invariant(_start.remainder() == self.remainder())]
        #[invariant(_start.cursor() <= self.cursor())]
        #[invariant(_start.cursor() != self.cursor() ==> !self.remainder().is_empty() &&
                    self.cursor() <= self.catalogue().len())]
        #[invariant(forall<j> _start.cursor() <= j && j < self.cursor() ==> !_start.eligible(j))]
        #[variant(if self.cursor() <= self.catalogue().len() {
            self.catalogue().len() - self.cursor()
        } else { 0 })]
        while self.idx < self.flags.len() {
            let flag = &self.flags[self.idx];
            if self.remaining.is_empty() {
                proof_assert!(forall<j> _start.cursor() <= j &&
                    j < _start.catalogue().len() ==> !_start.eligible(j));
                return None;
            }

            self.idx += 1;

            if flag.name().is_empty() {
                proof_assert!(!_start.eligible(self.cursor() - 1));
                continue;
            }

            let bits = flag.value().bits();

            if self.source.contains(B::from_bits_retain(bits))
                && self.remaining.intersects(B::from_bits_retain(bits))
            {
                proof_assert!(_start.eligible(self.cursor() - 1));
                self.remaining.remove(B::from_bits_retain(bits));

                return Some((flag.name(), B::from_bits_retain(bits)));
            }
            proof_assert!(!_start.eligible(self.cursor() - 1));
        }

        None
    }
}

pub struct Iter<B: Flags> {
    inner: IterNames<B>,
    done: bool,
}

impl<B: Flags> Iter<B> {
    #[logic(open(self))]
    pub fn named(self) -> IterNames<B> {
        pearlite! { self.inner }
    }

    #[logic(open(self))]
    pub fn done(self) -> bool {
        pearlite! { self.done }
    }

    #[logic(open)]
    pub fn step(self, next: Self, value: Option<B>) -> bool {
        pearlite! {
            (exists<name: &'static str, flag: B>
                self.named().step(next.named(), Some((name, flag))) &&
                value == Some(flag) && next.done() == self.done())
            ||
            (self.named().step(next.named(), None) && next.done() &&
                if self.done() || self.named().remainder().is_empty() {
                    value == None
                } else {
                    exists<flag: B> value == Some(flag) &&
                        flag.mask() == self.named().remainder()
                })
        }
    }

    #[check(terminates)]
    #[ensures(result.named().catalogue() == B::FLAGS@)]
    #[ensures(result.named().cursor() == 0 && !result.done())]
    #[ensures(result.named().source() == flags.mask() && result.named().remainder() == flags.mask())]
    pub fn new(flags: &B) -> Self {
        Iter {
            inner: IterNames::new(flags),
            done: false,
        }
    }

    #[doc(hidden)]
    #[check(terminates)]
    #[ensures(result.named().catalogue() == flags@)]
    #[ensures(result.named().cursor() == 0 && !result.done())]
    #[ensures(result.named().source() == source.mask() && result.named().remainder() == remaining.mask())]
    pub const fn __private_const_new(flags: &'static [Flag<B>], source: B, remaining: B) -> Self {
        Iter {
            inner: IterNames::__private_const_new(flags, source, remaining),
            done: false,
        }
    }

    #[logic(open)]
    pub fn transition() -> Mapping<(Self, Self, B), bool> {
        pearlite! { |(a, b, item): (Self, Self, B)| a.step(b, Some(item)) }
    }
}

verified_iterator!(Iter, B);

impl<B: Flags> Iter<B> {
    #[check(terminates)]
    #[ensures((*self).step(^self, result))]
    fn next_core(&mut self) -> Option<B> {
        match self.inner.next() {
            Some((_, flag)) => Some(flag),
            None if !self.done => {
                self.done = true;

                if !self.inner.remaining().is_empty() {
                    Some(B::from_bits_retain(self.inner.remaining.bits()))
                } else {
                    None
                }
            }
            None => None,
        }
    }
}


impl LawfulBits for u32 {
    #[logic(open)]
    fn mask(self) -> Set<Int> {
        pearlite! { Set::from_predicate(|i: Int| 0 <= i && i < 32 && self.nth_bit(i)) }
    }

    #[check(terminates)]
    #[bitwise_proof]
    #[ensures(result.mask().is_empty())]
    fn empty() -> Self {
        0
    }

    #[check(terminates)]
    #[bitwise_proof]
    #[ensures(result == self.mask().is_empty())]
    fn is_empty(self) -> bool {
        proof_assert! {
            if self.mask().is_empty() {
                u32_mask_injective(self, 0u32)
            } else {
                true
            }
        };
        self == 0
    }

    #[check(terminates)]
    #[bitwise_proof]
    #[ensures(result == subset(other.mask(), self.mask()))]
    fn contains(self, other: Self) -> bool {
        let common = self & other;
        proof_assert!(subset(other.mask(), self.mask()) ==> common.mask() == other.mask());
        proof_assert! {
            if common.mask() == other.mask() {
                u32_mask_injective(common, other)
            } else {
                true
            }
        };
        common == other
    }

    #[check(terminates)]
    #[bitwise_proof]
    #[ensures(result == intersects(self.mask(), other.mask()))]
    fn intersects(self, other: Self) -> bool {
        let common = self & other;
        proof_assert!(!intersects(self.mask(), other.mask()) ==> equal_u32_bits(common, 0u32));
        proof_assert!(!intersects(self.mask(), other.mask()) ==> common == 0u32);
        common != 0
    }

    #[check(terminates)]
    #[bitwise_proof]
    #[ensures(result == (self.mask() == other.mask()))]
    fn equal(self, other: Self) -> bool {
        proof_assert! {
            if self.mask() == other.mask() {
                u32_mask_injective(self, other)
            } else {
                true
            }
        };
        self == other
    }

    #[check(terminates)]
    #[bitwise_proof]
    #[ensures(result.mask() == difference(self.mask(), other.mask()))]
    fn difference(self, other: Self) -> Self {
        self & !other
    }

    #[check(terminates)]
    #[bitwise_proof]
    #[ensures(result.mask() == self.mask().union(other.mask()))]
    fn union(self, other: Self) -> Self {
        self | other
    }
}

// Why3's BV32 predicate for equality of all in-range bits.
#[logic]
#[builtin("bv.BV32.(==)")]
fn equal_u32_bits(_: u32, _: u32) -> bool {
    dead
}

#[logic(opaque)]
#[bitwise_proof]
#[requires(x.mask() == y.mask())]
#[ensures(result && x == y)]
pub fn u32_mask_injective(x: u32, y: u32) -> bool {
    pearlite! {
        proof_assert!(equal_u32_bits(x, y));
        x == y
    }
}

/// A lawful u32 flags representation with an arbitrary declaration table.
pub struct U32Flags<D>(pub u32, core::marker::PhantomData<D>);

impl<D> U32Flags<D> {
    #[check(terminates)]
    #[ensures(result.0 == word)]
    pub const fn from_word(word: u32) -> Self {
        Self(word, core::marker::PhantomData)
    }
}

pub trait U32Declarations: Sized + 'static {
    const FLAGS: &'static [Flag<U32Flags<Self>>];
}

impl<D: U32Declarations> Flags for U32Flags<D> {
    type Bits = u32;
    const FLAGS: &'static [Flag<Self>] = D::FLAGS;

    #[logic(open)]
    fn mask(&self) -> Set<Int> {
        pearlite! { self.0.mask() }
    }

    #[check(terminates)]
    #[ensures(result.mask() == self.mask())]
    fn bits(&self) -> u32 {
        self.0
    }

    #[check(terminates)]
    #[ensures(result.mask() == bits.mask())]
    fn from_bits_retain(bits: u32) -> Self {
        Self(bits, core::marker::PhantomData)
    }
}

#[logic(open)]
pub fn trace<S, T>(
    step: Mapping<(S, S, T), bool>,
    start: S,
    items: Seq<T>,
    end: S,
    edges: Seq<(S, S)>,
) -> bool {
    pearlite! {
        edges.len() == items.len() &&
        (if items.len() == 0 {
            start == end
        } else {
            edges[0].0 == start && edges[items.len() - 1].1 == end
        }) &&
        (forall<i> 1 <= i && i < edges.len() ==> edges[i - 1].1 == edges[i].0) &&
        (forall<i> 0 <= i && i < edges.len() ==> step.get((edges[i].0, edges[i].1, items[i])))
    }
}

#[logic]
#[requires(step.get((start, end, item)))]
#[ensures(trace(step, start, Seq::singleton(item), end, result))]
fn trace_one<S, T>(step: Mapping<(S, S, T), bool>, start: S, item: T, end: S) -> Seq<(S, S)> {
    pearlite! { Seq::singleton((start, end)) }
}

#[logic]
#[ensures(exists<edges> trace(step, start, Seq::empty(), start, edges))]
fn trace_refl<S, T>(step: Mapping<(S, S, T), bool>, start: S) {
    pearlite! { proof_assert!(trace(step, start, Seq::empty(), start, Seq::empty())); }
}

#[logic]
#[requires(exists<edges> trace(step, a, ab, b, edges))]
#[requires(exists<edges> trace(step, b, bc, c, edges))]
#[ensures(exists<edges> trace(step, a, ab.concat(bc), c, edges))]
fn trace_trans<S, T>(step: Mapping<(S, S, T), bool>, a: S, ab: Seq<T>, b: S, bc: Seq<T>, c: S) {
    pearlite! {
        let edges_ab = such_that(|edges: Seq<(S,S)>| trace(step, a, ab, b, edges));
        let edges_bc = such_that(|edges: Seq<(S,S)>| trace(step, b, bc, c, edges));
        let visited = ab.concat(bc);
        let edges = edges_ab.concat(edges_bc);
        proof_assert!(trace(step, a, visited, c, edges));
    }
}

macro_rules! iterator_spec {
    ($iter:ident) => {
        impl<B: Flags> IteratorSpec for $iter<B> {
            #[logic(open, prophetic)]
            fn produces(self, visited: Seq<Self::Item>, successor: Self) -> bool {
                pearlite! {
                    exists<edges> trace(Self::transition(), self, visited, successor, edges)
                }
            }

            #[logic(open, prophetic)]
            fn completed(&mut self) -> bool {
                pearlite! { (*self).step(^self, None) }
            }

            #[logic(law, prophetic)]
            #[ensures(self.produces(Seq::empty(), self))]
            fn produces_refl(self) {
                trace_refl(Self::transition(), self)
            }

            #[logic(law, prophetic)]
            #[requires(a.produces(ab, b))]
            #[requires(b.produces(bc, c))]
            #[ensures(a.produces(ab.concat(bc), c))]
            fn produces_trans(a: Self, ab: Seq<Self::Item>, b: Self, bc: Seq<Self::Item>, c: Self) {
                trace_trans(Self::transition(), a, ab, b, bc, c)
            }
        }
    };
}

iterator_spec!(IterNames);
iterator_spec!(Iter);

impl<B: Flags> Iter<B> {
    #[logic(open)]
    pub fn pending(self) -> Set<Int> {
        pearlite! {
            if self.done() { Set::empty() } else { self.named().remainder() }
        }
    }

    #[logic(open)]
    pub fn settled(self) -> bool {
        pearlite! {
            self.done() ==> forall<i> self.named().cursor() <= i &&
                i < self.named().catalogue().len() ==> !self.named().eligible(i)
        }
    }

    #[logic(open)]
    pub fn rank(self) -> Int {
        pearlite! {
            let left = self.named().catalogue().len() - self.named().cursor();
            (if left > 0 { left } else { 0 }) + (if self.done() { 0 } else { 1 })
        }
    }

    #[logic]
    #[requires(self.settled())]
    #[requires(self.step(next, value))]
    #[ensures(next.settled())]
    #[ensures(next.named().source() == self.named().source())]
    #[ensures(match value {
        Some(v) => next.rank() < self.rank() && next.rank() >= 0 &&
            subset(v.mask(), self.pending().union(self.named().source())) &&
            self.pending().union(v.mask()) == next.pending().union(v.mask()),
        None => self.pending().is_empty(),
    })]
    fn progress(self, next: Self, value: Option<B>) {
        pearlite! {}
    }
}

/// Consume the verified flags iterator and accumulate the union of its outputs.
#[check(terminates)]
#[ensures(result.mask() == source.mask())]
pub fn rebuild<B: Flags>(source: &B) -> B {
    let mut it = Iter::new(source);
    let mut result = B::Bits::empty();

    #[invariant(it.named().source() == source.mask())]
    #[invariant(it.settled())]
    #[invariant(result.mask().union(it.pending()) == source.mask())]
    #[variant(it.rank())]
    loop {
        let _before = snapshot! { it };
        let value = it.next();
        proof_assert! { _before.progress(it, value); true };
        match value {
            Some(value) => result = result.union(value.bits()),
            None => return B::from_bits_retain(result),
        }
    }
}

pub mod parser;

impl<B: Flags> IterNames<B> {
    /// A finite trace preserves the input catalogue and source, consumes at least
    /// one declaration per output, and removes precisely the emitted bits.
    #[logic]
    #[requires(trace(Self::transition(), self, visited, end, edges))]
    #[ensures(end.catalogue() == self.catalogue() && end.source() == self.source())]
    #[ensures(end.cursor() >= self.cursor() + visited.len())]
    #[ensures(forall<i> 0 <= i && i < visited.len() ==> subset(visited[i].1.mask(), self.source()))]
    #[ensures(forall<bit> end.remainder().contains(bit) == (self.remainder().contains(bit) &&
        !(exists<i> 0 <= i && i < visited.len() && visited[i].1.mask().contains(bit))))]
    #[variant(visited.len())]
    pub fn trace_invariants(
        self,
        visited: Seq<(&'static str, B)>,
        end: Self,
        edges: Seq<(Self, Self)>,
    ) {
        pearlite! {
            if visited.len() > 0 {
                let last = visited.len() - 1;
                let previous = edges[last].0;
                let prefix = visited.subsequence(0, last);
                let prefix_edges = edges.subsequence(0, last);
                proof_assert!(trace(Self::transition(), self, prefix, previous, prefix_edges));
                self.trace_invariants(prefix, previous, prefix_edges);
                proof_assert!(previous.step(end, Some(visited[last])));
                proof_assert!(subset(visited[last].1.mask(), self.source()));
                proof_assert!(forall<i> 0 <= i && i < last ==> prefix[i] == visited[i]);
            }
        }
    }
}

pub struct IterDefinedNames<B: Flags> {
    flags: &'static [Flag<B>],
    idx: usize,
}

impl<B: Flags> IterDefinedNames<B> {
    #[logic(open(self))]
    pub fn catalogue(self) -> Seq<Flag<B>> {
        pearlite! { self.flags@ }
    }

    #[logic(open(self))]
    pub fn cursor(self) -> Int {
        pearlite! { self.idx@ }
    }

    #[check(terminates)]
    #[ensures(result.catalogue() == B::FLAGS@ && result.cursor() == 0)]
    pub fn new() -> Self {
        Self {
            flags: B::FLAGS,
            idx: 0,
        }
    }

    #[logic(open)]
    pub fn step(self, next: Self, value: Option<(&'static str, B)>) -> bool {
        pearlite! {
            self.catalogue() == next.catalogue() &&
            match value {
                Some((name, value)) => {
                    let i = next.cursor() - 1;
                    let flag = self.catalogue()[i];
                    self.cursor() <= i && i < self.catalogue().len() &&
                    flag.name_model().len() != 0 && name@ == flag.name_model() &&
                    value.mask() == flag.mask_model() &&
                    (forall<j> self.cursor() <= j && j < i ==>
                        self.catalogue()[j].name_model().len() == 0)
                }
                None => {
                    (forall<j> self.cursor() <= j && j < self.catalogue().len() ==>
                        self.catalogue()[j].name_model().len() == 0) &&
                    next.cursor() == if self.cursor() < self.catalogue().len() {
                        self.catalogue().len()
                    } else {
                        self.cursor()
                    }
                }
            }
        }
    }

    #[logic(open)]
    pub fn transition() -> Mapping<(Self, Self, (&'static str, B)), bool> {
        pearlite! { |(a, b, item): (Self, Self, (&'static str, B))| a.step(b, Some(item)) }
    }

    #[check(terminates)]
    #[ensures((*self).step(^self, result))]
    fn next_core(&mut self) -> Option<(&'static str, B)> {
        let _start = snapshot! { *self };
        #[invariant(_start.catalogue() == self.catalogue())]
        #[invariant(_start.cursor() <= self.cursor())]
        #[invariant(self.cursor() <= self.catalogue().len() || self.cursor() == _start.cursor())]
        #[invariant(forall<j> _start.cursor() <= j && j < self.cursor() ==>
                     self.catalogue()[j].name_model().len() == 0)]
        #[variant(if self.cursor() <= self.catalogue().len() {
            self.catalogue().len() - self.cursor()
        } else { 0 })]
        while self.idx < self.flags.len() {
            let flag = &self.flags[self.idx];
            self.idx += 1;
            if flag.is_named() {
                return Some((flag.name(), B::from_bits_retain(flag.value().bits())));
            }
        }
        None
    }
}

verified_iterator!(IterDefinedNames, (&'static str, B));
iterator_spec!(IterDefinedNames);

pub struct IterEqualNames<B: Flags> {
    inner: IterDefinedNames<B>,
    bits: B::Bits,
}

impl<B: Flags> IterEqualNames<B> {
    #[logic(open(self))]
    pub fn catalogue(self) -> Seq<Flag<B>> {
        pearlite! { self.inner.catalogue() }
    }

    #[logic(open(self))]
    pub fn cursor(self) -> Int {
        pearlite! { self.inner.cursor() }
    }

    #[logic(open(self))]
    pub fn query(self) -> Set<Int> {
        pearlite! { self.bits.mask() }
    }

    #[logic(open)]
    pub fn matches(self, i: Int) -> bool {
        pearlite! {
            self.catalogue()[i].name_model().len() != 0 &&
            self.catalogue()[i].mask_model() == self.query()
        }
    }

    #[check(terminates)]
    #[ensures(result.catalogue() == B::FLAGS@ && result.cursor() == 0)]
    #[ensures(result.query() == value.mask())]
    pub fn new(value: &B) -> Self {
        Self {
            inner: B::iter_defined_names(),
            bits: value.bits(),
        }
    }

    #[logic(open)]
    pub fn step(self, next: Self, value: Option<&'static str>) -> bool {
        pearlite! {
            self.catalogue() == next.catalogue() && self.query() == next.query() &&
            match value {
                Some(name) => {
                    let i = next.cursor() - 1;
                    self.cursor() <= i && i < self.catalogue().len() &&
                    self.matches(i) && name@ == self.catalogue()[i].name_model() &&
                    (forall<j> self.cursor() <= j && j < i ==> !self.matches(j))
                }
                None => {
                    (forall<j> self.cursor() <= j && j < self.catalogue().len() ==> !self.matches(j)) &&
                    next.cursor() == if self.cursor() < self.catalogue().len() {
                        self.catalogue().len()
                    } else {
                        self.cursor()
                    }
                }
            }
        }
    }

    #[logic(open)]
    pub fn transition() -> Mapping<(Self, Self, &'static str), bool> {
        pearlite! { |(a, b, item): (Self, Self, &'static str)| a.step(b, Some(item)) }
    }

    #[check(terminates)]
    #[ensures((*self).step(^self, result))]
    fn next_core(&mut self) -> Option<&'static str> {
        let _start = snapshot! { *self };
        #[invariant(_start.catalogue() == self.catalogue() && _start.query() == self.query())]
        #[invariant(_start.cursor() <= self.cursor())]
        #[invariant(self.cursor() <= self.catalogue().len() || self.cursor() == _start.cursor())]
        #[invariant(forall<j> _start.cursor() <= j && j < self.cursor() ==> !_start.matches(j))]
        #[variant(if self.cursor() <= self.catalogue().len() {
            self.catalogue().len() - self.cursor()
        } else { 0 })]
        loop {
            let _before = snapshot! { self.inner };
            match self.inner.next() {
                Some((name, flags)) => {
                    let _selected = snapshot! { self.cursor() - 1 };
                    proof_assert!(forall<j> _before.cursor() <= j && j < *_selected ==>
                        !_start.matches(j));
                    if flags.bits().equal(self.bits) {
                        return Some(name);
                    }
                    proof_assert!(!_start.matches(*_selected));
                }
                None => return None,
            }
        }
    }
}

verified_iterator!(IterEqualNames, &'static str);
iterator_spec!(IterEqualNames);
