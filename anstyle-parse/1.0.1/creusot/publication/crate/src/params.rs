//! Fixed size parameters list with optional subparameters.

use core::fmt::{self, Debug, Formatter};
// @creusot-begin
#[cfg(creusot)]
use creusot_std::std::default::Default;
#[allow(unused_imports)]
use creusot_std::prelude::{ensures, logic, pearlite, requires, variant, DeepModel, Int, IteratorSpec, Seq, View};
// @creusot-end

pub(crate) const MAX_PARAMS: usize = 32;

#[cfg_attr(not(creusot), derive(Default, Clone, PartialEq, Eq))] // @publication-replaces #[derive(Default, Clone, PartialEq, Eq)]
#[cfg_attr(creusot, derive(Default, Clone))] // @publication
pub struct Params {
    /// Number of subparameters for each parameter.
    ///
    /// For each entry in the `params` slice, this stores the length of the param as number of
    /// subparams at the same index as the param in the `params` slice.
    ///
    /// At the subparam positions the length will always be `0`.
    #[cfg(not(creusot))] // @creusot
    subparams: [u8; MAX_PARAMS],

    /// All parameters and subparameters.
    #[cfg(not(creusot))] // @creusot
    params: [u16; MAX_PARAMS],

    /// Number of suparameters in the current parameter.
    #[cfg(not(creusot))] // @creusot
    current_subparams: u8,

    /// Total number of parameters and subparameters.
    #[cfg(not(creusot))] // @creusot
    len: usize,
    // @creusot-begin
    // Crate-visible under Creusot only (see utf8parse::Parser).
    #[cfg(creusot)]
    pub(crate) subparams: [u8; MAX_PARAMS],
    #[cfg(creusot)]
    pub(crate) params: [u16; MAX_PARAMS],
    #[cfg(creusot)]
    pub(crate) current_subparams: u8,
    #[cfg(creusot)]
    pub(crate) len: usize,
    // @creusot-end
}

impl Params {
    /// Returns the number of parameters.
    #[inline]
    #[ensures(result == self.len)] // @creusot
    pub fn len(&self) -> usize {
        self.len
    }

    /// Returns `true` if there are no parameters present.
    #[inline]
    #[ensures(result == (self.len@ == 0))] // @creusot
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Returns an iterator over all parameters and subparameters.
    #[inline]
    #[ensures(result.params == self && result.index@ == 0)] // @creusot
    pub fn iter(&self) -> ParamsIter<'_> {
        ParamsIter::new(self)
    }

    /// Returns `true` if there is no more space for additional parameters.
    #[inline]
    #[ensures(result == (self.len@ == 32))] // @creusot
    pub(crate) fn is_full(&self) -> bool {
        self.len == MAX_PARAMS
    }

    /// Clear all parameters.
    #[inline]
    // @creusot-begin
    #[ensures((^self).len@ == 0 && (^self).current_subparams@ == 0)]
    #[ensures((^self).params == self.params && (^self).subparams == self.subparams)]
    // @creusot-end
    pub(crate) fn clear(&mut self) {
        self.current_subparams = 0;
        self.len = 0;
    }

    /// Add an additional parameter.
    #[inline]
    // @creusot-begin
    #[requires(self.current_subparams@ <= self.len@ && self.len@ < 32)]
    #[ensures((^self).len@ == self.len@ + 1)]
    #[ensures((^self).current_subparams@ == 0)]
    #[ensures((^self).params@ == self.params@.set(self.len@, item))]
    #[ensures((^self).subparams@ == self.subparams@.set(self.len@ - self.current_subparams@,
        self.current_subparams + 1u8))]
    // @creusot-end
    pub(crate) fn push(&mut self, item: u16) {
        self.subparams[self.len - self.current_subparams as usize] = self.current_subparams + 1;
        self.params[self.len] = item;
        self.current_subparams = 0;
        self.len += 1;
    }

    /// Add an additional subparameter to the current parameter.
    #[inline]
    // @creusot-begin
    #[requires(self.current_subparams@ <= self.len@ && self.len@ < 32)]
    #[ensures((^self).len@ == self.len@ + 1)]
    #[ensures((^self).current_subparams@ == self.current_subparams@ + 1)]
    #[ensures((^self).params@ == self.params@.set(self.len@, item))]
    #[ensures((^self).subparams@ == self.subparams@.set(self.len@ - self.current_subparams@,
        self.current_subparams + 1u8))]
    // @creusot-end
    pub(crate) fn extend(&mut self, item: u16) {
        self.subparams[self.len - self.current_subparams as usize] = self.current_subparams + 1;
        self.params[self.len] = item;
        self.current_subparams += 1;
        self.len += 1;
    }
}

// @creusot-begin
/// `Params` equality is out of scope; the identity deep model only lets the release
/// `PartialEq` derive translate. No `PartialEq for Params` contract is claimed.
impl DeepModel for Params {
    type DeepModelTy = Params;

    #[logic(open)]
    fn deep_model(self) -> Params {
        self
    }
}

impl Params {
    /// `params_wf_from` (specification.md 5.1).
    #[logic]
    #[variant(self.len@ - i)]
    #[ensures(result == if i == self.len@ { true }
              else if i < self.len@ && 1 <= self.subparams[i]@ && i + self.subparams[i]@ <= self.len@ {
                  self.wf_from(i + self.subparams[i]@) } else { false })]
    pub(crate) fn wf_from(self, i: Int) -> bool {
        pearlite! {
            if i == self.len@ { true }
            else if i < self.len@ && 1 <= self.subparams[i]@ && i + self.subparams[i]@ <= self.len@ {
                self.wf_from(i + self.subparams[i]@) } else { false }
        }
    }

    /// `params_groups_from` (specification.md 5.1).
    #[logic]
    #[variant(self.len@ - i)]
    #[ensures(result == if i >= self.len@ || self.subparams[i]@ < 1 { Seq::empty() }
              else { Seq::singleton(self.params@.subsequence(i, i + self.subparams[i]@))
                     .concat(self.groups_from(i + self.subparams[i]@)) })]
    pub(crate) fn groups_from(self, i: Int) -> Seq<Seq<u16>> {
        pearlite! {
            if i >= self.len@ || self.subparams[i]@ < 1 { Seq::empty() }
            else { Seq::singleton(self.params@.subsequence(i, i + self.subparams[i]@))
                   .concat(self.groups_from(i + self.subparams[i]@)) }
        }
    }

    /// Number of values in the open group (`open_len`, specification.md 5.2).
    #[logic]
    #[ensures(result == self.current_subparams@)]
    pub(crate) fn open_len(self) -> Int {
        pearlite! { self.current_subparams@ }
    }

    /// `params_inv` (specification.md 5.1).
    #[logic]
    #[ensures(result == (self.len@ <= 32 && self.current_subparams@ <= self.len@ && self.wf_from(0)
        && (self.current_subparams@ == 0
            || (self.groups_from(0).len() > 0
                && self.groups_from(0)[self.groups_from(0).len() - 1].len() == self.current_subparams@))))]
    pub(crate) fn params_inv(self) -> bool {
        pearlite! {
            self.len@ <= 32 && self.current_subparams@ <= self.len@ && self.wf_from(0)
            && (self.current_subparams@ == 0
                || (self.groups_from(0).len() > 0
                    && self.groups_from(0)[self.groups_from(0).len() - 1].len() == self.current_subparams@))
        }
    }

    /// All-zero arrays and no parameters (part of `is_initial`, specification.md 5.4).
    #[logic]
    #[ensures(result == ((forall<i> 0 <= i && i < 32 ==> self.subparams[i]@ == 0 && self.params[i]@ == 0)
            && self.current_subparams@ == 0 && self.len@ == 0))]
    pub(crate) fn is_initial(self) -> bool {
        pearlite! {
            (forall<i> 0 <= i && i < 32 ==> self.subparams[i]@ == 0 && self.params[i]@ == 0)
            && self.current_subparams@ == 0 && self.len@ == 0
        }
    }
}

/// Placeholder iterator model so that the release `Iterator` impl translates. `ParamsIter` is
/// out of scope: this model does not describe the produced items and no contract of
/// `ParamsIter::next` is claimed.
impl<'a> IteratorSpec for ParamsIter<'a> {
    #[logic(prophetic)]
    #[ensures(result == (self.params == o.params && self.index@ <= o.index@))]
    fn produces(self, _visited: Seq<&'a [u16]>, o: Self) -> bool {
        pearlite! { self.params == o.params && self.index@ <= o.index@ }
    }

    #[logic(prophetic)]
    #[ensures(result == ((*self).index@ >= (*self).params.len@ && ^self == *self))]
    fn completed(&mut self) -> bool {
        pearlite! { (*self).index@ >= (*self).params.len@ && ^self == *self }
    }

    #[logic(law, prophetic)]
    #[creusot_std::macros::ensures(self.produces(Seq::empty(), self))]
    fn produces_refl(self) {}

    #[logic(law, prophetic)]
    #[creusot_std::macros::requires(a.produces(ab, b))]
    #[creusot_std::macros::requires(b.produces(bc, c))]
    #[creusot_std::macros::ensures(a.produces(ab.concat(bc), c))]
    fn produces_trans(a: Self, ab: Seq<&'a [u16]>, b: Self, bc: Seq<&'a [u16]>, c: Self) {}
}

// @creusot-end
impl<'a> IntoIterator for &'a Params {
    type IntoIter = ParamsIter<'a>;
    type Item = &'a [u16];

    #[ensures(result.params == self && result.index@ == 0)] // @creusot
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}

/// Immutable subparameter iterator.
pub struct ParamsIter<'a> {
    params: &'a Params,
    index: usize,
}

impl<'a> ParamsIter<'a> {
    #[ensures(result.params == params && result.index@ == 0)] // @creusot
    fn new(params: &'a Params) -> Self {
        Self { params, index: 0 }
    }
}

impl<'a> Iterator for ParamsIter<'a> {
    type Item = &'a [u16];

    #[cfg_attr(creusot, creusot::no_translate)] // @publication
    fn next(&mut self) -> Option<Self::Item> {
        if self.index >= self.params.len() {
            return None;
        }

        // Get all subparameters for the current parameter.
        let num_subparams = self.params.subparams[self.index];
        let param = &self.params.params[self.index..self.index + num_subparams as usize];

        // Jump to the next parameter.
        self.index += num_subparams as usize;

        Some(param)
    }

    #[cfg_attr(creusot, creusot::no_translate)] // @publication
    fn size_hint(&self) -> (usize, Option<usize>) {
        let remaining = self.params.len() - self.index;
        (remaining, Some(remaining))
    }
}

impl Debug for Params {
    #[cfg_attr(creusot, creusot::no_translate)] // @publication
    fn fmt(&self, f: &mut Formatter<'_>) -> fmt::Result {
        write!(f, "[")?;

        for (i, param) in self.iter().enumerate() {
            if i != 0 {
                write!(f, ";")?;
            }

            for (i, subparam) in param.iter().enumerate() {
                if i != 0 {
                    write!(f, ":")?;
                }

                subparam.fmt(f)?;
            }
        }

        write!(f, "]")
    }
}
