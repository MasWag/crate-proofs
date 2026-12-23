//! Verification-only models, invariants and checked consumer statements for anstyle-parse
//! (specification.md sections 3.3, 3.4 and 5.4).
//!
//! This module is an addition of the Creusot workspace. Every program function here is
//! verification-only (`cfg(creusot)`) and states a specification contract in terms of the
//! contract that the annotated release item exposes.
use crate::state::State;
use crate::{Parser, Utf8Parser};
use creusot_std::prelude::*;

/// `Utf8Parser@ := self.utf8_parser@` (the pending byte sequence).
impl View for Utf8Parser {
    type ViewTy = Seq<u8>;

    #[logic]
    #[ensures(result == (self.utf8_parser@))]
    fn view(self) -> Seq<u8> {
        pearlite! { self.utf8_parser@ }
    }
}

/// The type invariant of `Utf8Parser` is `U8P-INV` of its field.
impl Invariant for Utf8Parser {
    #[logic]
    #[ensures(result == (self.utf8_parser.inv_u8p()))]
    fn invariant(self) -> bool {
        pearlite! { self.utf8_parser.inv_u8p() }
    }
}

/// `U8-EQ` uses the pending view as the deep model.
impl DeepModel for Utf8Parser {
    type DeepModelTy = Seq<u8>;

    #[logic]
    #[ensures(result == (self.utf8_parser@))]
    fn deep_model(self) -> Seq<u8> {
        pearlite! { self.utf8_parser@ }
    }
}

/// `Parser<C>` equality is out of scope (specification.md section 1). The identity deep model
/// only lets the release `PartialEq` derive translate; no `PartialEq for Parser<C>` contract is
/// claimed.
impl<C> DeepModel for Parser<C> {
    type DeepModelTy = Parser<C>;

    #[logic(open)]
    fn deep_model(self) -> Parser<C> {
        self
    }
}

/// `is_initial` (specification.md section 5.4), for the non-accumulator fields.
#[logic]
#[ensures(result == (p.state == State::Ground
        && p.intermediates[0]@ == 0 && p.intermediates[1]@ == 0
        && p.intermediate_idx@ == 0
        && p.params.is_initial()
        && p.param@ == 0
        && p.osc_raw@ == Seq::empty()
        && (forall<i> 0 <= i && i < 16 ==> p.osc_params[i].0@ == 0 && p.osc_params[i].1@ == 0)
        && p.osc_num_params@ == 0
        && p.ignoring == false))]
pub fn is_initial_fields<C>(p: Parser<C>) -> bool {
    pearlite! {
        p.state == State::Ground
        && p.intermediates[0]@ == 0 && p.intermediates[1]@ == 0
        && p.intermediate_idx@ == 0
        && p.params.is_initial()
        && p.param@ == 0
        && p.osc_raw@ == Seq::empty()
        && (forall<i> 0 <= i && i < 16 ==> p.osc_params[i].0@ == 0 && p.osc_params[i].1@ == 0)
        && p.osc_num_params@ == 0
        && p.ignoring == false
    }
}

#[logic]
#[ensures(result == (is_initial_fields(p) && p.utf8_parser@ == Seq::empty()))]
pub fn is_initial(p: Parser<Utf8Parser>) -> bool {
    pearlite! { is_initial_fields(p) && p.utf8_parser@ == Seq::empty() }
}

// Checked consumer statements of the derived `Utf8Parser` and `Parser` impls
// (specification.md 3.4 and 5.4). They are verification-only and call the annotated bodies.

/// `U8-DEFAULT`.
#[cfg(creusot)]
#[ensures(result@ == Seq::empty())]
pub fn u8_default() -> Utf8Parser {
    Utf8Parser::default()
}

/// `U8-CLONE`.
#[cfg(creusot)]
#[ensures(result == *p)]
pub fn u8_clone(p: &Utf8Parser) -> Utf8Parser {
    p.clone()
}

/// `U8-EQ`.
#[cfg(creusot)]
#[ensures(result == (a@ == b@))]
pub fn u8_eq(a: &Utf8Parser, b: &Utf8Parser) -> bool {
    a == b
}

/// `DEFAULT-U8`.
#[cfg(creusot)]
#[ensures(is_initial(result))]
pub fn default_u8() -> Parser<Utf8Parser> {
    Parser::default()
}

/// Abstract parser model (specification.md 5.2), logic-only.
pub struct PModel<C> {
    pub state: State,
    pub inter: Seq<u8>,
    pub ignoring: bool,
    pub groups: Seq<Seq<u16>>,
    pub open_len: Int,
    pub param: Int,
    pub osc_fields: Seq<Seq<u8>>,
    pub osc_cur: Seq<u8>,
    pub acc: C,
}

/// End offset of the last stored OSC field (0 when there is none).
#[logic]
#[ensures(result == if p.osc_num_params@ == 0 { 0 } else { p.osc_params[p.osc_num_params@ - 1].1@ })]
pub fn osc_last_end<C>(p: Parser<C>) -> Int {
    pearlite! { if p.osc_num_params@ == 0 { 0 } else { p.osc_params[p.osc_num_params@ - 1].1@ } }
}

/// `model` (specification.md 5.2).
#[logic]
#[ensures(result == PModel {
    state: p.state,
    inter: p.intermediates@.subsequence(0, p.intermediate_idx@),
    ignoring: p.ignoring,
    groups: p.params.groups_from(0),
    open_len: p.params.open_len(),
    param: p.param@,
    osc_fields: Seq::create(p.osc_num_params@,
        |i: Int| p.osc_raw@.subsequence(p.osc_params[i].0@, p.osc_params[i].1@)),
    osc_cur: p.osc_raw@.subsequence(osc_last_end(p), p.osc_raw@.len()),
    acc: p.utf8_parser,
})]
pub fn model<C>(p: Parser<C>) -> PModel<C> {
    pearlite! {
        PModel {
            state: p.state,
            inter: p.intermediates@.subsequence(0, p.intermediate_idx@),
            ignoring: p.ignoring,
            groups: p.params.groups_from(0),
            open_len: p.params.open_len(),
            param: p.param@,
            osc_fields: Seq::create(p.osc_num_params@,
                |i: Int| p.osc_raw@.subsequence(p.osc_params[i].0@, p.osc_params[i].1@)),
            osc_cur: p.osc_raw@.subsequence(osc_last_end(p), p.osc_raw@.len()),
            acc: p.utf8_parser,
        }
    }
}

/// `init_model(c0)` (specification.md 5.2).
#[logic(open)]
pub fn init_model<C>(c0: C) -> PModel<C> {
    pearlite! {
        PModel {
            state: State::Ground, inter: Seq::empty(), ignoring: false, groups: Seq::empty(),
            open_len: 0, param: 0, osc_fields: Seq::empty(), osc_cur: Seq::empty(), acc: c0,
        }
    }
}

/// `parser_inv` (`PINV`, specification.md 5.1).
#[logic]
#[ensures(result == (p.state != State::Anywhere
    && p.intermediate_idx@ <= 2
    && p.params.params_inv()
    && p.osc_num_params@ <= 16
    && (forall<i> 0 <= i && i < p.osc_num_params@ ==>
           p.osc_params[i].0@ <= p.osc_params[i].1@
        && p.osc_params[i].1@ <= p.osc_raw@.len()
        && (i == 0 ==> p.osc_params[i].0@ == 0)
        && (i > 0 ==> p.osc_params[i].0@ == p.osc_params[i - 1].1@))))]
pub fn parser_inv<C>(p: Parser<C>) -> bool {
    pearlite! {
        p.state != State::Anywhere
        && p.intermediate_idx@ <= 2
        && p.params.params_inv()
        && p.osc_num_params@ <= 16
        && (forall<i> 0 <= i && i < p.osc_num_params@ ==>
               p.osc_params[i].0@ <= p.osc_params[i].1@
            && p.osc_params[i].1@ <= p.osc_raw@.len()
            && (i == 0 ==> p.osc_params[i].0@ == 0)
            && (i > 0 ==> p.osc_params[i].0@ == p.osc_params[i - 1].1@))
    }
}

/// `DEFAULT-GEN`.
#[cfg(creusot)]
#[ensures(parser_inv(result))]
#[ensures(is_initial_fields(result))]
#[ensures(exists<c0: C> C::default.postcondition((), c0) && result.utf8_parser == c0
          && model(result) == init_model(c0))]
pub fn default_gen<C: Default>() -> Parser<C> {
    let p = Parser::default();
    proof_assert!(p.intermediates@.subsequence(0, 0).ext_eq(Seq::empty()));
    proof_assert!(p.osc_raw@.subsequence(0, 0).ext_eq(Seq::empty()));
    proof_assert!(Seq::create(0, |i: Int| p.osc_raw@.subsequence(p.osc_params[i].0@, p.osc_params[i].1@)).ext_eq(Seq::empty()));
    proof_assert!(model(p) == init_model(p.utf8_parser));
    p
}

/// `U8-ADD-RESTART` (specification.md 3.3), stated exactly as the specification's
/// postcondition: `pre` is `self@`, `post` is `(^self)@`.
#[logic(open)]
pub fn u8_add_restart_post(pre: Seq<u8>, byte: u8, post: Seq<u8>) -> bool {
    pearlite! {
        pre.len() > 0 && crate::utf8_spec::u8_outcome(pre, byte) == crate::utf8_spec::AddOutcome::Bad
            && crate::utf8_spec::is_lead(byte@)
        ==> post == Seq::singleton(byte)
    }
}

/// Negative witness for `U8-ADD-RESTART` (finding 004), derived from the proved `U8-ADD`
/// contract: on the trace `default(); add(0xC2); add(0xC3)` the second call returns U+FFFD and
/// leaves the pending sequence empty, so the restart postcondition (which requires `[0xC3]`)
/// is false for this call.
#[cfg(creusot)]
#[ensures(exists<c: char> result.1 == Some(c) && c@ == 0xFFFD)]
#[ensures(result.0@ == Seq::empty())]
#[ensures(!u8_add_restart_post(Seq::singleton(0xC2u8), 0xC3u8, result.0@))]
pub fn u8_add_restart_refuted() -> (Utf8Parser, Option<char>) {
    use crate::CharAccumulator;
    let mut p = Utf8Parser::default();
    let first = p.add(0xC2);
    proof_assert!(first == None);
    proof_assert!(p@ == Seq::singleton(0xC2u8));
    let second = p.add(0xC3);
    (p, second)
}

/// Storage witness for ANSTYLE-PARSE-002. After an append and a clear the
/// logical list is empty, but both arrays still contain the earlier entry.
#[cfg(creusot)]
#[ensures(result.len@ == 0 && result.current_subparams@ == 0)]
#[ensures(result.params[0]@ == 1 && result.subparams[0]@ == 1)]
#[ensures(forall<i> 1 <= i && i < 32 ==> result.params[i]@ == 0 && result.subparams[i]@ == 0)]
pub fn stale_params_after_clear() -> crate::Params {
    let mut params = crate::Params::default();
    params.push(1);
    params.clear();
    params
}
