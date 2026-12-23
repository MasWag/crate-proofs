#![allow(clippy::exhaustive_enums)]

use core::mem;
// @creusot-begin
#[cfg(creusot)]
use creusot_std::std::default::Default;
#[allow(unused_imports)]
#[cfg(creusot)] // @publication
use creusot_std::std::cmp::PartialEq; // @publication
use creusot_std::prelude::{ensures, DeepModel, View};
// @creusot-end

#[cfg_attr(creusot, derive(DeepModel))] // @creusot
#[derive(Debug, Copy, Clone, PartialEq, Eq)]
#[repr(u8)]
#[derive(Default)]
pub enum State {
    Anywhere = 0,
    CsiEntry = 1,
    CsiIgnore = 2,
    CsiIntermediate = 3,
    CsiParam = 4,
    DcsEntry = 5,
    DcsIgnore = 6,
    DcsIntermediate = 7,
    DcsParam = 8,
    DcsPassthrough = 9,
    Escape = 10,
    EscapeIntermediate = 11,
    #[default]
    Ground = 12,
    OscString = 13,
    SosPmApcString = 14,
    Utf8 = 15,
}

impl TryFrom<u8> for State {
    type Error = u8;

    #[inline(always)]
    // @creusot-begin
    #[ensures(raw@ == 0 ==> result == Ok(State::Anywhere))]
    #[ensures(raw@ == 1 ==> result == Ok(State::CsiEntry))]
    #[ensures(raw@ == 2 ==> result == Ok(State::CsiIgnore))]
    #[ensures(raw@ == 3 ==> result == Ok(State::CsiIntermediate))]
    #[ensures(raw@ == 4 ==> result == Ok(State::CsiParam))]
    #[ensures(raw@ == 5 ==> result == Ok(State::DcsEntry))]
    #[ensures(raw@ == 6 ==> result == Ok(State::DcsIgnore))]
    #[ensures(raw@ == 7 ==> result == Ok(State::DcsIntermediate))]
    #[ensures(raw@ == 8 ==> result == Ok(State::DcsParam))]
    #[ensures(raw@ == 9 ==> result == Ok(State::DcsPassthrough))]
    #[ensures(raw@ == 10 ==> result == Ok(State::Escape))]
    #[ensures(raw@ == 11 ==> result == Ok(State::EscapeIntermediate))]
    #[ensures(raw@ == 12 ==> result == Ok(State::Ground))]
    #[ensures(raw@ == 13 ==> result == Ok(State::OscString))]
    #[ensures(raw@ == 14 ==> result == Ok(State::SosPmApcString))]
    #[ensures(raw@ == 15 ==> result == Ok(State::Utf8))]
    #[ensures(raw@ >= 16 ==> result == Err(raw))]
    // @creusot-end
    fn try_from(raw: u8) -> Result<Self, Self::Error> {
        STATES.get(raw as usize).ok_or(raw).copied()
    }
}

const STATES: [State; 16] = [
    State::Anywhere,
    State::CsiEntry,
    State::CsiIgnore,
    State::CsiIntermediate,
    State::CsiParam,
    State::DcsEntry,
    State::DcsIgnore,
    State::DcsIntermediate,
    State::DcsParam,
    State::DcsPassthrough,
    State::Escape,
    State::EscapeIntermediate,
    State::Ground,
    State::OscString,
    State::SosPmApcString,
    State::Utf8,
];

#[cfg_attr(creusot, derive(DeepModel))] // @creusot
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
#[derive(Default)]
pub enum Action {
    #[default]
    Nop = 0,
    Clear = 1,
    Collect = 2,
    CsiDispatch = 3,
    EscDispatch = 4,
    Execute = 5,
    Hook = 6,
    Ignore = 7,
    OscEnd = 8,
    OscPut = 9,
    OscStart = 10,
    Param = 11,
    Print = 12,
    Put = 13,
    Unhook = 14,
    BeginUtf8 = 15,
}

impl TryFrom<u8> for Action {
    type Error = u8;

    #[inline(always)]
    // @creusot-begin
    #[ensures(raw@ == 0 ==> result == Ok(Action::Nop))]
    #[ensures(raw@ == 1 ==> result == Ok(Action::Clear))]
    #[ensures(raw@ == 2 ==> result == Ok(Action::Collect))]
    #[ensures(raw@ == 3 ==> result == Ok(Action::CsiDispatch))]
    #[ensures(raw@ == 4 ==> result == Ok(Action::EscDispatch))]
    #[ensures(raw@ == 5 ==> result == Ok(Action::Execute))]
    #[ensures(raw@ == 6 ==> result == Ok(Action::Hook))]
    #[ensures(raw@ == 7 ==> result == Ok(Action::Ignore))]
    #[ensures(raw@ == 8 ==> result == Ok(Action::OscEnd))]
    #[ensures(raw@ == 9 ==> result == Ok(Action::OscPut))]
    #[ensures(raw@ == 10 ==> result == Ok(Action::OscStart))]
    #[ensures(raw@ == 11 ==> result == Ok(Action::Param))]
    #[ensures(raw@ == 12 ==> result == Ok(Action::Print))]
    #[ensures(raw@ == 13 ==> result == Ok(Action::Put))]
    #[ensures(raw@ == 14 ==> result == Ok(Action::Unhook))]
    #[ensures(raw@ == 15 ==> result == Ok(Action::BeginUtf8))]
    #[ensures(raw@ >= 16 ==> result == Err(raw))]
    // @creusot-end
    fn try_from(raw: u8) -> Result<Self, Self::Error> {
        ACTIONS.get(raw as usize).ok_or(raw).copied()
    }
}

const ACTIONS: [Action; 16] = [
    Action::Nop,
    Action::Clear,
    Action::Collect,
    Action::CsiDispatch,
    Action::EscDispatch,
    Action::Execute,
    Action::Hook,
    Action::Ignore,
    Action::OscEnd,
    Action::OscPut,
    Action::OscStart,
    Action::Param,
    Action::Print,
    Action::Put,
    Action::Unhook,
    Action::BeginUtf8,
];

/// Unpack a u8 into a State and Action
///
/// The implementation of this assumes that there are *precisely* 16 variants for both Action and
/// State. Furthermore, it assumes that the enums are tag-only; that is, there is no data in any
/// variant.
///
/// Bad things will happen if those invariants are violated.
#[inline(always)]
#[cfg_attr(creusot, creusot::no_translate)] // @publication
pub(crate) const fn unpack(delta: u8) -> (State, Action) {
    unsafe {
        (
            // State is stored in bottom 4 bits
            mem::transmute::<u8, State>(delta & 0x0f),
            // Action is stored in top 4 bits
            mem::transmute::<u8, Action>(delta >> 4),
        )
    }
}

#[inline(always)]
#[cfg(test)]
pub(crate) const fn pack(state: State, action: Action) -> u8 {
    ((action as u8) << 4) | state as u8
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn unpack_state_action() {
        match unpack(0xee) {
            (State::SosPmApcString, Action::Unhook) => (),
            _ => panic!("unpack failed"),
        }

        match unpack(0x0f) {
            (State::Utf8, Action::Nop) => (),
            _ => panic!("unpack failed"),
        }

        match unpack(0xff) {
            (State::Utf8, Action::BeginUtf8) => (),
            _ => panic!("unpack failed"),
        }
    }

    #[test]
    fn pack_state_action() {
        match unpack(0xee) {
            (State::SosPmApcString, Action::Unhook) => (),
            _ => panic!("unpack failed"),
        }

        match unpack(0x0f) {
            (State::Utf8, Action::Nop) => (),
            _ => panic!("unpack failed"),
        }

        match unpack(0xff) {
            (State::Utf8, Action::BeginUtf8) => (),
            _ => panic!("unpack failed"),
        }
    }
}
