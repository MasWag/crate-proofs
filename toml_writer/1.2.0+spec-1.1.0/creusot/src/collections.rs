//! Indexed writer-call models for the slice and inline-table loops in value.rs.
//!
//! Indices stand for the callbacks' input items in iteration order. Each
//! successful call adds its event to the trace. A rejected call ends the walk.

#[cfg(creusot)]
use creusot_std::prelude::{Int, Seq, invariant};
use creusot_std::prelude::{ensures, logic, proof_assert, snapshot};

#[cfg_attr(not(creusot), derive(Clone, Copy, Debug, PartialEq, Eq))]
pub enum CollectionEvent {
    OpenArray,
    CloseArray,
    OpenInlineTable,
    CloseInlineTable,
    Value(usize),
    Key(usize),
    ValueSeparator,
    KeyValueSeparator,
    Space,
}

#[cfg_attr(not(creusot), derive(Debug, Default))]
pub struct CollectionWriter {
    pub events: Vec<CollectionEvent>,
    /// Absolute trace length at which the next call fails.
    pub fail_at: Option<usize>,
}

impl CollectionWriter {
    #[ensures((^self).fail_at == self.fail_at)]
    #[ensures(result == (match self.fail_at { Some(at) => at@ != self.events@.len(), None => true }))]
    #[ensures(if result { (^self).events@ == self.events@.push_back(event) }
                else { (^self).events@ == self.events@ })]
    fn emit(&mut self, event: CollectionEvent) -> bool {
        if self.fail_at == Some(self.events.len()) {
            return false;
        }
        self.events.push(event);
        true
    }
}

#[logic]
fn write_slice_len(n: Int) -> Int {
    pearlite! { if n == 0 { 2 } else { 3 * n } }
}

#[logic]
fn write_slice_prefix(i: Int) -> Int {
    pearlite! { if i == 0 { 1 } else { 3 * i - 1 } }
}

#[logic]
fn write_slice_event(n: Int, p: Int, event: CollectionEvent) -> bool {
    pearlite! {
        if p == 0 {
            event == CollectionEvent::OpenArray
        } else if p == write_slice_len(n) - 1 {
            event == CollectionEvent::CloseArray
        } else if p < write_slice_prefix(1) {
            if p == 1 {
                match event {
                    CollectionEvent::Value(index) => index@ == 0,
                    _ => false,
                }
            } else {
                false
            }
        } else {
            let i = 1 + (p - write_slice_prefix(1)) / 3;
            let offset = (p - write_slice_prefix(1)) % 3;
            if offset == 0 {
                event == CollectionEvent::ValueSeparator
            } else if offset == 1 {
                event == CollectionEvent::Space
            } else if offset == 2 {
                match event {
                    CollectionEvent::Value(index) => index@ == i,
                    _ => false,
                }
            } else {
                false
            }
        }
    }
}

#[logic]
fn write_slice_trace(n: Int, prior: Seq<CollectionEvent>, after: Seq<CollectionEvent>) -> bool {
    pearlite! {
        prior.len() <= after.len()
        && (forall<p: Int> 0 <= p && p < prior.len() ==> after[p] == prior[p])
        && (forall<p: Int> 0 <= p && p < after.len() - prior.len()
            ==> write_slice_event(n, p, after[prior.len() + p]))
    }
}

#[ensures((^writer).fail_at == writer.fail_at)]
#[ensures(write_slice_trace(len@, writer.events@, (^writer).events@))]
#[ensures(match result {
    Ok(()) => (^writer).events@.len() == writer.events@.len() + write_slice_len(len@)
        && match writer.fail_at {
            Some(at) => at@ < writer.events@.len() || (^writer).events@.len() <= at@,
            None => true,
        },
    Err(()) => (^writer).events@.len() < writer.events@.len() + write_slice_len(len@)
        && match writer.fail_at {
            Some(at) => at@ == (^writer).events@.len(),
            None => false,
        },
})]
pub fn write_slice(len: usize, writer: &mut CollectionWriter) -> Result<(), ()> {
    let _prior = snapshot! { writer.events@ };
    let _fail_at = snapshot! { writer.fail_at };

    proof_assert! { write_slice_event(len@, 0, CollectionEvent::OpenArray) };
    if !writer.emit(CollectionEvent::OpenArray) {
        return Err(());
    }
    proof_assert! { write_slice_trace(len@, *_prior, writer.events@) };
    let mut i = 0;
    #[invariant(i@ <= len@)]
    #[invariant(writer.fail_at == *_fail_at)]
    #[invariant(match writer.fail_at {
        Some(at) => at@ < _prior.len() || writer.events@.len() <= at@,
        None => true,
    })]
    #[invariant(writer.events@.len() == _prior.len() + write_slice_prefix(i@))]
    #[invariant(write_slice_trace(len@, *_prior, writer.events@))]
    while i < len {
        if i == 0 {
            proof_assert! { write_slice_event(len@, write_slice_prefix(i@), CollectionEvent::Value(i)) };
            if !writer.emit(CollectionEvent::Value(i)) {
                return Err(());
            }
            proof_assert! { write_slice_trace(len@, *_prior, writer.events@) };
        } else {
            proof_assert! { write_slice_event(len@, write_slice_prefix(i@), CollectionEvent::ValueSeparator) };
            if !writer.emit(CollectionEvent::ValueSeparator) {
                return Err(());
            }
            proof_assert! { write_slice_trace(len@, *_prior, writer.events@) };
            proof_assert! { write_slice_event(len@, write_slice_prefix(i@) + 1, CollectionEvent::Space) };
            if !writer.emit(CollectionEvent::Space) {
                return Err(());
            }
            proof_assert! { write_slice_trace(len@, *_prior, writer.events@) };
            proof_assert! { write_slice_event(len@, write_slice_prefix(i@) + 2, CollectionEvent::Value(i)) };
            if !writer.emit(CollectionEvent::Value(i)) {
                return Err(());
            }
            proof_assert! { write_slice_trace(len@, *_prior, writer.events@) };
        }
        i += 1;
    }
    proof_assert! { write_slice_event(len@, write_slice_len(len@) - 1, CollectionEvent::CloseArray) };
    if !writer.emit(CollectionEvent::CloseArray) {
        return Err(());
    }
    proof_assert! { write_slice_trace(len@, *_prior, writer.events@) };
    Ok(())
}

#[logic]
fn write_inline_table_len(n: Int) -> Int {
    pearlite! { if n == 0 { 2 } else { 7 * n + 2 } }
}

#[logic]
fn write_inline_table_prefix(i: Int) -> Int {
    pearlite! { if i == 0 { 1 } else { 7 * i } }
}

#[logic]
fn write_inline_table_event(n: Int, p: Int, event: CollectionEvent) -> bool {
    pearlite! {
        if p == 0 {
            event == CollectionEvent::OpenInlineTable
        } else if p == write_inline_table_len(n) - 1 {
            event == CollectionEvent::CloseInlineTable
        } else if p == write_inline_table_len(n) - 2 {
            event == CollectionEvent::Space
        } else if p < write_inline_table_prefix(1) {
            if p == 1 {
                event == CollectionEvent::Space
            } else if p == 2 {
                match event {
                    CollectionEvent::Key(index) => index@ == 0,
                    _ => false,
                }
            } else if p == 3 {
                event == CollectionEvent::Space
            } else if p == 4 {
                event == CollectionEvent::KeyValueSeparator
            } else if p == 5 {
                event == CollectionEvent::Space
            } else if p == 6 {
                match event {
                    CollectionEvent::Value(index) => index@ == 0,
                    _ => false,
                }
            } else {
                false
            }
        } else {
            let i = 1 + (p - write_inline_table_prefix(1)) / 7;
            let offset = (p - write_inline_table_prefix(1)) % 7;
            if offset == 0 {
                event == CollectionEvent::ValueSeparator
            } else if offset == 1 {
                event == CollectionEvent::Space
            } else if offset == 2 {
                match event {
                    CollectionEvent::Key(index) => index@ == i,
                    _ => false,
                }
            } else if offset == 3 {
                event == CollectionEvent::Space
            } else if offset == 4 {
                event == CollectionEvent::KeyValueSeparator
            } else if offset == 5 {
                event == CollectionEvent::Space
            } else if offset == 6 {
                match event {
                    CollectionEvent::Value(index) => index@ == i,
                    _ => false,
                }
            } else {
                false
            }
        }
    }
}

#[logic]
fn write_inline_table_trace(
    n: Int,
    prior: Seq<CollectionEvent>,
    after: Seq<CollectionEvent>,
) -> bool {
    pearlite! {
        prior.len() <= after.len()
        && (forall<p: Int> 0 <= p && p < prior.len() ==> after[p] == prior[p])
        && (forall<p: Int> 0 <= p && p < after.len() - prior.len()
            ==> write_inline_table_event(n, p, after[prior.len() + p]))
    }
}

#[ensures((^writer).fail_at == writer.fail_at)]
#[ensures(write_inline_table_trace(len@, writer.events@, (^writer).events@))]
#[ensures(match result {
    Ok(()) => (^writer).events@.len() == writer.events@.len() + write_inline_table_len(len@)
        && match writer.fail_at {
            Some(at) => at@ < writer.events@.len() || (^writer).events@.len() <= at@,
            None => true,
        },
    Err(()) => (^writer).events@.len() < writer.events@.len() + write_inline_table_len(len@)
        && match writer.fail_at {
            Some(at) => at@ == (^writer).events@.len(),
            None => false,
        },
})]
pub fn write_inline_table(len: usize, writer: &mut CollectionWriter) -> Result<(), ()> {
    let _prior = snapshot! { writer.events@ };
    let _fail_at = snapshot! { writer.fail_at };

    proof_assert! { write_inline_table_event(len@, 0, CollectionEvent::OpenInlineTable) };
    if !writer.emit(CollectionEvent::OpenInlineTable) {
        return Err(());
    }
    proof_assert! { write_inline_table_trace(len@, *_prior, writer.events@) };
    let mut i = 0;
    #[invariant(i@ <= len@)]
    #[invariant(writer.fail_at == *_fail_at)]
    #[invariant(match writer.fail_at {
        Some(at) => at@ < _prior.len() || writer.events@.len() <= at@,
        None => true,
    })]
    #[invariant(writer.events@.len() == _prior.len() + write_inline_table_prefix(i@))]
    #[invariant(write_inline_table_trace(len@, *_prior, writer.events@))]
    while i < len {
        if i == 0 {
            proof_assert! { write_inline_table_event(len@, write_inline_table_prefix(i@), CollectionEvent::Space) };
            if !writer.emit(CollectionEvent::Space) {
                return Err(());
            }
            proof_assert! { write_inline_table_trace(len@, *_prior, writer.events@) };
            proof_assert! { write_inline_table_event(len@, write_inline_table_prefix(i@) + 1, CollectionEvent::Key(i)) };
            if !writer.emit(CollectionEvent::Key(i)) {
                return Err(());
            }
            proof_assert! { write_inline_table_trace(len@, *_prior, writer.events@) };
            proof_assert! { write_inline_table_event(len@, write_inline_table_prefix(i@) + 2, CollectionEvent::Space) };
            if !writer.emit(CollectionEvent::Space) {
                return Err(());
            }
            proof_assert! { write_inline_table_trace(len@, *_prior, writer.events@) };
            proof_assert! { write_inline_table_event(len@, write_inline_table_prefix(i@) + 3, CollectionEvent::KeyValueSeparator) };
            if !writer.emit(CollectionEvent::KeyValueSeparator) {
                return Err(());
            }
            proof_assert! { write_inline_table_trace(len@, *_prior, writer.events@) };
            proof_assert! { write_inline_table_event(len@, write_inline_table_prefix(i@) + 4, CollectionEvent::Space) };
            if !writer.emit(CollectionEvent::Space) {
                return Err(());
            }
            proof_assert! { write_inline_table_trace(len@, *_prior, writer.events@) };
            proof_assert! { write_inline_table_event(len@, write_inline_table_prefix(i@) + 5, CollectionEvent::Value(i)) };
            if !writer.emit(CollectionEvent::Value(i)) {
                return Err(());
            }
            proof_assert! { write_inline_table_trace(len@, *_prior, writer.events@) };
        } else {
            proof_assert! { write_inline_table_event(len@, write_inline_table_prefix(i@), CollectionEvent::ValueSeparator) };
            if !writer.emit(CollectionEvent::ValueSeparator) {
                return Err(());
            }
            proof_assert! { write_inline_table_trace(len@, *_prior, writer.events@) };
            proof_assert! { write_inline_table_event(len@, write_inline_table_prefix(i@) + 1, CollectionEvent::Space) };
            if !writer.emit(CollectionEvent::Space) {
                return Err(());
            }
            proof_assert! { write_inline_table_trace(len@, *_prior, writer.events@) };
            proof_assert! { write_inline_table_event(len@, write_inline_table_prefix(i@) + 2, CollectionEvent::Key(i)) };
            if !writer.emit(CollectionEvent::Key(i)) {
                return Err(());
            }
            proof_assert! { write_inline_table_trace(len@, *_prior, writer.events@) };
            proof_assert! { write_inline_table_event(len@, write_inline_table_prefix(i@) + 3, CollectionEvent::Space) };
            if !writer.emit(CollectionEvent::Space) {
                return Err(());
            }
            proof_assert! { write_inline_table_trace(len@, *_prior, writer.events@) };
            proof_assert! { write_inline_table_event(len@, write_inline_table_prefix(i@) + 4, CollectionEvent::KeyValueSeparator) };
            if !writer.emit(CollectionEvent::KeyValueSeparator) {
                return Err(());
            }
            proof_assert! { write_inline_table_trace(len@, *_prior, writer.events@) };
            proof_assert! { write_inline_table_event(len@, write_inline_table_prefix(i@) + 5, CollectionEvent::Space) };
            if !writer.emit(CollectionEvent::Space) {
                return Err(());
            }
            proof_assert! { write_inline_table_trace(len@, *_prior, writer.events@) };
            proof_assert! { write_inline_table_event(len@, write_inline_table_prefix(i@) + 6, CollectionEvent::Value(i)) };
            if !writer.emit(CollectionEvent::Value(i)) {
                return Err(());
            }
            proof_assert! { write_inline_table_trace(len@, *_prior, writer.events@) };
        }
        i += 1;
    }
    if len != 0 {
        proof_assert! { write_inline_table_event(len@, write_inline_table_len(len@) - 2, CollectionEvent::Space) };
        if !writer.emit(CollectionEvent::Space) {
            return Err(());
        }
        proof_assert! { write_inline_table_trace(len@, *_prior, writer.events@) };
    }
    proof_assert! { write_inline_table_event(len@, write_inline_table_len(len@) - 1, CollectionEvent::CloseInlineTable) };
    if !writer.emit(CollectionEvent::CloseInlineTable) {
        return Err(());
    }
    proof_assert! { write_inline_table_trace(len@, *_prior, writer.events@) };
    Ok(())
}
