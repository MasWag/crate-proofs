use creusot_std::prelude::*;
use core::mem::{self, MaybeUninit};

#[derive(core::clone::Clone, Copy)]
#[repr(u8)]
pub enum S { A = 0, B = 1 }

#[requires(d@ < 2)]
#[ensures(d@ == 0 ==> result == S::A)]
pub fn unp(d: u8) -> S {
    unsafe { mem::transmute::<u8, S>(d) }
}

pub trait Sink { fn osc(&mut self, params: &[&[u8]]); }

#[requires(n@ <= 4 && raw@.len() >= 1)]
pub fn dispatch<K: Sink>(raw: &[u8], n: usize, k: &mut K) {
    let mut slices: [MaybeUninit<&[u8]>; 4] = unsafe { MaybeUninit::uninit().assume_init() };
    for (_i, slice) in slices.iter_mut().enumerate().take(n) {
        *slice = MaybeUninit::new(&raw[0..1]);
    }
    unsafe {
        let params = &slices[..n] as *const [MaybeUninit<&[u8]>] as *const [&[u8]];
        k.osc(&*params);
    }
}
