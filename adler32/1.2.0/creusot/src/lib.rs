#![forbid(unsafe_code)]

// Verification adaptation of adler32 1.2.0 for reader-sized buffers.
/* zlib.h -- interface of the 'zlib' general purpose compression library
  version 1.2.8, April 28th, 2013

  Copyright (C) 1995-2013 Jean-loup Gailly and Mark Adler

  This software is provided 'as-is', without any express or implied
  warranty.  In no event will the authors be held liable for any damages
  arising from the use of this software.

  Permission is granted to anyone to use this software for any purpose,
  including commercial applications, and to alter it and redistribute it
  freely, subject to the following restrictions:

  1. The origin of this software must not be misrepresented; you must not
     claim that you wrote the original software. If you use this software
     in a product, an acknowledgment in the product documentation would be
     appreciated but is not required.
  2. Altered source versions must be plainly marked as such, and must not be
     misrepresented as being the original software.
  3. This notice may not be removed or altered from any source distribution.

  Jean-loup Gailly        Mark Adler
  jloup@gzip.org          madler@alumni.caltech.edu

*/

use creusot_std::prelude::*;
use std::io::{self, Read};

mod arithmetic;
mod reader;
#[cfg(creusot)]
pub mod stream;
use arithmetic::pack;
#[cfg(creusot)]
use arithmetic::mod_add;
pub use reader::ReaderModel;
#[cfg(creusot)]
use reader::remaining;

const BASE: u32 = 65521;
const NMAX: usize = 5552;

#[cfg(creusot)]
type Event = io::Result<Seq<u8>>;

#[logic(open)]
pub fn step(a: Int, b: Int, byte: u8) -> (Int, Int) {
    pearlite! {
        let next_a = (a + byte@) % 65521;
        (next_a, (b + next_a) % 65521)
    }
}

#[logic(open)]
#[variant(i)]
pub fn prefix(a: Int, b: Int, bytes: Seq<u8>, i: Int) -> (Int, Int) {
    if i <= 0 {
        (a, b)
    } else {
        let (previous_a, previous_b) = prefix(a, b, bytes, i - 1);
        step(previous_a, previous_b, bytes[i - 1])
    }
}

#[logic(open)]
pub fn packed(a: Int, b: Int) -> Int {
    b * 65536 + a
}

#[logic(open)]
#[variant(events.len())]
#[cfg(creusot)]
pub fn outcome(a: Int, b: Int, events: Seq<Event>) -> Result<Int, io::Error> {
    if events.len() <= 0 {
        Ok(packed(a, b))
    } else {
        match events[0] {
            Err(error) => Err(error),
            Ok(bytes) => {
                if bytes.len() <= 0 {
                    Ok(packed(a, b))
                } else {
                    let (next_a, next_b) = prefix(a, b, bytes, bytes.len());
                    outcome(next_a, next_b, events.subsequence(1, events.len()))
                }
            }
        }
    }
}

#[logic(open)]
#[variant(events.len())]
#[cfg(creusot)]
pub fn complete(events: Seq<Event>) -> bool {
    if events.len() <= 0 {
        false
    } else {
        match events[0] {
            Err(_) => events.len() == 1,
            Ok(bytes) => {
                if bytes.len() == 0 {
                    events.len() == 1
                } else {
                    0 < bytes.len() && bytes.len() <= 5552
                        && complete(events.subsequence(1, events.len()))
                }
            }
        }
    }
}

#[logic(open)]
pub fn bound_a(i: Int) -> Int {
    65520 + 255 * i
}

#[logic(open)]
pub fn twice_bound_b(i: Int) -> Int {
    131040 * (i + 1) + 255 * i * (i + 1)
}

#[logic]
#[requires(0 <= i && i < 5552)]
#[ensures(twice_bound_b(i + 1) == twice_bound_b(i) + 2 * bound_a(i + 1))]
#[ensures(twice_bound_b(i + 1) <= 2 * 4294967295)]
fn advance_bound(i: Int) {
    proof_assert!(twice_bound_b(5552) - twice_bound_b(i + 1)
        == (5552 - (i + 1)) * (131040 + 255 * (5552 + i + 2)));
    proof_assert!(twice_bound_b(i + 1) <= twice_bound_b(5552));
}

#[cfg(not(creusot))]
struct Context;

#[cfg(creusot)]
pub struct Context {
    pub bytes: Seq<u8>,
    pub start_a: Int,
    pub start_b: Int,
    pub pos: Int,
}

#[logic(open)]
#[cfg(creusot)]
pub fn at(context: Context, offset: Int) -> Context {
    Context { pos: context.pos + offset, ..context }
}

#[logic(open)]
#[cfg(creusot)]
pub fn state(a: u32, b: u32, context: Context) -> bool {
    pearlite! {
        a@ <= bound_a(context.pos) && 2 * b@ <= twice_bound_b(context.pos)
            && (a@ % 65521, b@ % 65521)
                == prefix(context.start_a, context.start_b, context.bytes, context.pos)
    }
}

#[logic(open)]
#[cfg(creusot)]
pub fn covers(context: Context, buf: Seq<u8>, n: Int) -> bool {
    0 <= context.pos && context.pos + n <= context.bytes.len()
        && context.pos + n <= 5552 && n == buf.len()
        && buf == context.bytes.subsequence(context.pos, context.pos + n)
}

#[logic]
#[cfg(creusot)]
#[requires(covers(context, buf, n))]
#[requires(0 <= lo && lo <= hi && hi <= n)]
#[ensures(covers(at(context, lo), buf.subsequence(lo, hi), hi - lo))]
fn cover_part(context: Context, buf: Seq<u8>, n: Int, lo: Int, hi: Int) {
    let actual = buf.subsequence(lo, hi);
    let expected = context.bytes.subsequence(context.pos + lo, context.pos + hi);
    proof_assert!(forall<i> 0 <= i && i < hi - lo ==>
        actual[i] == buf[lo + i]);
    proof_assert!(forall<i> 0 <= i && i < hi - lo ==>
        expected[i] == context.bytes[context.pos + lo + i]);
    proof_assert!(forall<i> 0 <= i && i < hi - lo ==>
        buf[lo + i] == context.bytes[context.pos + lo + i]);
    proof_assert!(actual.ext_eq(expected));
}

#[inline(always)]
#[check(terminates)]
#[requires(covers(*context, buf@, 1))]
#[requires(state(*adler, *sum2, *context))]
#[ensures(state(^adler, ^sum2, at(*context, 1)))]
fn do1(adler: &mut u32, sum2: &mut u32, buf: &[u8], context: Snapshot<Context>) {
    let old_a = snapshot!((*adler)@);
    let old_b = snapshot!((*sum2)@);
    let byte = buf[0];
    proof_assert!(byte == context.bytes[context.pos]);
    proof_assert!(advance_bound(context.pos) == ());
    *adler += u32::from(byte);
    *sum2 += *adler;
    proof_assert!(mod_add(*old_a, byte@) == ());
    proof_assert!(mod_add(*old_b, (*adler)@) == ());
}

#[inline(always)]
#[check(terminates)]
#[requires(covers(*context, buf@, 2))]
#[requires(state(*adler, *sum2, *context))]
#[ensures(state(^adler, ^sum2, at(*context, 2)))]
fn do2(adler: &mut u32, sum2: &mut u32, buf: &[u8], context: Snapshot<Context>) {
    let first = &buf[0..1];
    let second = &buf[1..2];
    proof_assert!(first@ == buf@.subsequence(0, 1));
    proof_assert!(cover_part(*context, buf@, 2, 0, 1) == ());
    proof_assert!(covers(*context, first@, 1));
    do1(adler, sum2, first, context);
    proof_assert!(second@ == buf@.subsequence(1, 2));
    proof_assert!(cover_part(*context, buf@, 2, 1, 2) == ());
    proof_assert!(covers(at(*context, 1), second@, 1));
    do1(adler, sum2, second, snapshot!(at(*context, 1)));
    proof_assert!(at(at(*context, 1), 1) == at(*context, 2));
}

#[inline(always)]
#[check(terminates)]
#[requires(covers(*context, buf@, 4))]
#[requires(state(*adler, *sum2, *context))]
#[ensures(state(^adler, ^sum2, at(*context, 4)))]
fn do4(adler: &mut u32, sum2: &mut u32, buf: &[u8], context: Snapshot<Context>) {
    let first = &buf[0..2];
    let second = &buf[2..4];
    proof_assert!(first@ == buf@.subsequence(0, 2));
    proof_assert!(cover_part(*context, buf@, 4, 0, 2) == ());
    proof_assert!(covers(*context, first@, 2));
    do2(adler, sum2, first, context);
    proof_assert!(second@ == buf@.subsequence(2, 4));
    proof_assert!(cover_part(*context, buf@, 4, 2, 4) == ());
    proof_assert!(covers(at(*context, 2), second@, 2));
    do2(adler, sum2, second, snapshot!(at(*context, 2)));
    proof_assert!(at(at(*context, 2), 2) == at(*context, 4));
}

#[inline(always)]
#[check(terminates)]
#[requires(covers(*context, buf@, 8))]
#[requires(state(*adler, *sum2, *context))]
#[ensures(state(^adler, ^sum2, at(*context, 8)))]
fn do8(adler: &mut u32, sum2: &mut u32, buf: &[u8], context: Snapshot<Context>) {
    let first = &buf[0..4];
    let second = &buf[4..8];
    proof_assert!(first@ == buf@.subsequence(0, 4));
    proof_assert!(cover_part(*context, buf@, 8, 0, 4) == ());
    proof_assert!(covers(*context, first@, 4));
    do4(adler, sum2, first, context);
    proof_assert!(second@ == buf@.subsequence(4, 8));
    proof_assert!(cover_part(*context, buf@, 8, 4, 8) == ());
    proof_assert!(covers(at(*context, 4), second@, 4));
    do4(adler, sum2, second, snapshot!(at(*context, 4)));
    proof_assert!(at(at(*context, 4), 4) == at(*context, 8));
}

#[inline(always)]
#[check(terminates)]
#[requires(covers(*context, buf@, 16))]
#[requires(state(*adler, *sum2, *context))]
#[ensures(state(^adler, ^sum2, at(*context, 16)))]
fn do16(adler: &mut u32, sum2: &mut u32, buf: &[u8], context: Snapshot<Context>) {
    let first = &buf[0..8];
    let second = &buf[8..16];
    proof_assert!(first@ == buf@.subsequence(0, 8));
    proof_assert!(cover_part(*context, buf@, 16, 0, 8) == ());
    proof_assert!(covers(*context, first@, 8));
    do8(adler, sum2, first, context);
    proof_assert!(second@ == buf@.subsequence(8, 16));
    proof_assert!(cover_part(*context, buf@, 16, 8, 16) == ());
    proof_assert!(covers(at(*context, 8), second@, 8));
    do8(adler, sum2, second, snapshot!(at(*context, 8)));
    proof_assert!(at(at(*context, 8), 8) == at(*context, 16));
}

struct RollingAdler32 {
    a: u32,
    b: u32,
}

impl RollingAdler32 {
    #[check(terminates)]
    #[ensures(result.a@ == 1 && result.b@ == 0)]
    fn new() -> Self {
        Self { a: 1, b: 0 }
    }

    #[check(terminates)]
    #[requires(self.a@ < 65521 && self.b@ < 65521)]
    #[ensures((^self).a@ < 65521 && (^self).b@ < 65521)]
    #[ensures(((^self).a@, (^self).b@) == step(self.a@, self.b@, byte))]
    fn update(&mut self, byte: u8) {
        let byte = u32::from(byte);
        self.a = (self.a + byte) % BASE;
        self.b = (self.b + self.a) % BASE;
    }

    #[check(terminates)]
    #[requires(self.a@ < 65521 && self.b@ < 65521)]
    #[requires(buffer@.len() <= 5552)]
    #[ensures((^self).a@ < 65521 && (^self).b@ < 65521)]
    #[ensures(((^self).a@, (^self).b@)
        == prefix(self.a@, self.b@, buffer@, buffer@.len()))]
    fn update_buffer(&mut self, buffer: &[u8]) {
        let initial = snapshot!(Context {
            bytes: buffer@, start_a: self.a@, start_b: self.b@, pos: 0,
        });
        let len = buffer.len();
        if len == 1 {
            self.update(buffer[0]);
            return;
        }

        if len < 16 {
            let mut pos = 0;
            #[invariant(pos@ <= len@)]
            #[invariant(state(self.a, self.b, at(*initial, pos@)))]
            #[variant(len@ - pos@)]
            while pos < len {
                let chunk = &buffer[pos..pos + 1];
                proof_assert!(chunk@ == buffer@.subsequence(pos@, pos@ + 1));
                proof_assert!(covers(at(*initial, pos@), chunk@, 1));
                do1(&mut self.a, &mut self.b, chunk, snapshot!(at(*initial, pos@)));
                pos += 1;
            }
            if self.a >= BASE {
                self.a -= BASE;
            }
            self.b %= BASE;
            return;
        }

        let mut pos = 0;

        #[invariant(pos@ == 0 || (pos@ == len@ && len@ == 5552))]
        #[invariant(self.a@ < 65521 && self.b@ < 65521)]
        #[invariant(state(self.a, self.b, at(*initial, pos@)))]
        #[variant(len@ - pos@)]
        while pos + NMAX <= len {
            let end = pos + NMAX;
            #[invariant(pos@ <= end@ && pos@ % 16 == 0)]
            #[invariant(state(self.a, self.b, at(*initial, pos@)))]
            #[variant(end@ - pos@)]
            while pos < end {
                let chunk = &buffer[pos..pos + 16];
                proof_assert!(chunk@ == buffer@.subsequence(pos@, pos@ + 16));
                proof_assert!(covers(at(*initial, pos@), chunk@, 16));
                do16(&mut self.a, &mut self.b, chunk, snapshot!(at(*initial, pos@)));
                pos += 16;
            }
            self.a %= BASE;
            self.b %= BASE;
        }

        if pos < len {
            #[invariant(pos@ <= len@)]
            #[invariant(state(self.a, self.b, at(*initial, pos@)))]
            #[variant(len@ - pos@)]
            while len - pos >= 16 {
                let chunk = &buffer[pos..pos + 16];
                proof_assert!(chunk@ == buffer@.subsequence(pos@, pos@ + 16));
                proof_assert!(covers(at(*initial, pos@), chunk@, 16));
                do16(&mut self.a, &mut self.b, chunk, snapshot!(at(*initial, pos@)));
                pos += 16;
            }
            #[invariant(pos@ <= len@)]
            #[invariant(state(self.a, self.b, at(*initial, pos@)))]
            #[variant(len@ - pos@)]
            while len - pos > 0 {
                let chunk = &buffer[pos..pos + 1];
                proof_assert!(chunk@ == buffer@.subsequence(pos@, pos@ + 1));
                proof_assert!(covers(at(*initial, pos@), chunk@, 1));
                do1(&mut self.a, &mut self.b, chunk, snapshot!(at(*initial, pos@)));
                pos += 1;
            }
            self.a %= BASE;
            self.b %= BASE;
        }
    }
}

#[requires(complete(remaining(&reader)))]
#[ensures(match result {
    Ok(checksum) => {
        let bytes = stream::bytes(remaining(&reader));
        let (a, b) = prefix(1, 0, bytes, bytes.len());
        outcome(1, 0, remaining(&reader)) == Ok(checksum@) && checksum@ == packed(a, b)
    },
    Err(error) => outcome(1, 0, remaining(&reader)) == Err(error),
})]
pub fn adler32<R: Read + ReaderModel>(mut reader: R) -> io::Result<u32> {
    let initial = snapshot!(remaining(&reader));
    let mut hash = RollingAdler32::new();
    let mut buffer = [0u8; NMAX];
    let mut calls = snapshot!(0);
    #[invariant(hash.a@ < 65521 && hash.b@ < 65521)]
    #[invariant(complete(remaining(&reader)))]
    #[invariant(*calls + remaining(&reader).len() == initial.len())]
    #[variant(remaining(&reader).len())]
    #[invariant(outcome(hash.a@, hash.b@, remaining(&reader)) == outcome(1, 0, *initial))]
    loop {
        let before = snapshot!(remaining(&reader));
        calls = snapshot!(*calls + 1);
        let read = match reader.read(&mut buffer) {
            Ok(read) => read,
            Err(error) => {
                proof_assert!(*calls == initial.len());
                return Err(error);
            }
        };
        if read == 0 {
            proof_assert!(*calls == initial.len());
            let checksum = pack(hash.a, hash.b);
            proof_assert!(stream::success(1, 0, *initial, checksum@) == ());
            return Ok(checksum);
        }
        let all: &[u8] = &buffer;
        let bytes = &all[..read];
        proof_assert!(before[0] == Ok(bytes@));
        hash.update_buffer(bytes);
    }
}
