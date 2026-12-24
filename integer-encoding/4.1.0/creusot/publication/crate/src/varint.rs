#[cfg(creusot)] // proof
use crate::spec::*; // proof
#[cfg(creusot)] // proof
use creusot_std::{ // proof
    logic::ops::NthBitLogic, // proof
    prelude::{bitwise_proof, check, ensures, proof_assert, snapshot, variant}, // proof
}; // proof
use std::mem::size_of;

/// Most-significant byte, == 0x80
pub const MSB: u8 = 0b1000_0000;
/// All bits except for the most significant. Can be used as bitmask to drop the most-significant
/// bit using `&` (binary-and).
const DROP_MSB: u8 = 0b0111_1111;

/// How many bytes an integer uses when being encoded as a `VarInt`.
#[inline]
#[cfg_attr(creusot, creusot::no_translate)] // proof
fn required_encoded_space_unsigned(mut v: u64) -> usize {
    if v == 0 {
        return 1;
    }

    let mut logcounter = 0;
    while v > 0 {
        logcounter += 1;
        v >>= 7;
    }
    logcounter
}

/// How many bytes an integer uses when being encoded as a [`VarInt`].
#[inline]
#[cfg_attr(creusot, creusot::no_translate)] // proof
fn required_encoded_space_signed(v: i64) -> usize {
    required_encoded_space_unsigned(zigzag_encode(v))
}

/// Varint (variable length integer) encoding, as described in
/// <https://developers.google.com/protocol-buffers/docs/encoding>.
///
/// Uses zigzag encoding (also described there) for signed integer representation.
pub trait VarInt: Sized + Copy {
    /// Returns the number of bytes this number needs in its encoded form. Note: This varies
    /// depending on the actual number you want to encode.
    fn required_space(self) -> usize;
    /// Decode a value from the slice. Returns the value and the number of bytes read from the
    /// slice (can be used to read several consecutive values from a big slice)
    /// return None if all bytes has MSB set.
    fn decode_var(src: &[u8]) -> Option<(Self, usize)>;
    /// Encode a value into the slice. The slice must be at least `required_space()` bytes long.
    /// The number of bytes taken by the encoded integer is returned.
    fn encode_var(self, src: &mut [u8]) -> usize;

    /// Helper: Encode a value and return the encoded form as Vec. The Vec must be at least
    /// `required_space()` bytes long.
    #[cfg_attr(creusot, creusot::no_translate)] // proof
    fn encode_var_vec(self) -> Vec<u8> {
        let mut v = vec![0; self.required_space()];
        self.encode_var(&mut v);
        v
    }
}

#[inline]
#[cfg_attr(creusot, creusot::no_translate)] // proof
fn zigzag_encode(from: i64) -> u64 {
    ((from << 1) ^ (from >> 63)) as u64
}

// see: http://stackoverflow.com/a/2211086/56332
// casting required because operations like unary negation
// cannot be performed on unsigned integers
#[inline]
#[cfg_attr(creusot, check(terminates))] // proof
#[cfg_attr(creusot, bitwise_proof)] // proof
#[cfg_attr(creusot, ensures(result == (if from.nth_bit(0) { !(from >> 1usize) } else { from >> 1usize }) as i64))] // proof
fn zigzag_decode(from: u64) -> i64 {
    ((from >> 1) ^ (-((from & 1) as i64)) as u64) as i64
}

pub(crate) trait VarIntMaxSize {
    fn varint_max_size() -> usize;
}

impl<VI: VarInt> VarIntMaxSize for VI {
    #[cfg_attr(creusot, creusot::no_translate)] // proof
    fn varint_max_size() -> usize {
        (size_of::<VI>() * 8 + 7) / 7
    }
}

        impl VarInt for usize {
            #[cfg_attr(creusot, creusot::no_translate)] // proof
            fn required_space(self) -> usize {
                required_encoded_space_unsigned(self as u64)
            }

            #[cfg_attr(creusot, ensures(exists<raw:Option<(u64,usize)>> decoded(src@,raw) && match raw { // proof
                None => result == None, // proof
                Some((x,n)) => match result { // proof
                    Some((y,m)) => x@ == y@ && m == n, // proof
                    None => x@ < <usize>::MIN@ || <usize>::MAX@ < x@ // proof
                } // proof
            }))] // proof
            fn decode_var(src: &[u8]) -> Option<(Self, usize)> {
                let (n, s) = u64::decode_var(src)?;
                Some((<Self as std::convert::TryFrom<u64>>::try_from(n).ok()?, s))
            }

            #[cfg_attr(creusot, creusot::no_translate)] // proof
            fn encode_var(self, dst: &mut [u8]) -> usize {
                (self as u64).encode_var(dst)
            }
        }
        impl VarInt for u32 {
            #[cfg_attr(creusot, creusot::no_translate)] // proof
            fn required_space(self) -> usize {
                required_encoded_space_unsigned(self as u64)
            }

            #[cfg_attr(creusot, ensures(exists<raw:Option<(u64,usize)>> decoded(src@,raw) && match raw { // proof
                None => result == None, // proof
                Some((x,n)) => match result { // proof
                    Some((y,m)) => x@ == y@ && m == n, // proof
                    None => x@ < <u32>::MIN@ || <u32>::MAX@ < x@ // proof
                } // proof
            }))] // proof
            fn decode_var(src: &[u8]) -> Option<(Self, usize)> {
                let (n, s) = u64::decode_var(src)?;
                Some((<Self as std::convert::TryFrom<u64>>::try_from(n).ok()?, s))
            }

            #[cfg_attr(creusot, creusot::no_translate)] // proof
            fn encode_var(self, dst: &mut [u8]) -> usize {
                (self as u64).encode_var(dst)
            }
        }
        impl VarInt for u16 {
            #[cfg_attr(creusot, creusot::no_translate)] // proof
            fn required_space(self) -> usize {
                required_encoded_space_unsigned(self as u64)
            }

            #[cfg_attr(creusot, ensures(exists<raw:Option<(u64,usize)>> decoded(src@,raw) && match raw { // proof
                None => result == None, // proof
                Some((x,n)) => match result { // proof
                    Some((y,m)) => x@ == y@ && m == n, // proof
                    None => x@ < <u16>::MIN@ || <u16>::MAX@ < x@ // proof
                } // proof
            }))] // proof
            fn decode_var(src: &[u8]) -> Option<(Self, usize)> {
                let (n, s) = u64::decode_var(src)?;
                Some((<Self as std::convert::TryFrom<u64>>::try_from(n).ok()?, s))
            }

            #[cfg_attr(creusot, creusot::no_translate)] // proof
            fn encode_var(self, dst: &mut [u8]) -> usize {
                (self as u64).encode_var(dst)
            }
        }
        impl VarInt for u8 {
            #[cfg_attr(creusot, creusot::no_translate)] // proof
            fn required_space(self) -> usize {
                required_encoded_space_unsigned(self as u64)
            }

            #[cfg_attr(creusot, ensures(exists<raw:Option<(u64,usize)>> decoded(src@,raw) && match raw { // proof
                None => result == None, // proof
                Some((x,n)) => match result { // proof
                    Some((y,m)) => x@ == y@ && m == n, // proof
                    None => x@ < <u8>::MIN@ || <u8>::MAX@ < x@ // proof
                } // proof
            }))] // proof
            fn decode_var(src: &[u8]) -> Option<(Self, usize)> {
                let (n, s) = u64::decode_var(src)?;
                Some((<Self as std::convert::TryFrom<u64>>::try_from(n).ok()?, s))
            }

            #[cfg_attr(creusot, creusot::no_translate)] // proof
            fn encode_var(self, dst: &mut [u8]) -> usize {
                (self as u64).encode_var(dst)
            }
        }

        impl VarInt for isize {
            #[cfg_attr(creusot, creusot::no_translate)] // proof
            fn required_space(self) -> usize {
                required_encoded_space_signed(self as i64)
            }

            #[cfg_attr(creusot, ensures(exists<raw:Option<(i64,usize)>> signed(src@,raw) && match raw { // proof
                None => result == None, // proof
                Some((x,n)) => match result { // proof
                    Some((y,m)) => x@ == y@ && m == n, // proof
                    None => x@ < <isize>::MIN@ || <isize>::MAX@ < x@ // proof
                } // proof
            }))] // proof
            fn decode_var(src: &[u8]) -> Option<(Self, usize)> {
                let (n, s) = i64::decode_var(src)?;
                Some((<Self as std::convert::TryFrom<i64>>::try_from(n).ok()?, s))
            }

            #[cfg_attr(creusot, creusot::no_translate)] // proof
            fn encode_var(self, dst: &mut [u8]) -> usize {
                (self as i64).encode_var(dst)
            }
        }
        impl VarInt for i32 {
            #[cfg_attr(creusot, creusot::no_translate)] // proof
            fn required_space(self) -> usize {
                required_encoded_space_signed(self as i64)
            }

            #[cfg_attr(creusot, ensures(exists<raw:Option<(i64,usize)>> signed(src@,raw) && match raw { // proof
                None => result == None, // proof
                Some((x,n)) => match result { // proof
                    Some((y,m)) => x@ == y@ && m == n, // proof
                    None => x@ < <i32>::MIN@ || <i32>::MAX@ < x@ // proof
                } // proof
            }))] // proof
            fn decode_var(src: &[u8]) -> Option<(Self, usize)> {
                let (n, s) = i64::decode_var(src)?;
                Some((<Self as std::convert::TryFrom<i64>>::try_from(n).ok()?, s))
            }

            #[cfg_attr(creusot, creusot::no_translate)] // proof
            fn encode_var(self, dst: &mut [u8]) -> usize {
                (self as i64).encode_var(dst)
            }
        }
        impl VarInt for i16 {
            #[cfg_attr(creusot, creusot::no_translate)] // proof
            fn required_space(self) -> usize {
                required_encoded_space_signed(self as i64)
            }

            #[cfg_attr(creusot, ensures(exists<raw:Option<(i64,usize)>> signed(src@,raw) && match raw { // proof
                None => result == None, // proof
                Some((x,n)) => match result { // proof
                    Some((y,m)) => x@ == y@ && m == n, // proof
                    None => x@ < <i16>::MIN@ || <i16>::MAX@ < x@ // proof
                } // proof
            }))] // proof
            fn decode_var(src: &[u8]) -> Option<(Self, usize)> {
                let (n, s) = i64::decode_var(src)?;
                Some((<Self as std::convert::TryFrom<i64>>::try_from(n).ok()?, s))
            }

            #[cfg_attr(creusot, creusot::no_translate)] // proof
            fn encode_var(self, dst: &mut [u8]) -> usize {
                (self as i64).encode_var(dst)
            }
        }
        impl VarInt for i8 {
            #[cfg_attr(creusot, creusot::no_translate)] // proof
            fn required_space(self) -> usize {
                required_encoded_space_signed(self as i64)
            }

            #[cfg_attr(creusot, ensures(exists<raw:Option<(i64,usize)>> signed(src@,raw) && match raw { // proof
                None => result == None, // proof
                Some((x,n)) => match result { // proof
                    Some((y,m)) => x@ == y@ && m == n, // proof
                    None => x@ < <i8>::MIN@ || <i8>::MAX@ < x@ // proof
                } // proof
            }))] // proof
            fn decode_var(src: &[u8]) -> Option<(Self, usize)> {
                let (n, s) = i64::decode_var(src)?;
                Some((<Self as std::convert::TryFrom<i64>>::try_from(n).ok()?, s))
            }

            #[cfg_attr(creusot, creusot::no_translate)] // proof
            fn encode_var(self, dst: &mut [u8]) -> usize {
                (self as i64).encode_var(dst)
            }
        }

// Below are the "base implementations" doing the actual encodings; all other integer types are
// first cast to these biggest types before being encoded.

impl VarInt for u64 {
    #[cfg_attr(creusot, creusot::no_translate)] // proof
    fn required_space(self) -> usize {
        required_encoded_space_unsigned(self)
    }

    #[inline]
    #[cfg_attr(creusot, check(terminates))] // proof
    #[cfg_attr(creusot, ensures(decoded(src@, result)))] // proof
    fn decode_var(src: &[u8]) -> Option<(Self, usize)> {
        let mut result: u64 = 0;
        let mut shift = 0;

        let mut success = false;
        #[cfg(creusot)] let _ = snapshot!(empty(src@)); // proof
        #[cfg_attr(creusot, variant(70 - shift@))] // proof
        #[cfg_attr(creusot, invariant(!success && shift@ == 7 * produced.len() && produced.len() <= 9))] // proof
        #[cfg_attr(creusot, invariant(more(src@, produced.len())))] // proof
        #[cfg_attr(creusot, invariant(packed(result,src@,produced.len())))] // proof
        for b in src {
            #[cfg(creusot)] proof_assert!(shift@ / 7 < src@.len() && *b == src@[shift@ / 7]); // proof
            #[cfg(creusot)] let _ = snapshot!(mask(*b)); // proof
            #[cfg(creusot)] let _ = snapshot!(advance(result,shift,src@,shift@ / 7)); // proof
            let msb_dropped = b & DROP_MSB;
            result |= u64::from(msb_dropped) << shift;
            shift += 7;

            #[cfg(creusot)] proof_assert!(packed(result,src@,shift@ / 7)); // proof
            if shift > (9 * 7) {
                success = *b < 2;
                break;
            } else if b & MSB == 0 {
                success = true;
                break;
            }
        }

        if success {
            Some((result, shift / 7))
        } else {
            None
        }
    }

    #[inline]
    #[cfg_attr(creusot, creusot::no_translate)] // proof
    fn encode_var(self, dst: &mut [u8]) -> usize {
        debug_assert!(dst.len() >= self.required_space());
        let mut n = self;
        let mut i = 0;

        while n >= 0x80 {
            dst[i] = MSB | (n as u8);
            i += 1;
            n >>= 7;
        }

        dst[i] = n as u8;
        i + 1
    }
}

impl VarInt for i64 {
    #[cfg_attr(creusot, creusot::no_translate)] // proof
    fn required_space(self) -> usize {
        required_encoded_space_signed(self)
    }

    #[inline]
    #[cfg_attr(creusot, check(terminates))] // proof
    #[cfg_attr(creusot, ensures(signed(src@, result)))] // proof
    fn decode_var(src: &[u8]) -> Option<(Self, usize)> {
        if let Some((result, size)) = u64::decode_var(src) {
            Some((zigzag_decode(result), size))
        } else {
            None
        }
    }

    #[inline]
    #[cfg_attr(creusot, creusot::no_translate)] // proof
    fn encode_var(self, dst: &mut [u8]) -> usize {
        debug_assert!(dst.len() >= self.required_space());
        let mut n: u64 = zigzag_encode(self);
        let mut i = 0;

        while n >= 0x80 {
            dst[i] = MSB | (n as u8);
            i += 1;
            n >>= 7;
        }

        dst[i] = n as u8;
        i + 1
    }
}
