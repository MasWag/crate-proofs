#[cfg(creusot)]
use crate::Event;
use creusot_std::prelude::*;
#[cfg(creusot)]
use std::io;
use std::io::Read;

/// Readers whose calls admit a finite trace at the requested buffer capacity.
pub trait ReaderModel: Read {
    #[logic]
    fn transcript(&self) -> Seq<Event>;
}

#[cfg(not(creusot))]
impl<R: Read + ?Sized> ReaderModel for R {}

#[logic(open, inline)]
pub fn remaining<R: ReaderModel + ?Sized>(reader: &R) -> Seq<Event> {
    reader.transcript()
}

#[logic(open, inline)]
#[cfg(creusot)]
pub(crate) fn accepts_buffer(events: Seq<Event>, capacity: Int) -> bool {
    events.len() > 0
        && match events[0] {
            Ok(bytes) => bytes.len() <= capacity,
            Err(_) => true,
        }
}

#[logic(open, inline)]
#[cfg(creusot)]
pub(crate) fn matches_read(
    before: Seq<Event>,
    after: Seq<Event>,
    buffer: Seq<u8>,
    observed: io::Result<usize>,
) -> bool {
    pearlite! {
        match before[0] {
            Ok(bytes) => match observed {
                Ok(n) => n@ == bytes.len()
                    && buffer.subsequence(0, n@) == bytes
                    && (n@ > 0 ==> after == before.subsequence(1, before.len())),
                Err(_) => false,
            },
            Err(error) => observed == Err(error),
        }
    }
}

extern_spec! {
    mod std {
        mod io {
            trait Read {
                #[requires(accepts_buffer(remaining(&*self), (*buf)@.len()))]
                #[ensures(matches_read(remaining(&*self), remaining(&^self), (^buf)@, result))]
                fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> where Self: ReaderModel;
            }
        }
    }
}

#[cfg(creusot)]
mod witness {
    use super::*;

    pub struct OneByte(pub Option<u8>);

    impl OneByte {
        #[logic(open, inline)]
        pub fn events(&self) -> Seq<Event> {
            let end = Seq::singleton(Ok(Seq::empty()));
            match self.0 {
                Some(byte) => Seq::singleton(Ok(Seq::singleton(byte))).concat(end),
                None => end,
            }
        }
    }

    impl ReaderModel for OneByte {
        #[logic(open, inline)]
        fn transcript(&self) -> Seq<Event> {
            self.events()
        }
    }

    impl Read for OneByte {
        #[requires(accepts_buffer(self.events(), (*buf)@.len()))]
        #[ensures(matches_read(self.events(), (^self).events(), (^buf)@, result))]
        fn read(&mut self, buf: &mut [u8]) -> io::Result<usize> {
            let before = snapshot!(self.events());
            if buf.is_empty() {
                proof_assert!(before[0] == Ok(Seq::empty()));
                proof_assert!((buf@.subsequence(0, 0)).ext_eq(Seq::empty()));
                return Ok(0);
            }
            match self.0.take() {
                Some(byte) => {
                    buf[0] = byte;
                    proof_assert!(buf@.subsequence(0, 1).ext_eq(Seq::singleton(byte)));
                    proof_assert!(self.events().ext_eq(before.subsequence(1, before.len())));
                    Ok(1)
                }
                None => {
                    proof_assert!(before[0] == Ok(Seq::empty()));
                    proof_assert!(buf@.subsequence(0, 0).ext_eq(Seq::empty()));
                    Ok(0)
                }
            }
        }
    }

    #[ensures(remaining(&result).len() == 2)]
    #[ensures(remaining(&result)[0] == Ok(Seq::singleton(byte)))]
    #[ensures(remaining(&result)[1] == Ok(Seq::empty()))]
    #[ensures(crate::complete(remaining(&result)))]
    pub fn one_byte(byte: u8) -> OneByte {
        OneByte(Some(byte))
    }

    #[ensures(match result {
        Ok(checksum) => checksum@ == (1 + byte@) * 65536 + (1 + byte@),
        Err(_) => false,
    })]
    pub fn checksum_one_byte(byte: u8) -> io::Result<u32> {
        let reader = one_byte(byte);
        let events = snapshot!(remaining(&reader));
        proof_assert!(events
            .subsequence(1, 2)
            .ext_eq(Seq::singleton(Ok(Seq::empty()))));
        proof_assert!(crate::outcome(1, 0, *events)
            == Ok((1 + byte@) * 65536 + (1 + byte@)));
        crate::adler32(reader)
    }
}
