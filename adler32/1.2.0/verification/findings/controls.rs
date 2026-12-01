use adler32::{adler32, RollingAdler32};
use std::cmp::min;
use std::io::{self, Read};

fn scalar(seed: u32, bytes: &[u8]) -> u32 {
    let mut a = (seed & 0xffff) % 65521;
    let mut b = (seed >> 16) % 65521;
    for &byte in bytes {
        a = (a + u32::from(byte)) % 65521;
        b = (b + a) % 65521;
    }
    (b << 16) | a
}

struct Fragmented<'a> {
    remaining: &'a [u8],
    chunk: usize,
    fail_at: Option<io::ErrorKind>,
    reads: usize,
}

impl Read for Fragmented<'_> {
    fn read(&mut self, dst: &mut [u8]) -> io::Result<usize> {
        self.reads += 1;
        if self.reads == 2 {
            if let Some(kind) = self.fail_at {
                return Err(io::Error::new(kind, "second read"));
            }
        }
        let count = min(self.chunk, min(dst.len(), self.remaining.len()));
        dst[..count].copy_from_slice(&self.remaining[..count]);
        self.remaining = &self.remaining[count..];
        Ok(count)
    }
}

fn main() {
    let mut bytes = vec![255; 66_033];
    let seeds = [1, 0x0000_fff1, 0xfff1_0000, 0xfff0_fff0, 0xffff_ffff];
    let lengths = [0, 1, 2, 15, 16, 17, 5551, 5552, 5553, 11104, 64000];
    for value in seeds {
        assert_eq!(RollingAdler32::from_value(value).hash(), value);
        for len in lengths {
            let mut state = RollingAdler32::from_value(value);
            state.update_buffer(&bytes[..len]);
            assert_eq!(state.hash(), scalar(value, &bytes[..len]));
        }
    }
    println!("{} raw-state/length combinations covered by scalar fold", seeds.len() * lengths.len());
    bytes[1..].fill(0);
    for len in [1, 5552, 65521, 65522, 66032] {
        let mut state = RollingAdler32::from_buffer(&bytes[..len]);
        state.remove(len, bytes[0]);
        assert_eq!(state.hash(), scalar(1, &bytes[1..len]));
    }
    let mut state = RollingAdler32::from_buffer(&bytes);
    assert_eq!(state.hash(), scalar(1, &bytes));
    assert_eq!(state.hash(), 0x001e0100);
    state.remove(bytes.len(), bytes[0]);
    assert_eq!(state.hash(), 0x02e00001);
    assert_eq!(scalar(1, &bytes[1..]), 0x01ff0001);
    println!("five adjacent-range/small-window controls and exact failing pre/post state checked");

    for chunk in [1, 15, 16, 5551, 5552, 6000] {
        let mut reader = Fragmented {
            remaining: &bytes,
            chunk,
            fail_at: None,
            reads: 0,
        };
        assert_eq!(adler32(&mut reader).unwrap(), scalar(1, &bytes));
        assert!(reader.remaining.is_empty());
    }
    for kind in [io::ErrorKind::Interrupted, io::ErrorKind::InvalidData] {
        let mut reader = Fragmented {
            remaining: &bytes,
            chunk: 16,
            fail_at: Some(kind),
            reads: 0,
        };
        let error = adler32(&mut reader).unwrap_err();
        assert_eq!(error.kind(), kind);
        assert_eq!(error.to_string(), "second read");
        assert_eq!(reader.reads, 2);
        assert_eq!(reader.remaining, &bytes[16..]);
    }
    println!("six Read chunk schedules and two first-error cases checked");
}
