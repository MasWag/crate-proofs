// Native differential comparison: the annotated Creusot copy (`adapted`, built
// without `cfg(creusot)`) against the unchanged release (`release`).
// Finite observations only; this is not a formal equivalence proof.

use std::convert::TryInto;
use std::panic::{catch_unwind, AssertUnwindSafe};

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }
    fn bytes(&mut self, n: usize) -> Vec<u8> {
        (0..n).map(|_| self.next() as u8).collect()
    }
}

fn digests(data: &[u8], splits: &[usize]) -> ([u8; 20], [u8; 20]) {
    let mut a = adapted::Sha1::new();
    let mut r = release::Sha1::new();
    let mut rest = data;
    for &s in splits {
        let s = s.min(rest.len());
        a.update(&rest[..s]);
        r.update(&rest[..s]);
        rest = &rest[s..];
    }
    a.update(rest);
    r.update(rest);
    let (da, dr) = (a.digest(), r.digest());
    assert_eq!(da.to_string(), dr.to_string());
    assert_eq!(format!("{:?}", da), format!("{:?}", dr));
    (da.bytes(), dr.bytes())
}

fn parse(s: &str) -> Result<Result<[u8; 20], ()>, ()> {
    let a = catch_unwind(AssertUnwindSafe(|| s.parse::<adapted::Digest>().map(|d| d.bytes()).map_err(|_| ())));
    let r = catch_unwind(AssertUnwindSafe(|| s.parse::<release::Digest>().map(|d| d.bytes()).map_err(|_| ())));
    assert_eq!(a.is_ok(), r.is_ok(), "panic behaviour differs on {:?}", s);
    if let (Ok(a), Ok(r)) = (&a, &r) {
        assert_eq!(a, r, "parse result differs on {:?}", s);
    }
    a.map_err(|_| ())
}

fn main() {
    std::panic::set_hook(Box::new(|_| {}));
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let mut cases = 0u64;

    // Every length 0..=600 with random contents, as one update and as splits.
    for len in 0..=600usize {
        let data = rng.bytes(len);
        let (a, r) = digests(&data, &[]);
        assert_eq!(a, r);
        for _ in 0..4 {
            let splits: Vec<usize> = (0..(rng.next() % 6) as usize).map(|_| (rng.next() % 130) as usize).collect();
            let (a2, r2) = digests(&data, &splits);
            assert_eq!(a2, r2);
            assert_eq!(a2, a, "split independence");
        }
        // One byte at a time.
        let ones: Vec<usize> = vec![1; len];
        let (a3, _) = digests(&data, &ones);
        assert_eq!(a3, a);
        // `from` on bytes and on str, reset, clone.
        assert_eq!(adapted::Sha1::from(&data[..]).digest().bytes(), release::Sha1::from(&data[..]).digest().bytes());
        let text: String = data.iter().map(|b| (b'a' + b % 26) as char).collect();
        assert_eq!(adapted::Sha1::from(text.as_str()).digest().bytes(), release::Sha1::from(text.as_str()).digest().bytes());
        let mut ha = adapted::Sha1::from(&data[..]);
        let mut hr = release::Sha1::from(&data[..]);
        let ca = ha.clone();
        let cr = hr.clone();
        ha.reset();
        hr.reset();
        assert_eq!(ha.digest().bytes(), hr.digest().bytes());
        assert_eq!(ca.digest().bytes(), cr.digest().bytes());
        cases += 8;
    }

    // Known vectors (FIPS 180-4 examples).
    let abc = adapted::Sha1::from("abc").digest().to_string();
    assert_eq!(abc, "a9993e364706816aba3e25717850c26c9cd0d89d");
    cases += 1;

    // FromStr: hex round trips, mutated inputs and the release quirks.
    for _ in 0..20000 {
        let bytes = rng.bytes(20);
        let mut h = String::new();
        for b in &bytes {
            h.push_str(&format!("{:02x}", b));
        }
        assert_eq!(parse(&h), Ok(Ok(bytes.as_slice().try_into().unwrap())));
        let upper = h.to_uppercase();
        parse(&upper).unwrap();
        let mut m: Vec<u8> = h.clone().into_bytes();
        let pos = (rng.next() % 40) as usize;
        m[pos] = [b'+', b'-', b'g', b' ', b'0', b'F'][(rng.next() % 6) as usize];
        let _ = parse(std::str::from_utf8(&m).unwrap());
        cases += 3;
    }
    for s in ["", "+", "-", "0", "da39a3ee5e6b4b0d3255bfef95601890afd80709x",
              "+a39a3ee5e6b4b0d3255bfef95601890afd80709", "-a39a3ee5e6b4b0d3255bfef95601890afd80709",
              "é000000000000000000000000000000000000000", "0000000é0000000000000000000000000000000",
              "0000000\u{1F600}00000000000000000000000000000"] {
        let _ = parse(s);
        cases += 1;
    }
    println!("native comparison passed: {} cases", cases);
}
