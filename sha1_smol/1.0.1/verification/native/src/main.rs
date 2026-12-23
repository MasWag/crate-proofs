//! Native reproducers for the sha1_smol 1.0.1 findings (SHA1-002 .. SHA1-004).
//! SHA1-001 is a build failure and is reproduced by a separate cargo command
//! (see ../findings/SHA1-001.md). Each test asserts the observed behavior, so a
//! passing run means the deviation was reproduced.
fn main() {}

#[cfg(test)]
mod tests {
    use sha1_smol::{Digest, Sha1};
    use std::panic::catch_unwind;

    /// SHA1-002: a 40-byte string whose multi-byte character straddles an
    /// 8-byte group makes `from_str` panic instead of returning `Err`.
    #[test]
    fn sha1_002_from_str_panics_on_non_ascii() {
        let s = "aaaaaaa\u{e9}aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
        assert_eq!(s.len(), 40);
        let r = catch_unwind(|| s.parse::<Digest>());
        assert_char_boundary_panic(r.map(|_| ()));
        // The same input reaches the parser through serde deserialization.
        let json = format!("\"{}\"", s);
        let r = catch_unwind(|| serde_json::from_str::<Digest>(&json));
        assert_char_boundary_panic(r.map(|_| ()));
    }

    /// The panic must be the `str` slicing panic, not some other failure.
    fn assert_char_boundary_panic(r: std::thread::Result<()>) {
        let payload = r.expect_err("expected a panic");
        let message = payload
            .downcast_ref::<String>()
            .map(String::as_str)
            .or_else(|| payload.downcast_ref::<&str>().copied())
            .unwrap_or("");
        assert!(message.contains("is not a char boundary"), "unexpected panic: {message}");
    }

    /// SHA1-003: `from_str` accepts a `+` sign in front of each 8-digit group,
    /// so a string that is not 40 hexadecimal digits parses successfully.
    #[test]
    fn sha1_003_from_str_accepts_plus_signs() {
        let s = "+ef7bde6+8ce5404+97d5f04+f95f89f+c232871";
        assert_eq!(s.len(), 40);
        let d: Digest = s.parse().expect("accepted");
        assert_eq!(d.to_string(), "0ef7bde608ce5404097d5f040f95f89f0c232871");
        assert_ne!(d.to_string(), s);
    }

    /// SHA1-004: equality of `Sha1` values depends on buffer bytes that are no
    /// longer part of the absorbed message.
    #[test]
    fn sha1_004_eq_sees_stale_buffer_bytes() {
        // A reset hasher is not equal to a fresh one.
        let mut reset = Sha1::new();
        reset.update(b"a");
        reset.reset();
        assert_eq!(reset.digest(), Sha1::new().digest());
        assert!(reset != Sha1::new());

        // The same 65-byte message, split differently, gives unequal hashers.
        let mut msg = vec![1u8; 64];
        msg.push(b'x');
        let one_shot = Sha1::from(&msg[..]);
        let mut split = Sha1::new();
        split.update(&msg[..63]);
        split.update(&msg[63..]);
        assert_eq!(one_shot.digest(), split.digest());
        assert!(one_shot != split);
    }
}
