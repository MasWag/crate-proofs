//! Differential test: release methods vs the adapted rewrites (`*_adapted`) in the
//! same build of the adapted tree (`.work/adapted`, release source plus `src/adapted.rs`).
//! Native evidence of correspondence only; not a formal equivalence proof.

use data_encoding::*;

fn lcg(state: &mut u64) -> u64 {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    *state >> 33
}

fn main() {
    let encodings: [(&str, &Encoding); 18] = [
        ("HEXLOWER", &HEXLOWER), ("HEXLOWER_PERMISSIVE", &HEXLOWER_PERMISSIVE),
        ("HEXUPPER", &HEXUPPER), ("HEXUPPER_PERMISSIVE", &HEXUPPER_PERMISSIVE),
        ("BASE32", &BASE32), ("BASE32_NOPAD", &BASE32_NOPAD),
        ("BASE32_NOPAD_NOCASE", &BASE32_NOPAD_NOCASE), ("BASE32_NOPAD_VISUAL", &BASE32_NOPAD_VISUAL),
        ("BASE32HEX", &BASE32HEX), ("BASE32HEX_NOPAD", &BASE32HEX_NOPAD),
        ("BASE32_DNSSEC", &BASE32_DNSSEC), ("BASE32_DNSCURVE", &BASE32_DNSCURVE),
        ("BASE64", &BASE64), ("BASE64_NOPAD", &BASE64_NOPAD),
        ("BASE64_MIME", &BASE64_MIME), ("BASE64_MIME_PERMISSIVE", &BASE64_MIME_PERMISSIVE),
        ("BASE64URL", &BASE64URL), ("BASE64URL_NOPAD", &BASE64URL_NOPAD),
    ];
    let mut checks = 0u64;
    let mut seed = 0x5eed_u64;
    for (name, e) in encodings.iter() {
        assert_eq!(e.is_canonical(), e.is_canonical_adapted(), "is_canonical {}", name);
        for byte in 0 ..= 255u8 {
            assert_eq!(e.interpret_byte(byte), e.interpret_byte_adapted(byte), "interpret_byte {} {}", name, byte);
            checks += 1;
        }
        for len in 0 .. 600usize {
            assert_eq!(e.encode_len(len), e.encode_len_adapted(len), "encode_len {} {}", name, len);
            assert_eq!(e.decode_len(len), e.decode_len_adapted(len), "decode_len {} {}", name, len);
            checks += 2;
        }
        for len in 0 .. 200usize {
            for _ in 0 .. 4 {
                let input: Vec<u8> = (0 .. len).map(|_| lcg(&mut seed) as u8).collect();
                let olen = e.encode_len(len);
                let mut a = vec![0u8; olen];
                let mut b = vec![0u8; olen];
                e.encode_mut(&input, &mut a);
                e.encode_mut_adapted(&input, &mut b);
                assert_eq!(a, b, "encode_mut {} {:?}", name, input);
                // decode the encoding and several corruptions of it
                let mut cases = vec![a.clone()];
                for _ in 0 .. 3 {
                    let mut c = a.clone();
                    if !c.is_empty() {
                        let i = (lcg(&mut seed) as usize) % c.len();
                        c[i] = lcg(&mut seed) as u8;
                    }
                    let cut = (lcg(&mut seed) as usize) % (c.len() + 1);
                    cases.push(c.clone());
                    cases.push(c[.. cut].to_vec());
                }
                for c in cases {
                    let r1 = e.decode_len(c.len());
                    let r2 = e.decode_len_adapted(c.len());
                    assert_eq!(r1, r2);
                    if let Ok(dlen) = r1 {
                        let mut o1 = vec![0u8; dlen];
                        let mut o2 = vec![0u8; dlen];
                        let d1 = e.decode_mut(&c, &mut o1);
                        let d2 = e.decode_mut_adapted(&c, &mut o2);
                        assert_eq!(d1, d2, "decode_mut {} {:?}", name, c);
                        let n = match d1 { Ok(n) => n, Err(p) => p.written };
                        assert_eq!(o1[.. n], o2[.. n], "decode_mut output {} {:?}", name, c);
                        checks += 1;
                    }
                }
                checks += 1;
            }
        }
    }
    println!("differential: {} release/adapted comparisons agreed", checks);
}
