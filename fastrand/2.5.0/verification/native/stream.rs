use fastrand::Rng;
fn step(s: &mut u64) -> u64 {
    *s = ((*s as u128 + 0x2d358dccaa6c78a5) % (1u128 << 64)) as u64;
    let p = *s as u128 * (*s ^ 0x8bb84b93962eacc9) as u128;
    (p ^ (p >> 64)) as u64
}
fn main() {
    for initial in [
        0,
        1,
        u64::MAX,
        0xd2ca72335593875b,
        0x8bb84b93962eacc9,
        1 << 63,
    ] {
        let mut s = initial;
        let mut rng = Rng::with_seed(initial);
        for n in 0..1024 {
            let first = step(&mut s);
            assert_eq!(rng.clone().bool(), first & 1 == 0);
            assert_eq!(rng.clone().u32(..), first as u32);
            assert_eq!(rng.clone().fork().get_seed(), first);
            let mut t = s;
            assert_eq!(
                rng.clone().u128(..),
                ((first as u128) << 64) + step(&mut t) as u128
            );
            assert_eq!(rng.u64(..), first);
            assert_eq!(rng.get_seed(), s);
            let mut copy = rng.clone();
            let mut data = vec![0u8; n % 33];
            copy.fill(&mut data);
            let mut u = s;
            for part in data.chunks(8) {
                assert_eq!(part, &step(&mut u).to_ne_bytes()[..part.len()]);
            }
            assert_eq!(copy.get_seed(), u);
        }
    }
    println!("6144 stream cases passed");
}
