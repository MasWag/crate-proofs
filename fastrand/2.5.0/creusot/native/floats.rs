use adapted::floats;
use upstream::Rng;

const ONE: u64 = 1 << 63;
const STEP: u64 = 0x2d35_8dcc_aa6c_78a5;

fn release_f32_word(word: u64) -> f32 {
    (word >> 1) as f32 * (1.0 / ONE as f32)
}

fn release_f64_word(word: u64) -> f64 {
    (word >> 1) as f64 * (1.0 / ONE as f64)
}

fn compare_binary32(numerator: u64, expected: f32) {
    assert_eq!(numerator, (expected * ONE as f32) as u64);
    assert_eq!(
        (numerator as f32 / ONE as f32).to_bits(),
        expected.to_bits()
    );
}

fn compare_binary64(numerator: u64, expected: f64) {
    assert_eq!(numerator, (expected * ONE as f64) as u64);
    assert_eq!(
        (numerator as f64 / ONE as f64).to_bits(),
        expected.to_bits()
    );
}

fn compare_word(word: u64) {
    compare_binary32(floats::f32_inclusive(word), release_f32_word(word));
    compare_binary64(floats::f64_inclusive(word), release_f64_word(word));
}

fn tape(seed: u64, accepts: impl Fn(u64) -> bool) -> (Vec<u64>, u64) {
    let mut rng = Rng::with_seed(seed);
    let mut words = Vec::new();
    loop {
        let word = rng.u64(..);
        words.push(word);
        if accepts(word) {
            let accepted_seed = rng.get_seed();
            words.push(rng.u64(..));
            return (words, accepted_seed);
        }
    }
}

fn compare_upstream(seed: u64) {
    let mut draw = Rng::with_seed(seed);
    let word = draw.u64(..);
    let mut rng = Rng::with_seed(seed);
    let expected = rng.f32_inclusive();
    compare_binary32(floats::f32_inclusive(word), expected);
    assert_eq!(rng.get_seed(), draw.get_seed());
    let mut rng = Rng::with_seed(seed);
    let expected = rng.f64_inclusive();
    compare_binary64(floats::f64_inclusive(word), expected);
    assert_eq!(rng.get_seed(), draw.get_seed());

    let mut rng = Rng::with_seed(seed);
    let expected = rng.f32();
    let (words, accepted_seed) = tape(seed, |word| release_f32_word(word) < 1.0);
    let (numerator, consumed) = floats::f32(&words);
    compare_binary32(numerator, expected);
    assert_eq!(consumed, words.len() - 1);
    assert_eq!(rng.get_seed(), accepted_seed);
    let mut rng = Rng::with_seed(seed);
    let expected = rng.f64();
    let (words, accepted_seed) = tape(seed, |word| release_f64_word(word) < 1.0);
    let (numerator, consumed) = floats::f64(&words);
    compare_binary64(numerator, expected);
    assert_eq!(consumed, words.len() - 1);
    assert_eq!(rng.get_seed(), accepted_seed);
}

pub fn run() {
    for seed in 0..4096 {
        compare_upstream(seed);
    }
    compare_upstream(0u64.wrapping_sub(STEP));
    for seed in [2_912_851, 25_349_959, 38_797_198] {
        let mut rng = Rng::with_seed(seed);
        assert_eq!(rng.f32_inclusive(), 1.0);
        compare_upstream(seed);
    }

    for q in [0, 1, 2, ONE - 2, ONE - 1] {
        compare_word(2 * q);
        compare_word(2 * q + 1);
    }
    for exponent in 1..63 {
        let bin_start = 1u64 << exponent;
        for q in bin_start - 1..=bin_start + 1 {
            compare_word(2 * q);
            compare_word(2 * q + 1);
        }
    }
    for precision in [24, 53] {
        let last_ulp = 1u64 << (63 - precision);
        let midpoint = ONE - last_ulp / 2;
        for q in midpoint - 1..=midpoint + 1 {
            compare_word(2 * q);
            compare_word(2 * q + 1);
        }
        for exponent in precision..63 {
            let bin_start = 1u64 << exponent;
            let ulp = 1u64 << (exponent + 1 - precision);
            for midpoint in [bin_start + ulp / 2, bin_start + ulp + ulp / 2] {
                for q in midpoint - 1..=midpoint + 1 {
                    compare_word(2 * q);
                    compare_word(2 * q + 1);
                }
            }
        }
    }

    let reject32 = 2 * (ONE - (1 << 38));
    let reject64 = 2 * (ONE - (1 << 9));
    let words32 = [u64::MAX, reject32, reject32 - 1, 5];
    let words64 = [u64::MAX, reject64, reject64 - 1, 5];
    let (numerator, consumed) = floats::f32(&words32);
    compare_binary32(numerator, release_f32_word(reject32 - 1));
    assert_eq!(consumed, 3);
    let (numerator, consumed) = floats::f64(&words64);
    compare_binary64(numerator, release_f64_word(reject64 - 1));
    assert_eq!(consumed, 3);
    println!("Floating point comparisons passed");
}
