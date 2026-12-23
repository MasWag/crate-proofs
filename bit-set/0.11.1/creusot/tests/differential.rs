//! Native differential test: the vendored verification crate (`bit_set`, B = u32,
//! with the adaptations listed in `correspondence.md`) against the released
//! `bit-set` 0.11.1 crate (`release`) on pseudo-random operation sequences.
//! This is observational evidence on the tested inputs only, not a proof.

use bit_set::BitSet as V;
use release::BitSet as R;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        // xorshift64*
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_f491_4f6c_dd1d)
    }
    fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }
}

fn repr_v(s: &V) -> (usize, Vec<u32>) {
    (s.get_ref().len(), s.get_ref().storage().to_vec())
}

fn repr_r(s: &R) -> (usize, Vec<u32>) {
    (s.get_ref().len(), s.get_ref().storage().to_vec())
}

fn same(v: &V, r: &R, ctx: &str) {
    assert_eq!(repr_v(v), repr_r(r), "representation differs after {ctx}");
    assert_eq!(v.iter().collect::<Vec<_>>(), r.iter().collect::<Vec<_>>(), "elements differ after {ctx}");
}

fn random_bytes(rng: &mut Rng) -> Vec<u8> {
    let n = rng.below(12) as usize;
    (0..n).map(|_| rng.next() as u8).collect()
}

fn random_set(rng: &mut Rng) -> (V, R) {
    match rng.below(4) {
        0 => (V::new(), R::new()),
        1 => {
            let k = rng.below(200) as usize;
            (V::with_capacity(k), R::with_capacity(k))
        }
        2 => {
            let b = random_bytes(rng);
            (V::from_bytes(&b), R::from_bytes(&b))
        }
        _ => {
            let xs: Vec<usize> = (0..rng.below(20)).map(|_| rng.below(300) as usize).collect();
            (xs.iter().copied().collect(), xs.iter().copied().collect())
        }
    }
}

#[test]
fn reverse_bits_table_all_bytes() {
    for b in 0..=255u8 {
        let v = V::from_bytes(&[b]);
        let r = R::from_bytes(&[b]);
        same(&v, &r, &format!("from_bytes([{b}])"));
    }
    for b in 0..=255u8 {
        for c in [0u8, 1, 0x80, 0xff, b.rotate_left(3)] {
            let bytes = [b, c, b ^ c, 0x5a, b];
            same(&V::from_bytes(&bytes), &R::from_bytes(&bytes), "from_bytes(5 bytes)");
        }
    }
}

#[test]
fn random_operation_sequences() {
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    for round in 0..3000 {
        let (mut v, mut r) = random_set(&mut rng);
        same(&v, &r, "construction");
        for step in 0..25 {
            let x = rng.below(260) as usize;
            let ctx = format!("round {round} step {step}");
            match rng.below(17) {
                0 => assert_eq!(v.insert(x), r.insert(x), "{ctx} insert"),
                1 => assert_eq!(v.remove(x), r.remove(x), "{ctx} remove"),
                2 => assert_eq!(v.contains(x), r.contains(x), "{ctx} contains"),
                3 => {
                    v.truncate(x);
                    r.truncate(x)
                }
                4 => {
                    v.make_empty();
                    r.make_empty()
                }
                5 => {
                    v.reset();
                    r.reset()
                }
                6..=9 => {
                    let (ov, or) = random_set(&mut rng);
                    match rng.below(4) {
                        0 => {
                            v.union_with(&ov);
                            r.union_with(&or)
                        }
                        1 => {
                            v.intersect_with(&ov);
                            r.intersect_with(&or)
                        }
                        2 => {
                            v.difference_with(&ov);
                            r.difference_with(&or)
                        }
                        _ => {
                            v.symmetric_difference_with(&ov);
                            r.symmetric_difference_with(&or)
                        }
                    }
                    assert_eq!(v.is_subset(&ov), r.is_subset(&or), "{ctx} is_subset");
                    assert_eq!(v.is_superset(&ov), r.is_superset(&or), "{ctx} is_superset");
                    assert_eq!(v.is_disjoint(&ov), r.is_disjoint(&or), "{ctx} is_disjoint");
                    assert_eq!(v == ov, r == or, "{ctx} eq");
                    assert_eq!(v.cmp(&ov), r.cmp(&or), "{ctx} cmp");
                    assert_eq!(v.partial_cmp(&ov), r.partial_cmp(&or), "{ctx} partial_cmp");
                    let pairs = [
                        (v.union(&ov).collect::<Vec<_>>(), r.union(&or).collect::<Vec<_>>()),
                        (v.intersection(&ov).collect(), r.intersection(&or).collect()),
                        (v.difference(&ov).collect(), r.difference(&or).collect()),
                        (v.symmetric_difference(&ov).collect(), r.symmetric_difference(&or).collect()),
                    ];
                    for (a, b) in pairs {
                        assert_eq!(a, b, "{ctx} iterator");
                    }
                    assert_eq!(v.union(&ov).count(), r.union(&or).count(), "{ctx} union count");
                    assert_eq!(v.intersection(&ov).count(), r.intersection(&or).count(), "{ctx} intersection count");
                    assert_eq!(v.union(&ov).size_hint(), r.union(&or).size_hint(), "{ctx} size_hint");
                    assert_eq!(v.intersection(&ov).size_hint(), r.intersection(&or).size_hint(), "{ctx} size_hint");
                }
                10 => {
                    v.shrink_to_fit();
                    r.shrink_to_fit()
                }
                11 => {
                    let k = x + rng.below(100) as usize;
                    v.reserve_len(k);
                    r.reserve_len(k);
                    assert!(v.capacity() >= v.get_ref().len() && r.capacity() >= r.get_ref().len());
                }
                12 => {
                    v.reserve_len_exact(x);
                    r.reserve_len_exact(x)
                }
                13 => {
                    let xs: Vec<usize> = (0..rng.below(6)).map(|_| rng.below(300) as usize).collect();
                    v.extend(xs.iter().copied());
                    r.extend(xs.iter().copied())
                }
                14 => {
                    let (ov, or) = random_set(&mut rng);
                    let (mut cv, mut cr) = (v.clone(), r.clone());
                    cv.clone_from(&ov);
                    cr.clone_from(&or);
                    same(&cv, &cr, &format!("{ctx} clone_from"));
                }
                15 => {
                    assert_eq!(v.count(), r.count(), "{ctx} count");
                    assert_eq!(v.is_empty(), r.is_empty(), "{ctx} is_empty");
                    assert_eq!(v.iter().count(), r.iter().count(), "{ctx} iter count");
                    assert_eq!(v.iter().size_hint(), r.iter().size_hint(), "{ctx} iter size_hint");
                }
                _ => {
                    let (cv, cr) = (v.clone(), r.clone());
                    same(&cv, &cr, &format!("{ctx} clone"));
                    assert_eq!(cv.into_bit_vec().storage(), cr.into_bit_vec().storage());
                }
            }
            same(&v, &r, &ctx);
        }
    }
}

#[test]
fn insert_after_grow_and_large_values() {
    let mut v = V::new();
    let mut r = R::new();
    for x in [0usize, 31, 32, 33, 63, 64, 65, 1000, 4095, 4096, 100_000] {
        assert_eq!(v.insert(x), r.insert(x));
        same(&v, &r, &format!("insert {x}"));
    }
}
