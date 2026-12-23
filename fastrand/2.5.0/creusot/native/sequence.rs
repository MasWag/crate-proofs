use adapted::sequence;

const SEEDS: [u64; 5] = [0, 1, u64::MAX, 0xd2ca72335593875b, 0x783af49b0284a6ef];
const LENGTHS: [usize; 12] = [0, 1, 2, 7, 8, 9, 15, 16, 17, 31, 32, 127];

fn fill() {
    for seed in SEEDS {
        let mut release = upstream::Rng::with_seed(seed);
        let mut words = upstream::Rng::with_seed(seed);

        // Successive partial blocks discard their unused bytes.
        for length in LENGTHS {
            let mut expected = vec![0xa5; length + 2];
            let mut actual = expected.clone();
            let tape = (0..length.div_ceil(8)).map(|_| words.u64(..)).collect::<Vec<_>>();

            release.fill(&mut expected[1..1 + length]);
            sequence::fill(&mut actual[1..1 + length], &tape);

            assert_eq!(actual, expected, "fill with seed {seed:#x}, length {length}");
            assert_eq!(release.get_seed(), words.get_seed());
        }
    }
}

fn choice_and_shuffle() {
    for seed in SEEDS {
        for length in LENGTHS {
            let input = (0..length).collect::<Vec<_>>();
            let mut release = upstream::Rng::with_seed(seed);
            let mut indices = upstream::Rng::with_seed(seed);
            let tape = if length == 0 { vec![] } else { vec![indices.usize(..length)] };
            assert_eq!(sequence::choice(&input, &tape), release.choice(&input));
            assert_eq!(release.get_seed(), indices.get_seed());

            let tape = (1..length).map(|i| indices.usize(..=i)).collect::<Vec<_>>();
            let mut expected = input.clone();
            let mut actual = input;
            release.shuffle(&mut expected);
            sequence::shuffle(&mut actual, &tape);
            assert_eq!(actual, expected, "shuffle with seed {seed:#x}, length {length}");
            assert_eq!(release.get_seed(), indices.get_seed());
        }
    }
}

fn choose_multiple() {
    for seed in SEEDS {
        for length in LENGTHS {
            // Compare explicit source positions and include duplicate payloads.
            let source = (0..length).map(|i| (i, i % 3)).collect::<Vec<_>>();
            for amount in [0, 1, length.saturating_sub(1), length, length + 1, 3 * length + 2] {
                let mut release = upstream::Rng::with_seed(seed);
                let mut indices = upstream::Rng::with_seed(seed);
                let tape = (amount..length).map(|i| indices.usize(..=i)).collect::<Vec<_>>();

                let expected = release.choose_multiple(source.iter().copied(), amount);
                let actual = sequence::choose_multiple(&source, amount, &tape);

                assert_eq!(actual, expected, "reservoir with seed {seed:#x}, length {length}, amount {amount}");
                assert_eq!(actual.capacity(), expected.capacity());
                assert_eq!(release.get_seed(), indices.get_seed());
            }
        }
    }
}

pub fn run() {
    fill();
    choice_and_shuffle();
    choose_multiple();
}
