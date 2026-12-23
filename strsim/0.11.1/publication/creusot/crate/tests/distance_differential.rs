// The native runner links strsim_release from the pinned registry source.
use std::collections::{BTreeMap, VecDeque};
use strsim_creusot::{hamming, jaro::jaro_pairs, levenshtein, osa_distance, StrSimError};

fn words(alphabet: &[char], max_len: usize) -> Vec<String> {
    let mut words = vec![String::new()];
    let mut start = 0;
    for _ in 0..max_len {
        let end = words.len();
        for index in start..end {
            for &scalar in alphabet {
                let mut word = words[index].clone();
                word.push(scalar);
                words.push(word);
            }
        }
        start = end;
    }
    words
}

fn edit_distance(a: &[char], b: &[char], allow_transpose: bool) -> usize {
    let mut table = vec![vec![0; b.len() + 1]; a.len() + 1];
    for (i, row) in table.iter_mut().enumerate() {
        row[0] = i;
    }
    for (j, cell) in table[0].iter_mut().enumerate() {
        *cell = j;
    }
    for i in 1..=a.len() {
        for j in 1..=b.len() {
            let deletion = table[i - 1][j] + 1;
            let insertion = table[i][j - 1] + 1;
            let substitution = table[i - 1][j - 1] + usize::from(a[i - 1] != b[j - 1]);
            let mut best = deletion.min(insertion).min(substitution);
            if allow_transpose && i >= 2 && j >= 2 && a[i - 1] == b[j - 2] && a[i - 2] == b[j - 1] {
                best = best.min(table[i - 2][j - 2] + 1);
            }
            table[i][j] = best;
        }
    }
    table[a.len()][b.len()]
}

fn compare_distances(a: &str, aa: &[char], b: &str, bb: &[char]) {
    let expected_hamming = if aa.len() == bb.len() {
        Ok(aa.iter().zip(bb).filter(|(x, y)| x != y).count())
    } else {
        Err(StrSimError::DifferentLengthArgs)
    };
    let release_hamming = strsim_release::hamming(a, b).map_err(
        |strsim_release::StrSimError::DifferentLengthArgs| StrSimError::DifferentLengthArgs,
    );
    assert_eq!(hamming(a, b), expected_hamming, "Hamming {a:?} {b:?}");
    assert_eq!(
        release_hamming, expected_hamming,
        "release Hamming {a:?} {b:?}"
    );

    let expected_lev = edit_distance(aa, bb, false);
    assert_eq!(levenshtein(a, b), expected_lev, "Levenshtein {a:?} {b:?}");
    assert_eq!(
        strsim_release::levenshtein(a, b),
        expected_lev,
        "release Levenshtein {a:?} {b:?}"
    );

    let expected_osa = edit_distance(aa, bb, true);
    assert_eq!(osa_distance(a, b), expected_osa, "OSA {a:?} {b:?}");
    assert_eq!(
        strsim_release::osa_distance(a, b),
        expected_osa,
        "release OSA {a:?} {b:?}"
    );
}

#[test]
fn distance_algorithms_match_reference_and_release() {
    let inputs: Vec<_> = words(&['a', 'é', '\u{301}', '\0', '🦀'], 4)
        .into_iter()
        .map(|s| {
            let chars: Vec<_> = s.chars().collect();
            (s, chars)
        })
        .collect();
    for (a, aa) in &inputs {
        for (b, bb) in &inputs {
            compare_distances(a, aa, b, bb);
        }
    }
    assert_eq!(inputs.len() * inputs.len(), 609_961);
    println!("Compared 609961 ordered Unicode input pairs for Hamming, Levenshtein and OSA");
}

#[test]
fn utf8_boundaries_and_edit_cases() {
    let inputs = [
        "",
        "ab",
        "ba",
        "bca",
        "é",
        "e\u{301}",
        "🏳\u{fe0f}\u{200d}🌈",
        "\0\u{7f}\u{80}\u{7ff}\u{800}\u{d7ff}\u{e000}\u{ffff}\u{10000}\u{10ffff}",
        "\u{10ffff}\u{10000}\u{ffff}\u{e000}\u{d7ff}\u{800}\u{7ff}\u{80}\u{7f}\0",
        "\u{7f}\u{80}\u{800}\u{10000}",
        "\u{80}\u{7f}\u{800}\u{10000}",
        "\u{7f}\u{80}\u{10000}\u{800}",
        "\0\u{10ffff}",
        "\u{10ffff}\0",
    ];
    for a in inputs {
        let aa: Vec<_> = a.chars().collect();
        for b in inputs {
            let bb: Vec<_> = b.chars().collect();
            compare_distances(a, &aa, b, &bb);
        }
    }
    assert_eq!(osa_distance("ab", "bca"), 3);
    println!(
        "Compared {} additional ordered UTF-8 and edit case pairs",
        inputs.len() * inputs.len()
    );
}

fn position_queues(a: &[char], b: &[char]) -> Vec<usize> {
    let radius = (a.len().max(b.len()) / 2).saturating_sub(1);
    let mut queues: BTreeMap<char, VecDeque<usize>> = BTreeMap::new();
    for (index, &scalar) in b.iter().enumerate() {
        queues.entry(scalar).or_default().push_back(index);
    }

    a.iter()
        .enumerate()
        .map(|(index, scalar)| {
            let Some(queue) = queues.get_mut(scalar) else {
                return b.len();
            };
            while queue
                .front()
                .is_some_and(|&j| j < index.saturating_sub(radius))
            {
                queue.pop_front();
            }
            if queue.front().is_some_and(|&j| j <= index + radius) {
                queue.pop_front().unwrap()
            } else {
                b.len()
            }
        })
        .collect()
}

fn jaro_from_positions(a: &[char], b: &[char], pairs: &[usize]) -> f64 {
    if a.is_empty() && b.is_empty() {
        return 1.0;
    }
    let ordered_a: Vec<_> = a
        .iter()
        .zip(pairs)
        .filter_map(|(&scalar, &index)| (index < b.len()).then_some(scalar))
        .collect();
    let mut right_indices: Vec<_> = pairs.iter().copied().filter(|&j| j < b.len()).collect();
    if right_indices.is_empty() {
        return 0.0;
    }
    right_indices.sort_unstable();
    let disagreements = ordered_a
        .iter()
        .zip(right_indices.iter().map(|&j| &b[j]))
        .filter(|(x, y)| x != y)
        .count();
    let count = right_indices.len();
    ((count as f64 / a.len() as f64)
        + (count as f64 / b.len() as f64)
        + ((count - disagreements / 2) as f64 / count as f64))
        / 3.0
}

#[test]
fn jaro_pairing_matches_reference_positions_and_release_score() {
    let inputs: Vec<_> = words(&['a', 'é', '\u{10ffff}'], 4)
        .into_iter()
        .map(|s| {
            let chars: Vec<_> = s.chars().collect();
            (s, chars)
        })
        .collect();
    for (a, aa) in &inputs {
        for (b, bb) in &inputs {
            let pairs = jaro_pairs(aa, bb);
            assert_eq!(pairs, position_queues(aa, bb), "Jaro positions {a:?} {b:?}");
            assert_eq!(
                jaro_from_positions(aa, bb, &pairs).to_bits(),
                strsim_release::jaro(a, b).to_bits(),
                "Jaro score {a:?} {b:?}"
            );
        }
    }
    assert_eq!(inputs.len() * inputs.len(), 14_641);
    println!(
        "Compared 14641 ordered pairs for Jaro positions and reconstructed release score bits"
    );
}
