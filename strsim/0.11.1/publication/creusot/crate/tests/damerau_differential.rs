use std::collections::{hash_map::Entry, HashMap, VecDeque};
use strsim_creusot::{damerau_levenshtein, damerau_linear_scalars, damerau_matrix_scalars};

fn words(alphabet: &[char], max_len: usize) -> Vec<Vec<char>> {
    let mut words = vec![Vec::new()];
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

// Breadth-first unit-edit oracle from verification/findings/differential.rs.
// It explores concrete strings rather than evaluating a distance recurrence.
fn edit_graph(start: &[char], alphabet: &[char], cap: usize) -> HashMap<Vec<char>, usize> {
    let mut distances = HashMap::from([(start.to_vec(), 0)]);
    let mut queue = VecDeque::from([start.to_vec()]);
    while let Some(word) = queue.pop_front() {
        let distance = distances[&word];
        let mut visit = |neighbor: Vec<char>| {
            if let Entry::Vacant(entry) = distances.entry(neighbor.clone()) {
                entry.insert(distance + 1);
                queue.push_back(neighbor);
            }
        };
        for i in 0..word.len() {
            let mut shorter = word.clone();
            shorter.remove(i);
            visit(shorter);
            for &ch in alphabet {
                let mut changed = word.clone();
                changed[i] = ch;
                visit(changed);
            }
            if i + 1 < word.len() {
                let mut swapped = word.clone();
                swapped.swap(i, i + 1);
                visit(swapped);
            }
        }
        if word.len() < cap {
            for i in 0..=word.len() {
                for &ch in alphabet {
                    let mut longer = word.clone();
                    longer.insert(i, ch);
                    visit(longer);
                }
            }
        }
    }
    distances
}

fn compare_implementations(a: &[char], b: &[char], expected: usize) {
    let a_str: String = a.iter().collect();
    let b_str: String = b.iter().collect();
    assert_eq!(damerau_matrix_scalars(a, b), expected, "matrix {a:?} {b:?}");
    assert_eq!(damerau_linear_scalars(a, b), expected, "linear {a:?} {b:?}");
    assert_eq!(
        damerau_levenshtein(&a_str, &b_str),
        expected,
        "string {a:?} {b:?}"
    );
    assert_eq!(
        strsim_release::generic_damerau_levenshtein(a, b),
        expected,
        "release generic {a:?} {b:?}"
    );
    assert_eq!(
        strsim_release::damerau_levenshtein(&a_str, &b_str),
        expected,
        "release string {a:?} {b:?}"
    );
}

#[test]
fn damerau_matches_shortest_unit_edit_scripts() {
    let alphabet = ['a', '\0', '\u{10ffff}'];
    let inputs = words(&alphabet, 4);
    for a in &inputs {
        // Lengths are at most four, and a script of at most four edits
        // always exists. A peak length above six would require more than
        // four insertions and deletions to reach and then leave that peak.
        // A temporary out-of-alphabet value can be mapped to 'a', which
        // preserves each edit or turns it into a no-op.
        let graph = edit_graph(a, &alphabet, 6);
        for b in &inputs {
            compare_implementations(a, b, graph[b]);
        }
    }
    assert_eq!(inputs.len().pow(2), 14_641);
}

#[test]
fn damerau_distinguishes_unrestricted_swaps_and_handles_unicode_boundaries() {
    for (a, b, expected) in [
        ("CA", "ABC", 2),
        ("ABC", "CA", 2),
        ("ab", "bca", 2),
        ("\0\u{10ffff}", "\u{10ffff}\0", 1),
        ("\u{ff}\u{100}", "\u{100}\u{ff}", 1),
        ("a\u{301}é", "aé\u{301}", 1),
        ("", "", 0),
        ("", "öঙ香", 3),
        ("öঙ香", "", 3),
    ] {
        compare_implementations(
            &a.chars().collect::<Vec<_>>(),
            &b.chars().collect::<Vec<_>>(),
            expected,
        );
    }
    assert_eq!(strsim_release::osa_distance("CA", "ABC"), 3);
    assert_eq!(strsim_creusot::osa_distance("CA", "ABC"), 3);
}

#[test]
fn damerau_agrees_when_release_hybrid_map_grows_through_collisions() {
    let a: Vec<_> = (0..96)
        .map(|i| char::from_u32(256 + 512 * i).unwrap())
        .collect();
    let b: Vec<_> = a.iter().rev().copied().collect();
    compare_implementations(&a, &b, strsim_release::generic_damerau_levenshtein(&a, &b));
}
