#[path = "osa.rs"]
mod adaptation;

fn words(alphabet: &[char], depth: usize) -> Vec<String> {
    let mut all = vec![String::new()];
    let mut start = 0;
    for _ in 0..depth {
        let end = all.len();
        let mut next = Vec::new();
        for prefix in &all[start..end] {
            for &ch in alphabet {
                let mut word = prefix.clone();
                word.push(ch);
                next.push(word);
            }
        }
        all.extend(next);
        start = end;
    }
    all
}

#[test]
fn indexed_rows_match_release_osa() {
    let words = words(&['a', 'b', '😀', '\u{10ffff}', '\u{0301}'], 3);
    let inputs: Vec<_> = words
        .iter()
        .map(|word| (word, word.chars().collect::<Vec<_>>()))
        .collect();
    for (a, a_scalars) in &inputs {
        for (b, b_scalars) in &inputs {
            let adapted = adaptation::osa_distance_scalars(a_scalars, b_scalars);
            assert_eq!(adapted, strsim::osa_distance(a, b), "{a:?}, {b:?}");
        }
    }
}

#[test]
fn osa_differs_from_unrestricted_damerau_levenshtein() {
    let a = ['C', 'A'];
    let b = ['A', 'B', 'C'];
    assert_eq!(adaptation::osa_distance_scalars(&a, &b), 3);
    assert_eq!(strsim::osa_distance("CA", "ABC"), 3);
    assert_eq!(strsim::damerau_levenshtein("CA", "ABC"), 2);
}
