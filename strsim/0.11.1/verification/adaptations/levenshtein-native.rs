#[path = "levenshtein.rs"]
mod adapted;

fn words(alphabet: &[char], max_len: usize) -> Vec<String> {
    let mut all = vec![String::new()];
    let mut layer = all.clone();
    for _ in 0..max_len {
        layer = layer
            .iter()
            .flat_map(|prefix| {
                alphabet.iter().map(move |&c| {
                    let mut word = prefix.clone();
                    word.push(c);
                    word
                })
            })
            .collect();
        all.extend(layer.iter().cloned());
    }
    all
}

#[test]
fn indexed_rows_match_release_levenshtein() {
    let words = words(&['a', 'é', '\u{301}', '\0', '🦀'], 4);
    let inputs: Vec<_> = words
        .iter()
        .map(|s| (s, s.chars().collect::<Vec<_>>()))
        .collect();
    for (a, left) in &inputs {
        for (b, right) in &inputs {
            assert_eq!(
                adapted::levenshtein_scalars(left, right),
                strsim::levenshtein(a, b),
                "{a:?} {b:?}"
            );
        }
    }
    assert_eq!(inputs.len() * inputs.len(), 609_961);
}
