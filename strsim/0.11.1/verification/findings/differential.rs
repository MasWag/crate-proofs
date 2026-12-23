// Compile this native probe against the unmodified 0.11.1 library.
use std::collections::{BTreeMap, HashMap, VecDeque};

fn words(alphabet: &[char], max_len: usize) -> Vec<String> {
    let mut all = vec![String::new()];
    let mut level = all.clone();
    for _ in 0..max_len {
        level = level
            .iter()
            .flat_map(|prefix| alphabet.iter().map(move |ch| format!("{prefix}{ch}")))
            .collect();
        all.extend(level.iter().cloned());
    }
    all
}

// Full-table prefix recurrence for Levenshtein and restricted (OSA) editing.
fn edit_table(a: &[char], b: &[char], osa: bool) -> usize {
    let mut d = vec![vec![0; b.len() + 1]; a.len() + 1];
    for (i, row) in d.iter_mut().enumerate() {
        row[0] = i;
    }
    for (j, cell) in d[0].iter_mut().enumerate() {
        *cell = j;
    }
    for i in 1..=a.len() {
        for j in 1..=b.len() {
            let insert = d[i][j - 1] + 1;
            let delete = d[i - 1][j] + 1;
            let replace = d[i - 1][j - 1] + usize::from(a[i - 1] != b[j - 1]);
            d[i][j] = insert.min(delete).min(replace);
            if osa && i >= 2 && j >= 2 && a[i - 2] == b[j - 1] && a[i - 1] == b[j - 2] {
                d[i][j] = d[i][j].min(d[i - 2][j - 2] + 1);
            }
        }
    }
    d[a.len()][b.len()]
}

// Explore actual edit scripts in increasing cost. The length cap is generous
// for this finite probe and keeps the search graph finite.
fn edit_graph(start: Vec<char>, alphabet: &[char], cap: usize) -> HashMap<Vec<char>, usize> {
    let mut distances = HashMap::from([(start.clone(), 0)]);
    let mut queue = VecDeque::from([start]);
    while let Some(word) = queue.pop_front() {
        let distance = distances[&word];
        let mut visit = |neighbor: Vec<char>| {
            if let std::collections::hash_map::Entry::Vacant(entry) =
                distances.entry(neighbor.clone())
            {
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

// Match each scalar using a queue of its positions in the second input.
fn jaro_reference(a: &[char], b: &[char]) -> f64 {
    if a.is_empty() && b.is_empty() {
        return 1.0;
    }
    let radius = (a.len().max(b.len()) / 2).saturating_sub(1);
    let mut positions = BTreeMap::<char, VecDeque<usize>>::new();
    for (j, &ch) in b.iter().enumerate() {
        positions.entry(ch).or_default().push_back(j);
    }
    let mut matched_a = Vec::new();
    let mut matched_b = BTreeMap::new();
    for (i, &ch) in a.iter().enumerate() {
        let Some(indices) = positions.get_mut(&ch) else {
            continue;
        };
        while indices
            .front()
            .is_some_and(|&j| j < i.saturating_sub(radius))
        {
            indices.pop_front();
        }
        if indices.front().is_some_and(|&j| j <= i + radius) {
            matched_a.push(ch);
            matched_b.insert(indices.pop_front().unwrap(), ch);
        }
    }
    if matched_a.is_empty() {
        return 0.0;
    }
    let m = matched_a.len();
    let t = matched_a
        .iter()
        .zip(matched_b.values())
        .filter(|(x, y)| x != y)
        .count()
        / 2;
    (m as f64 / a.len() as f64 + m as f64 / b.len() as f64 + (m - t) as f64 / m as f64) / 3.0
}

fn dice(a: &str, b: &str) -> f64 {
    let scalars = |s: &str| -> Vec<char> { s.chars().filter(|ch| !ch.is_whitespace()).collect() };
    let (a, b) = (scalars(a), scalars(b));
    if a == b {
        return 1.0;
    }
    if a.len().min(b.len()) < 2 {
        return 0.0;
    }
    let mut b_pairs: Vec<_> = b.windows(2).collect();
    let mut overlap = 0;
    for pair in a.windows(2) {
        if let Some(position) = b_pairs.iter().position(|&candidate| candidate == pair) {
            b_pairs.swap_remove(position);
            overlap += 1;
        }
    }
    (2 * overlap) as f64 / (a.len() + b.len() - 2) as f64
}

fn main() {
    let alphabet = ['a', 'é', '\u{10ffff}'];
    let inputs = words(&alphabet, 4);
    let mut dice_mismatches = 0;
    for a in &inputs {
        let aa: Vec<_> = a.chars().collect();
        let graph = edit_graph(aa.clone(), &alphabet, 6);
        for b in &inputs {
            let bb: Vec<_> = b.chars().collect();
            let context = || format!("for {a:?}, {b:?}");
            let lh = aa.iter().zip(&bb).filter(|(x, y)| x != y).count();
            let h = if aa.len() == bb.len() {
                Ok(lh)
            } else {
                Err(strsim::StrSimError::DifferentLengthArgs)
            };
            assert_eq!(strsim::hamming(a, b), h, "{}", context());
            assert_eq!(strsim::generic_hamming(&aa, &bb), h, "{}", context());
            let lev = edit_table(&aa, &bb, false);
            assert_eq!(strsim::levenshtein(a, b), lev, "{}", context());
            assert_eq!(strsim::generic_levenshtein(&aa, &bb), lev, "{}", context());
            assert_eq!(
                strsim::osa_distance(a, b),
                edit_table(&aa, &bb, true),
                "{}",
                context()
            );
            let dl = graph[&bb];
            assert_eq!(strsim::damerau_levenshtein(a, b), dl, "{}", context());
            assert_eq!(
                strsim::generic_damerau_levenshtein(&aa, &bb),
                dl,
                "{}",
                context()
            );
            let normalize = |d| {
                let len = aa.len().max(bb.len());
                if len == 0 {
                    1.0
                } else {
                    1.0 - d as f64 / len as f64
                }
            };
            assert_eq!(
                strsim::normalized_levenshtein(a, b),
                normalize(lev),
                "{}",
                context()
            );
            assert_eq!(
                strsim::normalized_damerau_levenshtein(a, b),
                normalize(dl),
                "{}",
                context()
            );
            let j = jaro_reference(&aa, &bb);
            assert_eq!(strsim::jaro(a, b), j, "{}", context());
            assert_eq!(strsim::generic_jaro(&aa, &bb), j, "{}", context());
            let prefix = aa
                .iter()
                .zip(&bb)
                .take(4)
                .take_while(|(x, y)| x == y)
                .count();
            let jw = if j > 0.7 {
                j + 0.1 * prefix as f64 * (1.0 - j)
            } else {
                j
            };
            assert_eq!(strsim::jaro_winkler(a, b), jw, "{}", context());
            assert_eq!(strsim::generic_jaro_winkler(&aa, &bb), jw, "{}", context());
            assert!(
                (0.0..=1.0).contains(&j) && (0.0..=1.0).contains(&jw),
                "{}",
                context()
            );
            if strsim::sorensen_dice(a, b) != dice(a, b) {
                dice_mismatches += 1;
            }
        }
    }
    let ascii_whitespace_inputs = words(&['a', 'b', ' '], 4);
    for a in &ascii_whitespace_inputs {
        for b in &ascii_whitespace_inputs {
            assert_eq!(strsim::sorensen_dice(a, b), dice(a, b), "for {a:?}, {b:?}");
        }
    }

    // The non-ASCII character map must grow and resolve existing entries.
    let a: Vec<_> = (0..96)
        .map(|i| char::from_u32(256 + 512 * i).unwrap())
        .collect();
    let mut b = a.clone();
    b.reverse();
    let a_string: String = a.iter().collect();
    let b_string: String = b.iter().collect();
    assert_eq!(
        strsim::damerau_levenshtein(&a_string, &b_string),
        strsim::generic_damerau_levenshtein(&a, &b)
    );

    println!("{} ordered pairs per alphabet", inputs.len().pow(2));
    println!("{dice_mismatches} Unicode Dice disagreements");
    println!("All other comparisons passed");
}
