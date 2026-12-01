// Indexed scalar-slice specialization of strsim 0.11.1 osa_distance.
fn initial_rows(b_len: usize) -> (Vec<usize>, Vec<usize>, Vec<usize>) {
    let width = b_len + 1;
    let mut prev_two_distances = Vec::new();
    let mut prev_distances = Vec::new();
    let mut curr_distances = Vec::new();
    let mut k = 0;
    while k < width {
        prev_two_distances.push(k);
        prev_distances.push(k);
        curr_distances.push(0);
        k += 1;
    }
    (prev_two_distances, prev_distances, curr_distances)
}

fn min_distance(x: usize, y: usize) -> usize {
    if x <= y {
        x
    } else {
        y
    }
}

fn with_transposition(
    a: &[char],
    b: &[char],
    prev_two_distances: &Vec<usize>,
    i: usize,
    j: usize,
    a_char: char,
    b_char: char,
    ordinary: usize,
) -> usize {
    if i > 0 && j > 0 && a_char != b_char && a_char == b[j - 1] && b_char == a[i - 1] {
        min_distance(ordinary, prev_two_distances[j - 1] + 1)
    } else {
        ordinary
    }
}

pub fn osa_distance_scalars(a: &[char], b: &[char]) -> usize {
    let b_len = b.len();
    let (mut prev_two_distances, mut prev_distances, mut curr_distances) = initial_rows(b_len);

    let mut i = 0;
    while i < a.len() {
        let a_char = a[i];
        let next_i = i + 1;
        curr_distances[0] = next_i;
        let mut j = 0;
        while j < b_len {
            let b_char = b[j];
            let next_j = j + 1;
            let cost = if a_char != b_char { 1 } else { 0 };
            let ordinary = min_distance(
                curr_distances[j] + 1,
                min_distance(prev_distances[next_j] + 1, prev_distances[j] + cost),
            );
            let distance =
                with_transposition(a, b, &prev_two_distances, i, j, a_char, b_char, ordinary);
            curr_distances[next_j] = distance;
            j = next_j;
        }
        let reused = prev_two_distances;
        prev_two_distances = prev_distances;
        prev_distances = curr_distances;
        curr_distances = reused;
        i = next_i;
    }
    prev_distances[b_len]
}
