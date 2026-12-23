// Indexed scalar-slice specialization of strsim 0.11.1 generic_levenshtein.
// The single cache, row boundaries, and update order match the release.
pub fn levenshtein_scalars(a: &[char], b: &[char]) -> usize {
    let b_len = b.len();
    let mut cache = Vec::new();
    let mut k = 0;
    while k < b_len {
        k += 1;
        cache.push(k);
    }

    let mut result = b_len;
    let mut i = 0;
    while i < a.len() {
        let a_elem = a[i];
        result = i + 1;
        let mut distance_b = i;
        let mut j = 0;
        while j < b_len {
            let b_elem = b[j];
            let cost = if a_elem != b_elem { 1 } else { 0 };
            let distance_a = distance_b + cost;
            distance_b = cache[j];
            let insertion = result + 1;
            let deletion = distance_b + 1;
            let previous = if distance_a <= deletion { distance_a } else { deletion };
            result = if insertion <= previous { insertion } else { previous };
            cache[j] = result;
            j += 1;
        }
        i += 1;
    }
    result
}
