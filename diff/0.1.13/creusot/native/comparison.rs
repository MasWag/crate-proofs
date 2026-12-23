use diff::Result::{self, Both, Left, Right};

fn convert<T>(items: Vec<adapted::Result<T>>) -> Vec<Result<T>> {
    items
        .into_iter()
        .map(|item| match item {
            adapted::Result::Both(x, y) => Both(x, y),
            adapted::Result::Left(x) => Left(x),
            adapted::Result::Right(y) => Right(y),
        })
        .collect()
}
// Brute force all subsequences of a and check membership in b by greedy scan.
fn optimal(a: &[u8], b: &[u8]) -> usize {
    (0usize..1 << a.len())
        .filter(|mask| {
            let mut it = b.iter();
            a.iter()
                .enumerate()
                .all(|(k, x)| mask & (1 << k) == 0 || it.any(|y| x == y))
        })
        .map(|m| m.count_ones() as usize)
        .max()
        .unwrap()
}
fn words(alphabet: &[char], n: usize) -> Vec<String> {
    let mut v = vec![String::new()];
    let mut start = 0;
    for _ in 0..n {
        let end = v.len();
        for i in start..end {
            for &c in alphabet {
                let mut w = v[i].clone();
                w.push(c);
                v.push(w)
            }
        }
        start = end;
    }
    v
}
fn main() {
    let binary = words(&['0', '1'], 6);
    for a in &binary {
        for b in &binary {
            let (l, r) = (a.as_bytes(), b.as_bytes());
            let actual = diff::slice(l, r);
            let actual_diff = convert(adapted::slice(l, r));
            assert_eq!(actual, actual_diff);
            for actual in [actual, actual_diff] {
                let (mut i, mut j, mut matches) = (0, 0, 0);
                for op in actual {
                    let (left, right) = match op {
                        Left(x) => (Some(x), None),
                        Right(y) => (None, Some(y)),
                        Both(x, y) => {
                            assert_eq!(x, y);
                            matches += 1;
                            (Some(x), Some(y))
                        }
                    };
                    if let Some(x) = left {
                        assert!(std::ptr::eq(x, &l[i]));
                        i += 1
                    }
                    if let Some(y) = right {
                        assert!(std::ptr::eq(y, &r[j]));
                        j += 1
                    }
                }
                assert_eq!((i, j, matches), (l.len(), r.len(), optimal(l, r)));
            }
        }
    }
    let mut texts = words(&['a', '\r', '\n', 'é', '🦀'], 3);
    texts.extend(
        [
            "\r\n\r\n",
            "\0\n🦀\r\nx\r",
            "a\r\nb\r\nc",
            "👩‍💻",
            "e\u{301}",
            "a\na\na\n",
            "\n\n\n\n",
        ]
        .map(str::to_owned),
    );
    for a in &texts {
        for b in &texts {
            let chars = convert(adapted::chars(a, b));
            assert_eq!(chars, diff::chars(a, b));
            let mut l = String::new();
            let mut r = String::new();
            for item in chars {
                match item {
                    Left(x) => l.push(x),
                    Right(y) => r.push(y),
                    Both(x, y) => {
                        assert_eq!(x, y);
                        l.push(x);
                        r.push(y);
                    }
                }
            }
            assert_eq!((&l, &r), (a, b));
            let lines = convert(adapted::lines(a, b));
            assert_eq!(lines, diff::lines(a, b));
            let (mut l, mut r) = (vec![], vec![]);
            for item in lines {
                match item {
                    Left(x) => l.push(x),
                    Right(y) => r.push(y),
                    Both(x, y) => {
                        assert_eq!(x, y);
                        l.push(x);
                        r.push(y);
                    }
                }
            }
            assert_eq!(l.join("\n"), a.replace("\r\n", "\n"));
            assert_eq!(r.join("\n"), b.replace("\r\n", "\n"));
        }
    }
    println!(
        "{} slice pairs and {} text pairs each for chars and lines",
        binary.len().pow(2),
        texts.len().pow(2)
    );
}
