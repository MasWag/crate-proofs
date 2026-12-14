// Test-only orchestration of the extracted pieces. The driver itself is not proved.
use adapted::{
    dp::{fill_cell, Vec2},
    prefix::common_run,
    trace::{newline_sentinel, traceback_step, Move},
};
use diff::Result::{self, Both, Left, Right};

fn driver<T: Copy + Eq>(a: &[T], b: &[T]) -> Vec<Result<T>> {
    let p = common_run(&a.iter().zip(b).map(|(x, y)| x == y).collect::<Vec<_>>());
    let s = common_run(
        &a[p..]
            .iter()
            .rev()
            .zip(b[p..].iter().rev())
            .map(|(x, y)| x == y)
            .collect::<Vec<_>>(),
    );
    let (mut i, mut j) = (a.len() - p - s, b.len() - p - s);
    let mut t = Vec2::new(0u32, [i + 1, j + 1]);
    for x in 0..i {
        for y in 0..j {
            fill_cell(&mut t, x, y, a[p + x] == b[p + y]);
        }
    }
    let mut v: Vec<_> = (0..p).map(|k| Both(a[k], b[k])).collect();
    loop {
        let (m, x, y) = traceback_step(
            i,
            j,
            *t.get([i, j]),
            *t.get([i, j.saturating_sub(1)]),
            *t.get([i.saturating_sub(1), j]),
        );
        if m == Move::Done {
            assert_eq!((i, j), (0, 0));
            break;
        }
        assert!(x + y < i + j);
        v.push(match m {
            Move::Left => Left(a[p + x]),
            Move::Right => Right(b[p + y]),
            Move::Both => Both(a[p + x], b[p + y]),
            Move::Done => unreachable!(),
        });
        (i, j) = (x, y);
    }
    v[p..].reverse();
    v.extend((0..s).map(|k| Both(a[a.len() - s + k], b[b.len() - s + k])));
    v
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
            let x: Vec<_> = l.iter().collect();
            let y: Vec<_> = r.iter().collect();
            assert_eq!(actual, driver(&x, &y));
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
    let texts = words(&['a', '\r', '\n', 'é', '🦀'], 3);
    for a in &texts {
        for b in &texts {
            assert_eq!(
                diff::chars(a, b),
                driver(
                    &a.chars().collect::<Vec<_>>(),
                    &b.chars().collect::<Vec<_>>()
                )
            );
            let mut v = driver(
                &a.lines().collect::<Vec<_>>(),
                &b.lines().collect::<Vec<_>>(),
            );
            match newline_sentinel(a.bytes().last(), b.bytes().last()) {
                Move::Done => (),
                Move::Left => v.push(Left("")),
                Move::Right => v.push(Right("")),
                Move::Both => v.push(Both("", "")),
            }
            assert_eq!(diff::lines(a, b), v);
        }
    }
    println!(
        "{} slice pairs, {} text pairs for each of chars and lines",
        binary.len().pow(2),
        texts.len().pow(2)
    );
}
