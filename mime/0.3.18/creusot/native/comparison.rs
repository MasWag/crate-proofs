//! Native comparison of the locked mime 0.3.18 release (`release`) with the
//! Creusot verification copy (`adapted`). Finite evidence only.
extern crate adapted;
extern crate release;

const ALPHABET: [char; 12] = ['a', 'B', '/', '+', ';', '=', ' ', '"', '*', 'é', ',', '\t'];
const MAX_LEN: usize = 5;

fn obs_r(m: &release::Mime) -> String {
    let ps: Vec<String> = m.params().map(|(n, v)| format!("{}={}", n.as_str(), v.as_str())).collect();
    format!("{}|{}|{}|{:?}|{}|{:?}|{:?}", m.as_ref(), m.type_().as_str(), m.subtype().as_str(),
        m.suffix().map(|s| s.as_str().to_string()), m.essence_str(), ps, m.params().size_hint())
}

fn obs_a(m: &adapted::Mime) -> String {
    let ps: Vec<String> = m.params().map(|(n, v)| format!("{}={}", n.as_str(), v.as_str())).collect();
    format!("{}|{}|{}|{:?}|{}|{:?}|{:?}", m.as_ref(), m.type_().as_str(), m.subtype().as_str(),
        m.suffix().map(|s| s.as_str().to_string()), m.essence_str(), ps, m.params().size_hint())
}

fn check(s: &str) -> u64 {
    let r = s.parse::<release::Mime>().map(|m| obs_r(&m)).map_err(|e| e.to_string());
    let a = s.parse::<adapted::Mime>().map(|m| obs_a(&m)).map_err(|e| e.to_string());
    assert_eq!(r, a, "parse differs for {:?}", s);
    let ri: Vec<Result<String, String>> = release::MimeIter::new(s).take(64).map(|x| x.map(|m| obs_r(&m)).map_err(|e| e.to_string())).collect();
    let ai: Vec<Result<String, String>> = adapted::MimeIter::new(s).take(64).map(|x| x.map(|m| obs_a(&m)).map_err(|e| e.to_string())).collect();
    assert_eq!(ri, ai, "iterator differs for {:?}", s);
    if let (Ok(m1), Ok(m2)) = (s.parse::<release::Mime>(), s.parse::<adapted::Mime>()) {
        for t in ["text/plain", "TEXT/PLAIN", "text/plain;", "a/b; p=x", "*/*"] {
            assert_eq!(m1 == t, m2 == t, "Mime == &str differs for {:?} {:?}", s, t);
            assert_eq!(m1.type_() == t, m2.type_() == t);
        }
        assert_eq!(m1.get_param("charset").map(|v| v.as_str().to_string()), m2.get_param("charset").map(|v| v.as_str().to_string()));
        return 1;
    }
    0
}

fn main() {
    let mut idx: Vec<usize> = Vec::new();
    let (mut total, mut ok) = (0u64, 0u64);
    loop {
        let s: String = idx.iter().map(|&i| ALPHABET[i]).collect();
        ok += check(&s);
        total += 1;
        let mut k = idx.len();
        loop {
            if k == 0 {
                if idx.len() == MAX_LEN {
                    let extra = ["text/plain; charset=utf-8", "TEXT/PLAIN; CHARSET=\"UTF-8\"; foo=BAR", "image/svg+xml",
                        "a/b;p=\"x;y\";q=z", "é😀text/plain😀application/json", "text/pl@in, text/html",
                        "multipart/form-data; boundary=ABC", "text/event-stream;  ", "a/b+"];
                    for s in extra.iter() { ok += check(s); total += 1; }
                    println!("compared {} inputs ({} accepted): all observables agree", total, ok);
                    return;
                }
                for x in idx.iter_mut() { *x = 0; }
                idx.push(0);
                break;
            }
            k -= 1;
            if idx[k] + 1 < ALPHABET.len() { idx[k] += 1; break; }
            idx[k] = 0;
        }
    }
}
