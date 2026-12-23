//! Differential comparison of mime 0.3.18 release APIs with the adapted
//! byte-level bodies of the Aeneas `adapted` profile.
//!
//! Inputs: (1) every string of at most `MAX_LEN` characters over `ALPHABET`;
//! (2) structured media types built from type/subtype/parameter fragments;
//! (3) the crate's constants and test strings. Complete observable results are
//! compared: parse success/failure and the `Display` of the error (which
//! includes the error kind, byte and position), `as_ref`, `type_`, `subtype`,
//! `suffix`, `essence_str`, the `params()` sequence with each value's case
//! sensitivity, `size_hint` at every step, `get_param`, `Mime == Mime`, `cmp`,
//! `partial_cmp`, `Mime == &str` both ways, `Name == &str` both ways, derived
//! `Name` equality/order, and the complete `MimeIter` item sequence.
//! Agreement is evidence for the release-correspondence obligations only.

use mime::adapted as a;
use mime::{Mime, MimeIter, Name};
use std::cmp::Ordering;

const ALPHABET: [char; 11] = ['a', 'B', '/', '+', ';', '=', ' ', '"', '*', 'é', ','];
const MAX_LEN: usize = 6;

fn strings(max_len: usize, mut f: impl FnMut(&str)) {
    let mut idx: Vec<usize> = Vec::new();
    let mut buf = String::new();
    loop {
        buf.clear();
        for &i in &idx {
            buf.push(ALPHABET[i]);
        }
        f(&buf);
        // next index vector in length-lexicographic order
        let mut k = idx.len();
        loop {
            if k == 0 {
                if idx.len() == max_len {
                    return;
                }
                for x in idx.iter_mut() {
                    *x = 0;
                }
                idx.push(0);
                break;
            }
            k -= 1;
            if idx[k] + 1 < ALPHABET.len() {
                idx[k] += 1;
                break;
            }
            idx[k] = 0;
        }
    }
}

/// Observable view of a release `Name`: its text and whether `==` against
/// an ASCII-case-flipped spelling holds (case insensitivity).
fn name_view(n: &Name) -> (Vec<u8>, bool) {
    let s = n.as_str();
    let flipped: String = s
        .chars()
        .map(|c| if c.is_ascii_lowercase() { c.to_ascii_uppercase() } else { c.to_ascii_lowercase() })
        .collect();
    let insensitive = if flipped != s { *n == flipped.as_str() } else { true };
    (s.as_bytes().to_vec(), insensitive)
}

fn aname_view(n: &a::NameA) -> (Vec<u8>, bool) {
    let has_letter = n.source.iter().any(|b| b.is_ascii_alphabetic());
    (n.source.to_vec(), if has_letter { n.insensitive } else { true })
}

#[derive(Debug, PartialEq)]
struct View {
    as_ref: Vec<u8>,
    type_: Vec<u8>,
    subtype: Vec<u8>,
    suffix: Option<Vec<u8>>,
    essence: Vec<u8>,
    params: Vec<((Vec<u8>, bool), (Vec<u8>, bool))>,
    hints: Vec<(usize, Option<usize>)>,
    get: Vec<Option<Vec<u8>>>,
}

const ATTRS: [&str; 5] = ["charset", "CHARSET", "boundary", "a", "q"];

fn view_release(m: &Mime) -> View {
    let mut params = Vec::new();
    let mut hints = Vec::new();
    let mut it = m.params();
    loop {
        hints.push(it.size_hint());
        match it.next() {
            Some((n, v)) => params.push((name_view(&n), name_view(&v))),
            None => break,
        }
    }
    View {
        as_ref: m.as_ref().as_bytes().to_vec(),
        type_: m.type_().as_str().as_bytes().to_vec(),
        subtype: m.subtype().as_str().as_bytes().to_vec(),
        suffix: m.suffix().map(|s| s.as_str().as_bytes().to_vec()),
        essence: m.essence_str().as_bytes().to_vec(),
        params,
        hints,
        get: ATTRS.iter().map(|k| m.get_param(*k).map(|v| v.as_str().as_bytes().to_vec())).collect(),
    }
}

fn view_adapted(m: &a::MimeA) -> View {
    let mut params = Vec::new();
    let mut hints = Vec::new();
    let mut it = m.params();
    loop {
        hints.push(a::params_size_hint(it));
        let (item, rest) = a::params_next(it);
        it = rest;
        match item {
            Some((n, v)) => params.push((aname_view(&n), aname_view(&v))),
            None => break,
        }
    }
    View {
        as_ref: m.as_ref().to_vec(),
        type_: m.type_().source.to_vec(),
        subtype: m.subtype().source.to_vec(),
        suffix: m.suffix().map(|s| s.source.to_vec()),
        essence: m.essence_str().to_vec(),
        params,
        hints,
        get: ATTRS.iter().map(|k| m.get_param_str(k.as_bytes()).map(|v| v.source.to_vec())).collect(),
    }
}

struct Stats {
    parsed: u64,
    ok: u64,
    pairs: u64,
    iters: u64,
}

fn check_parse(s: &str, st: &mut Stats) -> Option<(Mime, a::MimeA)> {
    st.parsed += 1;
    let r = s.parse::<Mime>();
    let x = a::from_str(s.as_bytes());
    match (r, x) {
        (Ok(m), Ok(am)) => {
            st.ok += 1;
            let (v1, v2) = (view_release(&m), view_adapted(&am));
            assert_eq!(v1, v2, "observables differ for {:?}", s);
            // get_param with a Name argument
            assert_eq!(
                m.get_param(mime::CHARSET).map(|v| v.as_str().as_bytes().to_vec()),
                am.get_param_name(a::CHARSET_A).map(|v| v.source.to_vec()),
                "get_param(CHARSET) differs for {:?}",
                s
            );
            Some((m, am))
        }
        (Err(e1), Err(e2)) => {
            assert_eq!(e1.to_string(), e2.to_string(), "errors differ for {:?}", s);
            None
        }
        (r, x) => panic!("outcome differs for {:?}: {:?} vs {:?}", s, r.is_ok(), x.is_ok()),
    }
}

fn check_iter(s: &str, st: &mut Stats) {
    st.iters += 1;
    let mut it = MimeIter::new(s);
    let mut ai = a::mime_iter_new(s.as_bytes());
    for _ in 0..(s.len() + 3) {
        let r = it.next();
        let (x, rest) = a::mime_iter_next(ai);
        ai = rest;
        match (r, x) {
            (None, None) => return,
            (Some(Ok(m)), Some(Ok(am))) => assert_eq!(view_release(&m), view_adapted(&am), "iter item differs for {:?}", s),
            (Some(Err(e)), Some(Err(ae))) => assert_eq!(e.as_bytes(), ae, "iter error slice differs for {:?}", s),
            _ => panic!("iter outcome differs for {:?}", s),
        }
    }
    panic!("iterator did not end for {:?}", s);
}

fn check_pair(x: &(String, Mime, a::MimeA), y: &(String, Mime, a::MimeA), st: &mut Stats) {
    st.pairs += 1;
    let (s1, m1, a1) = x;
    let (s2, m2, a2) = y;
    assert_eq!(m1 == m2, a::mime_eq(a1, a2), "eq differs {:?} {:?}", s1, s2);
    assert_eq!(m1.cmp(m2), a::mime_cmp(a1, a2), "cmp differs {:?} {:?}", s1, s2);
    assert_eq!(m1.partial_cmp(m2), a::mime_partial_cmp(a1, a2), "partial_cmp differs {:?} {:?}", s1, s2);
    assert_eq!(*m1 == s2.as_str(), a::mime_eq_str(a1, s2.as_bytes()), "Mime==&str differs {:?} {:?}", s1, s2);
    assert_eq!(s2.as_str() == *m1, a::mime_eq_str(a1, s2.as_bytes()), "&str==Mime differs {:?} {:?}", s1, s2);
    // Names: type_ of one against subtype/params of the other
    let n1 = m1.type_();
    let an1 = a1.type_();
    for (n2, an2) in [(m2.type_(), a2.type_()), (m2.subtype(), a2.subtype())] {
        assert_eq!(n1 == n2, a::name_eq(&an1, &an2));
        assert_eq!(n1.cmp(&n2), a::name_cmp(&an1, &an2));
        assert_eq!(n1.partial_cmp(&n2), a::name_partial_cmp(&an1, &an2));
        assert_eq!(n1 == n2.as_str(), a::name_eq_str(&an1, an2.source));
        assert_eq!(n2.as_str() == n1, a::name_eq_str(&an1, an2.source));
    }
}

fn constants() -> Vec<(Mime, a::MimeA)> {
    // (release constant, adapted atom with the same mime_constant! data)
    macro_rules! c {
        ($m:expr, $id:expr, $src:expr, $slash:expr) => {
            ($m, a::atom($id, $src.as_bytes(), $slash, None, None))
        };
        ($m:expr, $id:expr, $src:expr, $slash:expr, $plus:expr) => {
            ($m, a::atom($id, $src.as_bytes(), $slash, $plus, None))
        };
        ($m:expr, $id:expr, $src:expr, $slash:expr, $plus:expr, $semi:expr) => {
            ($m, a::atom($id, $src.as_bytes(), $slash, $plus, Some($semi)))
        };
    }
    vec![
        c!(mime::STAR_STAR, 1, "*/*", 1),
        c!(mime::TEXT_STAR, 2, "text/*", 4),
        c!(mime::TEXT_PLAIN, 3, "text/plain", 4),
        c!(mime::TEXT_PLAIN_UTF_8, 4, "text/plain; charset=utf-8", 4, None, 10),
        c!(mime::TEXT_HTML, 5, "text/html", 4),
        c!(mime::TEXT_HTML_UTF_8, 6, "text/html; charset=utf-8", 4, None, 9),
        c!(mime::TEXT_CSS, 7, "text/css", 4),
        c!(mime::TEXT_CSS_UTF_8, 8, "text/css; charset=utf-8", 4, None, 8),
        c!(mime::TEXT_JAVASCRIPT, 9, "text/javascript", 4),
        c!(mime::TEXT_XML, 10, "text/xml", 4),
        c!(mime::TEXT_EVENT_STREAM, 11, "text/event-stream", 4),
        c!(mime::TEXT_CSV, 12, "text/csv", 4),
        c!(mime::TEXT_CSV_UTF_8, 13, "text/csv; charset=utf-8", 4, None, 8),
        c!(mime::TEXT_TAB_SEPARATED_VALUES, 14, "text/tab-separated-values", 4),
        c!(mime::TEXT_TAB_SEPARATED_VALUES_UTF_8, 15, "text/tab-separated-values; charset=utf-8", 4, None, 25),
        c!(mime::TEXT_VCARD, 16, "text/vcard", 4),
        c!(mime::IMAGE_STAR, 17, "image/*", 5),
        c!(mime::IMAGE_JPEG, 18, "image/jpeg", 5),
        c!(mime::IMAGE_GIF, 19, "image/gif", 5),
        c!(mime::IMAGE_PNG, 20, "image/png", 5),
        c!(mime::IMAGE_BMP, 21, "image/bmp", 5),
        c!(mime::IMAGE_SVG, 22, "image/svg+xml", 5, Some(9)),
        c!(mime::FONT_WOFF, 23, "font/woff", 4),
        c!(mime::FONT_WOFF2, 24, "font/woff2", 4),
        c!(mime::APPLICATION_JSON, 25, "application/json", 11),
        c!(mime::APPLICATION_JAVASCRIPT, 26, "application/javascript", 11),
        c!(mime::APPLICATION_JAVASCRIPT_UTF_8, 27, "application/javascript; charset=utf-8", 11, None, 22),
        c!(mime::APPLICATION_WWW_FORM_URLENCODED, 28, "application/x-www-form-urlencoded", 11),
        c!(mime::APPLICATION_OCTET_STREAM, 29, "application/octet-stream", 11),
        c!(mime::APPLICATION_MSGPACK, 30, "application/msgpack", 11),
        c!(mime::APPLICATION_PDF, 31, "application/pdf", 11),
        c!(mime::MULTIPART_FORM_DATA, 32, "multipart/form-data", 9),
    ]
}

fn main() {
    let mut st = Stats { parsed: 0, ok: 0, pairs: 0, iters: 0 };
    let mut pool: Vec<(String, Mime, a::MimeA)> = Vec::new();

    // (1) exhaustive short strings
    strings(MAX_LEN, |s| {
        let r = check_parse(s, &mut st);
        if s.len() <= 4 {
            check_iter(s, &mut st);
        }
        if let Some((m, am)) = r {
            if pool.len() < 150 && s.len() >= 3 {
                pool.push((s.to_string(), m, am));
            }
        }
    });

    // (2) structured media types
    let types = ["text", "TeXt", "*", "a", "application", "x.y-z", ""];
    let subs = ["plain", "PLAIN", "svg+xml", "a+b+c", "+x", "x+", "*", "event-stream", ""];
    let params = [
        "", ";", "; ", ";  ", "; charset=utf-8", ";charset=utf-8", "; CHARSET=UTF-8", "; charset=\"utf-8\"",
        "; charset=\"UTF-8\"", "; charset=iso-8859-1", "; Charset=BASE64", "; boundary=ABC", "; a=b",
        "; a=", "; a=\"\"", "; a=\"x;y\"", "; a=\"x\" ", "; a=\"x\"  ;", "; a=b ", " ; a=b", "; a=\"é\"",
        "; a=\"x\\\"y\"", "; a=\"\tb\"", "; q=1", "; a=b; a=c", "; charset=utf-8; ", "; charset=utf-8;",
        "; =x", "; a", "; a=\"x", "; a=\"x\"junk", ",text/html", ", text/html", "@x",
    ];
    let mut inputs: Vec<String> = Vec::new();
    for t in &types {
        for s in &subs {
            for p in &params {
                inputs.push(format!("{}/{}{}", t, s, p));
                for q in &params[..12] {
                    inputs.push(format!("{}/{}{}{}", t, s, p, q));
                }
            }
        }
    }
    // (3) constants and test strings
    for (m, _) in constants() {
        inputs.push(m.as_ref().to_string());
        inputs.push(m.as_ref().to_ascii_uppercase());
    }
    for s in [
        "application/json, application/json", "application/json;  ", "application/json, invalid, application/json",
        "é😀text/plain😀application/json", "invalidétext/plain", "text/pl@in, text/html", "a/b;p=\"x\"junk, c/d",
        "multipart/form-data; boundary=--------foobar", "text/plain;charset=\"utf-8\" ; foo=bar", "😀", "éé",
        "text/\r\nplain", "text/plain; charset=\"\r\nutf-8\"", "f o o / bar", "text/", "text/;", "/plain", "*/*",
    ] {
        inputs.push(s.to_string());
    }
    for s in &inputs {
        if let Some((m, am)) = check_parse(s, &mut st) {
            if pool.len() < 400 {
                pool.push((s.clone(), m, am));
            }
        }
        check_iter(s, &mut st);
    }
    // constants: observables, and as atoms in the comparison pool
    for (m, am) in constants() {
        assert_eq!(view_release(&m), view_adapted(&am), "constant differs: {:?}", m.as_ref());
        pool.push((m.as_ref().to_string(), m, am));
    }
    assert_eq!(view_release(&mime::STAR_STAR), view_adapted(&a::star_star()));
    // (4) pairwise relations
    for x in &pool {
        for y in &pool {
            check_pair(x, y, &mut st);
        }
    }
    let _ = Ordering::Equal;
    println!(
        "parsed {} strings ({} accepted), {} iterator inputs, {} ordered pairs: all compared results agree",
        st.parsed, st.ok, st.iters, st.pairs
    );
}
