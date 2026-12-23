//! Native reproductions for the mime 0.3.18 findings (MIME-001 .. MIME-008).
//! Each test asserts the *observed* release behaviour; the finding records
//! explain why that behaviour departs from the stated contract.

fn main() {}

use mime::{Mime, MimeIter};

/// MIME-001: an empty subtype is accepted at end of input.
#[test]
fn mime_001_empty_subtype_accepted() {
    let m: Mime = "text/".parse().unwrap();
    assert_eq!(m.type_(), "text");
    assert_eq!(m.subtype().as_str(), "");
    assert_eq!(m.essence_str(), "text/");
    // The same empty subtype is rejected when a parameter list follows.
    assert!("text/;a=b".parse::<Mime>().is_err());
}

/// MIME-002: an empty quoted value is rejected, while `"""` is accepted as a one-quote value.
#[test]
fn mime_002_empty_quoted_value() {
    assert!("text/plain; a=\"\"".parse::<Mime>().is_err());
    let m: Mime = "text/plain; a=\"\"\"".parse().unwrap();
    assert_eq!(m.get_param("a").unwrap().as_str(), "\"");
}

/// MIME-003: an empty unquoted value is accepted only at end of input.
#[test]
fn mime_003_empty_unquoted_value() {
    let m: Mime = "text/plain; a=".parse().unwrap();
    assert_eq!(m.get_param("a").unwrap().as_str(), "");
    assert!("text/plain; a=; b=c".parse::<Mime>().is_err());
}

/// MIME-004: optional whitespace before `;` is rejected after a subtype or a token value.
#[test]
fn mime_004_ows_before_semicolon() {
    assert!("text/plain ; charset=utf-8".parse::<Mime>().is_err());
    assert!("text/plain; a=b ; c=d".parse::<Mime>().is_err());
    // ... but accepted after a quoted value.
    let m: Mime = "text/plain; a=\"b\" ; c=d".parse().unwrap();
    assert_eq!(m.get_param("c").unwrap().as_str(), "d");
}

/// MIME-005: a horizontal tab is accepted neither as optional whitespace nor inside a quoted string.
#[test]
fn mime_005_htab() {
    assert!("text/plain;\tcharset=utf-8".parse::<Mime>().is_err());
    assert!("text/plain; a=\"x\ty\"".parse::<Mime>().is_err());
}

/// MIME-006: a quoted-pair (`\"`) inside a quoted string ends the string early.
#[test]
fn mime_006_quoted_pair() {
    assert!("text/plain; a=\"x\\\"y\"".parse::<Mime>().is_err());
}

/// MIME-007: `Mime == &str` disagrees with parse-then-compare for a value without parameters.
#[test]
fn mime_007_eq_str_inconsistent() {
    let parsed: Mime = "text/plain;".parse().unwrap();
    assert_eq!(parsed, mime::TEXT_PLAIN);
    assert!(mime::TEXT_PLAIN != "text/plain;");
    assert!(parsed != "text/plain;");
    // With parameters the string is parsed first, so formatting differences are ignored.
    assert!(mime::TEXT_PLAIN_UTF_8 == "text/plain;charset=utf-8");
}

/// MIME-008: `MimeIter` splits at any invalid byte and drops a malformed last element.
#[test]
fn mime_008_iterator_splits_at_any_invalid_byte() {
    let items: Vec<Result<String, String>> = MimeIter::new("text/pl@in, text/html")
        .map(|r| r.map(|m| m.to_string()).map_err(|s| s.to_string()))
        .collect();
    assert_eq!(
        items,
        vec![Ok("text/pl".to_string()), Err("in".to_string()), Ok("text/html".to_string())]
    );
    let items: Vec<Result<String, String>> = MimeIter::new("text/html ;level=1, a/b")
        .map(|r| r.map(|m| m.to_string()).map_err(|s| s.to_string()))
        .collect();
    assert_eq!(
        items,
        vec![Ok("text/html".to_string()), Err("level".to_string()), Err("1".to_string()), Ok("a/b".to_string())]
    );
    let items: Vec<Result<String, String>> = MimeIter::new("text/html, invalid")
        .map(|r| r.map(|m| m.to_string()).map_err(|s| s.to_string()))
        .collect();
    assert_eq!(items, vec![Ok("text/html".to_string())]);
    let items: Vec<Result<String, String>> = MimeIter::new("invalid, text/html")
        .map(|r| r.map(|m| m.to_string()).map_err(|s| s.to_string()))
        .collect();
    assert_eq!(items, vec![Err("invalid".to_string()), Ok("text/html".to_string())]);
}
