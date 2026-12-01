use heck::*;
use std::fmt;

fn owned_cases(input: &str) -> [String; 8] {
    [
        input.to_snake_case(),
        input.to_kebab_case(),
        input.to_shouty_snake_case(),
        input.to_shouty_kebab_case(),
        input.to_title_case(),
        input.to_train_case(),
        input.to_upper_camel_case(),
        input.to_lower_camel_case(),
    ]
}

fn display_cases(input: &str) -> [String; 8] {
    [
        AsSnakeCase(input).to_string(),
        AsKebabCase(input).to_string(),
        AsShoutySnakeCase(input).to_string(),
        AsShoutyKebabCase(input).to_string(),
        AsTitleCase(input).to_string(),
        AsTrainCase(input).to_string(),
        AsUpperCamelCase(input).to_string(),
        AsLowerCamelCase(input).to_string(),
    ]
}

// Recover the previous cased letter directly from the ASCII word prefix.
fn ascii_words(input: &str) -> Vec<&str> {
    let mut words = Vec::new();
    for run in input.split(|c: char| !c.is_ascii_alphanumeric()) {
        if run.is_empty() {
            continue;
        }

        let mut start = 0;
        for (i, current) in run.bytes().enumerate().skip(1) {
            if !current.is_ascii_uppercase() {
                continue;
            }
            let previous = run.as_bytes()[start..i]
                .iter()
                .rev()
                .find(|c| c.is_ascii_alphabetic());
            let next = run.as_bytes().get(i + 1);
            let lower_to_upper = previous.map_or(false, |c| c.is_ascii_lowercase());
            let acronym_end = previous.map_or(false, |c| c.is_ascii_uppercase())
                && next.map_or(false, |c| c.is_ascii_lowercase());
            if lower_to_upper || acronym_end {
                words.push(&run[start..i]);
                start = i;
            }
        }
        words.push(&run[start..]);
    }
    words
}

fn expected_ascii_cases(input: &str) -> [String; 8] {
    let words = ascii_words(input);
    let lower: Vec<_> = words.iter().map(|word| word.to_ascii_lowercase()).collect();
    let upper: Vec<_> = words.iter().map(|word| word.to_ascii_uppercase()).collect();
    let capitalized: Vec<_> = lower
        .iter()
        .cloned()
        .map(|mut word| {
            word[..1].make_ascii_uppercase();
            word
        })
        .collect();
    let mut lower_camel = capitalized.clone();
    if let (Some(first), Some(first_lower)) = (lower_camel.first_mut(), lower.first()) {
        first.clone_from(first_lower);
    }
    [
        lower.join("_"),
        lower.join("-"),
        upper.join("_"),
        upper.join("-"),
        capitalized.join(" "),
        capitalized.join("-"),
        capitalized.concat(),
        lower_camel.concat(),
    ]
}

#[test]
fn ascii_differential_and_wrappers() {
    let alphabet = [b'a', b'b', b'A', b'B', b'1', b'_', b'/'];
    for len in 0..=5 {
        for mut value in 0..alphabet.len().pow(len) {
            let mut input = String::new();
            for _ in 0..len {
                input.push(char::from(alphabet[value % alphabet.len()]));
                value /= alphabet.len();
            }
            let owned = owned_cases(&input);
            assert_eq!(owned, expected_ascii_cases(&input), "{input:?}");
            assert_eq!(owned, display_cases(&input), "{input:?}");
        }
    }
}

#[test]
fn unicode_and_acronym_outputs() {
    for (input, expected) in [
        (
            " XML2Http🦀Request__ ",
            [
                "xml2_http_request",
                "xml2-http-request",
                "XML2_HTTP_REQUEST",
                "XML2-HTTP-REQUEST",
                "Xml2 Http Request",
                "Xml2-Http-Request",
                "Xml2HttpRequest",
                "xml2HttpRequest",
            ],
        ),
        (
            "İ/ß/中文",
            [
                "i\u{307}_ß_中文",
                "i\u{307}-ß-中文",
                "İ_SS_中文",
                "İ-SS-中文",
                "İ SS 中文",
                "İ-SS-中文",
                "İSS中文",
                "i\u{307}SS中文",
            ],
        ),
        (
            "αΣ/ΟΣ/Σ",
            [
                "α_ς_ος_ς",
                "α-ς-ος-ς",
                "Α_Σ_ΟΣ_Σ",
                "Α-Σ-ΟΣ-Σ",
                "Α Σ Ος Σ",
                "Α-Σ-Ος-Σ",
                "ΑΣΟςΣ",
                "αΣΟςΣ",
            ],
        ),
        (
            "e\u{301}x--éX",
            [
                "e_x_é_x", "e-x-é-x", "E_X_É_X", "E-X-É-X", "E X É X", "E-X-É-X", "EXÉX", "eXÉX",
            ],
        ),
    ] {
        assert_eq!(owned_cases(input), expected, "{input:?}");
        assert_eq!(display_cases(input), expected, "{input:?}");
        assert_eq!(owned_cases(&format!("🦀--{input}—\n")), expected);
    }
}

#[test]
fn compatibility_aliases() {
    let input = "XMLHttp/İß/αΣ";
    assert_eq!(input.to_snek_case(), input.to_snake_case());
    assert_eq!(input.to_pascal_case(), input.to_upper_camel_case());
    assert_eq!(AsSnekCase(input).to_string(), input.to_snake_case());
    assert_eq!(
        AsShoutySnekCase(input).to_string(),
        input.to_shouty_snake_case()
    );
    assert_eq!(AsPascalCase(input).to_string(), input.to_upper_camel_case());
}

#[test]
fn formatter_errors_propagate_for_each_wrapper() {
    struct StopAfter {
        remaining: usize,
        failed: bool,
    }

    impl fmt::Write for StopAfter {
        fn write_str(&mut self, chunk: &str) -> fmt::Result {
            assert!(!self.failed, "wrapper wrote after the first error");
            if chunk.len() > self.remaining {
                self.failed = true;
                return Err(fmt::Error);
            }
            self.remaining -= chunk.len();
            Ok(())
        }
    }

    // Fail successively inside a word and at later output. No assumption on
    // how a wrapper divides its output into writes.
    let input = "Äß-XML2Http";
    let wrappers: [&dyn fmt::Display; 8] = [
        &AsSnakeCase(input),
        &AsKebabCase(input),
        &AsShoutySnakeCase(input),
        &AsShoutyKebabCase(input),
        &AsTitleCase(input),
        &AsTrainCase(input),
        &AsUpperCamelCase(input),
        &AsLowerCamelCase(input),
    ];
    for (wrapper, expected) in wrappers.into_iter().zip(owned_cases(input)) {
        for remaining in 0..=expected.len() {
            let mut sink = StopAfter {
                remaining,
                failed: false,
            };
            let result = fmt::write(&mut sink, format_args!("{wrapper}"));
            assert_eq!(result.is_ok(), remaining == expected.len());
            assert_eq!(sink.failed, remaining < expected.len());
        }
    }
}
