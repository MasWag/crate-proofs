use std::fmt;

macro_rules! runtime {
    ($module:ident, $crate_name:ident) => {
        mod $module {
            use $crate_name::*;

            pub fn owned(input: &str) -> [String; 8] {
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

            pub fn display<T>(
                input: &str,
                mut format: impl FnMut(&dyn std::fmt::Display) -> T,
            ) -> [T; 8] {
                [
                    format(&AsSnakeCase(input)),
                    format(&AsKebabCase(input)),
                    format(&AsShoutySnakeCase(input)),
                    format(&AsShoutyKebabCase(input)),
                    format(&AsTitleCase(input)),
                    format(&AsTrainCase(input)),
                    format(&AsUpperCamelCase(input)),
                    format(&AsLowerCamelCase(input)),
                ]
            }
        }
    };
}

runtime!(release, release_heck);
runtime!(derived, derived_heck);

fn compare(input: &str) {
    let expected = release::owned(input);
    assert_eq!(derived::owned(input), expected, "owned {input:?}");
    assert_eq!(
        release::display(input, |case| case.to_string()),
        expected,
        "release display {input:?}"
    );
    assert_eq!(
        derived::display(input, |case| case.to_string()),
        expected,
        "derived display {input:?}"
    );
}

fn format_until_budget(case: &dyn fmt::Display, budget: usize) -> (String, fmt::Result) {
    struct Sink {
        prefix: String,
        budget: usize,
        failed: bool,
    }

    impl fmt::Write for Sink {
        fn write_str(&mut self, chunk: &str) -> fmt::Result {
            assert!(
                !self.failed,
                "formatter called the sink again after failure"
            );
            if chunk.len() > self.budget - self.prefix.len() {
                self.failed = true;
                return Err(fmt::Error);
            }
            self.prefix.push_str(chunk);
            Ok(())
        }
    }

    let mut sink = Sink {
        prefix: String::new(),
        budget,
        failed: false,
    };
    let result = fmt::write(&mut sink, format_args!("{case}"));
    assert_eq!(result.is_err(), sink.failed);
    (sink.prefix, result)
}

fn compare_formatter(input: &str) {
    let max_bytes = release::owned(input).iter().map(String::len).max().unwrap();
    for budget in 0..=max_bytes {
        assert_eq!(
            release::display(input, |case| format_until_budget(case, budget)),
            derived::display(input, |case| format_until_budget(case, budget)),
            "formatter {input:?}, byte budget {budget}"
        );
    }
}

fn main() {
    let mut ascii_count = 0;
    let alphabet = [b'a', b'b', b'A', b'B', b'1', b'_', b'/'];
    for len in 0..=5 {
        for mut value in 0..alphabet.len().pow(len) {
            let mut input = String::new();
            for _ in 0..len {
                input.push(char::from(alphabet[value % alphabet.len()]));
                value /= alphabet.len();
            }
            compare(&input);
            ascii_count += 1;
        }
    }

    let mut scalar_count = 0;
    for scalar in (0..=0x10_FFFF).filter_map(char::from_u32) {
        let mut bytes = [0; 4];
        compare(scalar.encode_utf8(&mut bytes));
        scalar_count += 1;
    }

    let fixtures = [
        "",
        "---\0_🦀",
        " XML2Http🦀Request__ ",
        "ASCII12dEEf456FOO",
        "1Ab",
        "a1Ab",
        "İ/ß/中文",
        "αΣ/ΟΣ/Σ",
        "AΣ1 Σ1 Σ",
        "ǆǅǄ-aǅZ",
        "e\u{301}x--éX",
        "İﬄ\u{304}ß",
        "𐐀𐐨𐐀𐐨",
        "𐐨𝟙𐐀-ı",
        "a\u{345}Σb",
    ];
    for input in fixtures {
        compare(input);
        compare_formatter(input);
    }

    // Cross product of text classes at multibyte positions, including neutral
    // alphanumeric characters before and after cased letters.
    let symbols = ['é', 'É', 'Σ', 'ǅ', '中', '𝟙', '𐐀', '𐐨', '\u{301}', '—'];
    let mut unicode_count = 0;
    for left in symbols {
        for middle in symbols {
            for right in symbols {
                let input: String = [left, middle, right].into_iter().collect();
                compare(&input);
                unicode_count += 1;
            }
        }
    }

    println!(
        "Release and derived native results agree for {ascii_count} ASCII inputs, \
         {scalar_count} single scalars, {unicode_count} three-scalar combinations, \
         and {} formatter fixtures across eight APIs.",
        fixtures.len()
    );
}
