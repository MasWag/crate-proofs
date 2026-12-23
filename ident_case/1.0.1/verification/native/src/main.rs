//! Native reproducers for the ident_case 1.0.1 findings. Each test exercises the
//! unchanged crates.io release restored in `.work/source`. These are ordinary
//! tests, separate from the formal proofs.
use ident_case::RenameRule;
use std::panic::catch_unwind;
use std::str::FromStr;

fn variant_panics(rule: RenameRule, input: &str) -> bool {
    let input = input.to_owned();
    catch_unwind(move || rule.apply_to_variant(input)).is_err()
}

fn field_panics(rule: RenameRule, input: &str) -> bool {
    let input = input.to_owned();
    catch_unwind(move || rule.apply_to_field(input)).is_err()
}

fn quiet() {
    std::panic::set_hook(Box::new(|_| {}));
}

/// IDENTCASE-001: CamelCase on an empty string panics (upstream #6, fixed by #7 after 1.0.1).
#[test]
fn camel_case_empty_input_panics() {
    quiet();
    assert!(variant_panics(RenameRule::CamelCase, ""));
    assert!(field_panics(RenameRule::CamelCase, ""));
    for rule in [RenameRule::None, RenameRule::LowerCase, RenameRule::PascalCase, RenameRule::SnakeCase,
                 RenameRule::ScreamingSnakeCase, RenameRule::KebabCase] {
        assert!(!variant_panics(rule, ""));
        assert!(!field_panics(rule, ""));
    }
}

/// IDENTCASE-002: CamelCase panics when the first character is not ASCII.
#[test]
fn camel_case_non_ascii_first_char_panics() {
    quiet();
    for input in ["Élan", "ÄrgerÜber", "Ωmega", "日本", "😀Smile"] {
        assert!(variant_panics(RenameRule::CamelCase, input), "variant {:?}", input);
    }
    for input in ["élan", "ärger_über", "ωmega", "日本", "😀_smile"] {
        assert!(field_panics(RenameRule::CamelCase, input), "field {:?}", input);
    }
    // Controls: an ASCII first character with non-ASCII later characters works.
    assert_eq!(RenameRule::CamelCase.apply_to_variant("AÉ"), "aÉ");
    assert_eq!(RenameRule::CamelCase.apply_to_field("a_élan"), "aélan");
    // The other rules accept the same inputs.
    assert_eq!(RenameRule::PascalCase.apply_to_field("élan"), "élan");
    assert_eq!(RenameRule::SnakeCase.apply_to_variant("Élan"), "Élan");
}

/// IDENTCASE-002 (second case): CamelCase.apply_to_field panics for fields made only of underscores,
/// which upstream #7's empty-string guard does not cover.
#[test]
fn camel_case_underscore_only_field_panics() {
    quiet();
    for input in ["_", "__", "___"] {
        assert!(field_panics(RenameRule::CamelCase, input), "field {:?}", input);
        assert_eq!(RenameRule::PascalCase.apply_to_field(input), "");
    }
    assert_eq!(RenameRule::CamelCase.apply_to_field("_a"), "a");
}

/// IDENTCASE-003: non-ASCII uppercase letters start a new word in the snake-based
/// variant rules but are not lowercased (and ScreamingSnakeCase does not uppercase
/// non-ASCII lowercase letters), so the output is not in the requested case.
#[test]
fn snake_case_variant_keeps_non_ascii_uppercase() {
    assert_eq!(RenameRule::SnakeCase.apply_to_variant("CaféÉtoile"), "café_Étoile");
    assert_eq!(RenameRule::KebabCase.apply_to_variant("CaféÉtoile"), "café-Étoile");
    assert_eq!(RenameRule::ScreamingSnakeCase.apply_to_variant("CaféÉtoile"), "CAFé_ÉTOILE");
    assert_eq!(RenameRule::LowerCase.apply_to_variant("Étoile"), "Étoile");
    assert_eq!(RenameRule::PascalCase.apply_to_field("élan_vital"), "élanVital");
    // ASCII control: fully converted.
    assert_eq!(RenameRule::SnakeCase.apply_to_variant("CafeEtoile"), "cafe_etoile");
}

/// Observation (no finding): `from_str` accepts exactly six spellings; none yields `None`.
#[test]
fn from_str_accepts_exact_spellings() {
    let accepted = [("lowercase", RenameRule::LowerCase), ("PascalCase", RenameRule::PascalCase),
                    ("camelCase", RenameRule::CamelCase), ("snake_case", RenameRule::SnakeCase),
                    ("SCREAMING_SNAKE_CASE", RenameRule::ScreamingSnakeCase), ("kebab-case", RenameRule::KebabCase)];
    for (s, r) in accepted {
        assert_eq!(RenameRule::from_str(s), Ok(r));
    }
    for s in ["", "none", "None", "Lowercase", "snake-case", "kebab_case", "UPPERCASE", " lowercase"] {
        assert_eq!(RenameRule::from_str(s), Err(()));
    }
}

fn main() {}
