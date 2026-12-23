# Local issue drafts

These drafts have not been submitted. The first two use the generic bug-report template; the third uses the feature-request template to ask for clarification without presuming the intended contract.

## Signed hexadecimal output cannot be parsed back

### Description

With signed backing storage, `parser::to_writer` can format retained high bits as hexadecimal that `parser::from_str` rejects. The formatting documentation describes conversion to and from strings, and the parser documentation says unknown bits are retained.

### Steps to Reproduce

With `bitflags = "=2.13.2"`, run:

```rust
use bitflags::{bitflags, parser};

bitflags! {
    struct Flags: i8 { const LOW = 1; }
}

fn main() {
    let flags = Flags::from_bits_retain(i8::MIN);
    let mut text = String::new();
    parser::to_writer(&flags, &mut text).unwrap();
    assert_eq!(text, "0x80");
    assert_eq!(parser::from_str::<Flags>(&text).unwrap().bits(), flags.bits());
}
```

### Expected Behavior

The formatted value parses back to the original bits, including the retained high bit.

### Actual Behavior

The final assertion panics because parsing returns `invalid hex flag`.

### Environment

bitflags 2.13.2.

### Screenshots/Logs

The error is `invalid hex flag`.

### Additional Context

The signed hexadecimal formatter writes two's-complement digits, while signed radix parsing rejects `80` as an `i8` magnitude. The same signed implementations are generated for other signed widths. Human-readable Serde uses these text routines.

## Empty renamed flag contradicts inherent from_name documentation

### Description

A flag can be renamed to an empty string, after which the generated inherent `from_name("")` returns that flag even though its documentation says an empty input returns `None`. The `Flags` trait's `from_name` returns `None` for the same input.

### Steps to Reproduce

With `bitflags = "=2.13.2"`, run:

```rust
use bitflags::bitflags;

bitflags! {
    struct Flags: u8 {
        #[bitflags(flag_name = "")]
        const EMPTY_NAME = 1;
    }
}

fn main() {
    assert!(<Flags as bitflags::Flags>::from_name("").is_none());
    assert!(Flags::from_name("").is_none());
}
```

### Expected Behavior

The inherent lookup returns `None` for empty input, as documented.

### Actual Behavior

The second assertion fails: the inherent method returns the flag with bits `1`.

### Environment

bitflags 2.13.2.

### Screenshots/Logs

The second assertion fails.

### Additional Context

The discrepancy concerns direct name lookup; the text parser handles empty input separately.

## Clarify evaluation of bitflags_match input expressions

### Summary

Please clarify whether `bitflags_match!` intends to evaluate its input once like Rust `match`, or once per reached non-wildcard arm and zero times for a wildcard-only match.

### Motivation

The documentation presents the macro as an alternative to `match` and describes ordered equality checks and an `if` expansion. Side effects in the input can change the chosen arm, or be skipped entirely.

With `bitflags = "=2.13.2"`, this program succeeds and demonstrates the current behavior:

```rust
use bitflags::{bitflags, bitflags_match};

bitflags! {
    #[derive(PartialEq)]
    struct Flags: u8 { const A = 1; const B = 2; }
}

fn main() {
    let mut evaluations = 0;
    let arm = bitflags_match!({
        evaluations += 1;
        if evaluations == 1 { Flags::empty() } else { Flags::B }
    }, {
        Flags::A => "A",
        Flags::B => "B",
        _ => "default",
    });
    assert_eq!((arm, evaluations), ("B", 2));

    evaluations = 0;
    bitflags_match!({ evaluations += 1; Flags::A }, { _ => () });
    assert_eq!(evaluations, 0);
}
```

### Proposed Solution

Document the intended evaluation rule, or evaluate the expression once if match-like evaluation is intended.

### Acceptance Criteria

- [ ] The intended evaluation count is clear for multiple arms and a wildcard-only match.
- [ ] The documented behavior is covered by tests.

### Alternatives Considered

Callers can bind the input to a local variable before invoking the macro when they need one evaluation.

### Additional Context

The `if` expansion described in the documentation may be intended to imply repeated evaluation; the current wording does not state the count explicitly.
