# unicode-properties 0.1.5 functional specification

These are proof targets. Each contract requires normal termination of the extracted body on the stated domain. Rust errors are ordinary return values. Only audited theorems establish coverage.

## Emoji character predicates

For every Rust char, let c be its Unicode scalar value. With the emoji feature, each predicate returns true exactly for the indicated set and false everywhere else.

| Predicate | Code points |
| --- | --- |
| is_zwj | U+200D |
| is_emoji_presentation_selector | U+FE0F |
| is_text_presentation_selector | U+FE0E |
| is_regional_indicator | U+1F1E6 through U+1F1FF inclusive |
| is_tag_character | U+E0020 through U+E007F inclusive |

The tag interval includes CANCEL TAG and excludes LANGUAGE TAG. No prior classification of c as emoji is required. U+0000 and U+10FFFF fall outside all five sets.

## Separate obligations

A table lookup must return the value of the unique containing closed interval, or the specified default in a gap, assuming ordered disjoint ranges. Establishing those premises and matching the Unicode data release are separate tasks. The five predicates alone do not certify general category tables, EmojiStatus, or recognition of multi-character sequences.
