//! Scalar-level contracts for heck. The standard-library adapter supplies the
//! classification and the full ordered case expansion for each input scalar.
use creusot_std::prelude::*;

/// Classes are uncased (0), lowercase (1), uppercase (2), and separator (3).
/// A nearest earlier cased position cannot cross a separator.
#[logic(open(crate))]
pub(crate) fn is_cut(classes: Seq<u8>, i: Int) -> bool {
    pearlite! {
        0 <= i && i < classes.len() && classes[i]@ == 2 &&
        exists<j: Int> 0 <= j && j < i &&
            (forall<k: Int> j < k && k < i ==> classes[k]@ == 0) &&
            (classes[j]@ == 1 ||
             (classes[j]@ == 2 && i + 1 < classes.len() && classes[i + 1]@ == 1))
    }
}

#[logic(open(crate))]
pub(crate) fn word_start(classes: Seq<u8>, i: Int) -> bool {
    pearlite! {
        0 <= i && i < classes.len() && classes[i]@ != 3 &&
        (i == 0 || classes[i - 1]@ == 3 || is_cut(classes, i))
    }
}

#[logic(open(crate))]
pub(crate) fn word_end(classes: Seq<u8>, i: Int) -> bool {
    pearlite! {
        0 <= i && i < classes.len() && classes[i]@ != 3 &&
        (i + 1 == classes.len() || classes[i + 1]@ == 3 || is_cut(classes, i + 1))
    }
}

/// Exact block appended for one input scalar. Capitalization only overrides
/// the first scalar. A terminal capital sigma keeps its separate lowercase rule.
#[logic(open(crate))]
pub(crate) fn map_block(
    original: char, lower: Seq<char>, upper: Seq<char>,
    upper_case: bool, capitalize: bool, first: bool, last: bool,
) -> Seq<char> {
    pearlite! {
        if upper_case || (capitalize && first) { upper }
        else if last && original == 'Σ' { Seq::singleton('ς') }
        else { lower }
    }
}

/// Complete output through a prefix of a mapped word. The final position is
/// measured against the entire word even when reasoning about a shorter prefix.
#[logic(open(crate))]
#[variant(count)]
pub(crate) fn word_output(
    chars: Seq<char>, lower: Seq<Seq<char>>, upper: Seq<Seq<char>>,
    upper_case: bool, capitalize: bool, count: Int,
) -> Seq<char> {
    pearlite! {
        if count <= 0 { Seq::empty() } else {
            let j = count - 1;
            word_output(chars, lower, upper, upper_case, capitalize, j)
                .concat(map_block(chars[j], lower[j], upper[j], upper_case, capitalize,
                                  j == 0, count == chars.len()))
        }
    }
}

/// A complete word begins at an actual start and ends at its first following
/// end. Coordinates are scalar indices and end is exclusive.
#[logic(open(crate))]
pub(crate) fn word_span(classes: Seq<u8>, start: Int, end: Int) -> bool {
    pearlite! {
        0 <= start && start < end && end <= classes.len() &&
        word_start(classes, start) && word_end(classes, end - 1) &&
        (forall<i: Int> start <= i && i < end ==> classes[i]@ != 3) &&
        (forall<i: Int> start < i && i < end ==> !word_start(classes, i))
    }
}

/// For a word-start index, this is true exactly when a previous word exists.
#[logic(open(crate))]
pub(crate) fn has_prior_text(classes: Seq<u8>, i: Int) -> bool {
    pearlite! { exists<k: Int> 0 <= k && k < i && classes[k]@ != 3 }
}

/// True when the input-position-aligned scalar, class and expansion sequences
/// are well formed. The relation to actual pinned Unicode tables is separate.
#[logic(open(crate))]
pub(crate) fn aligned(
    chars: Seq<char>, classes: Seq<u8>, lower: Seq<Seq<char>>, upper: Seq<Seq<char>>,
) -> bool {
    pearlite! {
        chars.len() == classes.len() && lower.len() == classes.len() &&
        upper.len() == classes.len() &&
        (forall<i: Int> 0 <= i && i < classes.len() ==> classes[i]@ <= 3)
    }
}

/// The output contribution associated with an original input position,
/// including a separator at the beginning of every non-initial word.
#[logic(open(crate))]
pub(crate) fn position_output(
    chars: Seq<char>, classes: Seq<u8>, lower: Seq<Seq<char>>, upper: Seq<Seq<char>>,
    upper_case: bool, capitalize: bool, lower_first_word: bool, separator: Option<char>, i: Int,
) -> Seq<char> {
    pearlite! {
        if classes[i]@ == 3 { Seq::empty() } else {
            let first = word_start(classes, i);
            let prior = has_prior_text(classes, i);
            let wants_capital = capitalize && (!lower_first_word || prior);
            let payload = map_block(chars[i], lower[i], upper[i], upper_case, wants_capital,
                                    first, word_end(classes, i));
            match separator {
                Some(s) => if first && prior { Seq::singleton(s).concat(payload) } else { payload },
                None => payload
            }
        }
    }
}

/// Observable result after consuming exactly count positions in the original
/// input. Lookahead and terminal-sigma decisions refer to the complete input.
#[logic(open(crate))]
#[variant(count)]
pub(crate) fn conversion_output(
    chars: Seq<char>, classes: Seq<u8>, lower: Seq<Seq<char>>, upper: Seq<Seq<char>>,
    upper_case: bool, capitalize: bool, lower_first_word: bool, separator: Option<char>, count: Int,
) -> Seq<char> {
    pearlite! {
        if count <= 0 { Seq::empty() } else {
            let i = count - 1;
            conversion_output(chars, classes, lower, upper, upper_case, capitalize,
                              lower_first_word, separator, i)
                .concat(position_output(chars, classes, lower, upper, upper_case, capitalize,
                                        lower_first_word, separator, i))
        }
    }
}


/// The public family selector used by the checked runtime implementation.
#[logic(open(crate))]
pub(crate) fn family_separator(family: u8) -> Option<char> {
    pearlite! {
        if family@ == 0 || family@ == 2 { Some('_') }
        else if family@ == 1 || family@ == 3 || family@ == 5 { Some('-') }
        else if family@ == 4 { Some(' ') }
        else { None }
    }
}

#[logic(open(crate))]
pub(crate) fn text_output(
    chars: Seq<char>, classes: Seq<u8>, lower: Seq<Seq<char>>, upper: Seq<Seq<char>>,
    family: u8, count: Int,
) -> Seq<char> {
    pearlite! {
        conversion_output(chars, classes, lower, upper, family@ == 2 || family@ == 3,
                          family@ >= 4, family@ == 7, family_separator(family), count)
    }
}

/// Recurrence used by a runtime caller accumulating output from the left.
/// This lemma connects the public family selector to one positional update.
#[logic]
#[requires(0 <= i)]
#[ensures(text_output(chars, classes, lower, upper, family, i + 1) ==
    text_output(chars, classes, lower, upper, family, i).concat(
        position_output(chars, classes, lower, upper, family@ == 2 || family@ == 3,
                        family@ >= 4, family@ == 7, family_separator(family), i)))]
pub(crate) fn text_output_step(
    chars: Seq<char>, classes: Seq<u8>, lower: Seq<Seq<char>>, upper: Seq<Seq<char>>,
    family: u8, i: Int,
) {}

#[logic]
#[ensures(text_output(chars, classes, lower, upper, family, 0) == Seq::empty())]
pub(crate) fn text_output_empty(
    chars: Seq<char>, classes: Seq<u8>, lower: Seq<Seq<char>>, upper: Seq<Seq<char>>, family: u8,
) {}

/// Connect per-position inputs to the pinned standard-library observations.
/// The caller must establish these equations for every scalar of the input.
#[logic(open(crate))]
pub(crate) fn unicode_inputs(
    chars: Seq<char>, classes: Seq<u8>, lower: Seq<Seq<char>>, upper: Seq<Seq<char>>,
) -> bool {
    pearlite! {
        aligned(chars, classes, lower, upper) &&
        (forall<i: Int> 0 <= i && i < chars.len() ==>
            classes[i] == crate::std_model::scalar_class(chars[i]) &&
            lower[i] == crate::std_model::lower_mapping(chars[i]) &&
            upper[i] == crate::std_model::upper_mapping(chars[i]))
    }
}

/// Exact converted text for the supplied public family and scalar input.
#[logic(open(crate))]
pub(crate) fn converted(chars: Seq<char>, family: u8, output: Seq<char>) -> bool {
    pearlite! {
        family@ <= 7 &&
        exists<classes: Seq<u8>, lower: Seq<Seq<char>>, upper: Seq<Seq<char>>>
            unicode_inputs(chars, classes, lower, upper) &&
            output == text_output(chars, classes, lower, upper, family, chars.len())
    }
}

#[logic]
#[requires(family@ <= 7 && unicode_inputs(chars, classes, lower, upper))]
#[ensures(converted(chars, family, text_output(chars, classes, lower, upper, family, chars.len())))]
pub(crate) fn converted_from_aligned(
    chars: Seq<char>, classes: Seq<u8>, lower: Seq<Seq<char>>, upper: Seq<Seq<char>>, family: u8,
) {}

/// The existential array witnesses in converted are fixed by the original
/// scalars. Two independent preparations of one string give the same inputs.
#[logic]
#[requires(unicode_inputs(chars, classes1, lower1, upper1))]
#[requires(unicode_inputs(chars, classes2, lower2, upper2))]
#[ensures(classes1 == classes2 && lower1 == lower2 && upper1 == upper2)]
pub(crate) fn unicode_inputs_unique(
    chars: Seq<char>, classes1: Seq<u8>, lower1: Seq<Seq<char>>, upper1: Seq<Seq<char>>,
    classes2: Seq<u8>, lower2: Seq<Seq<char>>, upper2: Seq<Seq<char>>,
) {
    pearlite! {
        proof_assert!(classes1.ext_eq(classes2));
        proof_assert!(lower1.ext_eq(lower2));
        proof_assert!(upper1.ext_eq(upper2));
    }
}
