//! Executable scalar selection and case rendering.
use alloc::{string::String, vec::Vec};
use crate::std_model::{prepare, Prepared};
#[cfg(creusot)]
use creusot_std::prelude::*;

#[cfg(creusot)]
use crate::case_spec::{
    aligned, converted, converted_from_aligned, family_separator, has_prior_text,
    is_cut, map_block, position_output, text_output, text_output_empty, text_output_step,
    word_end, word_start,
};

#[cfg_attr(creusot, requires(position@ <= classes@.len()))]
#[cfg_attr(creusot, ensures(
    (result@ == 3 && (forall<j: Int> 0 <= j && j < position@ ==> classes@[j]@ == 0)) ||
    (exists<j: Int> 0 <= j && j < position@ && classes@[j]@ != 0 &&
        result == classes@[j] &&
        (forall<k: Int> j < k && k < position@ ==> classes@[k]@ == 0))
))]
#[cfg_attr(creusot, check(terminates))]
fn preceding_class(classes: &[u8], position: usize) -> u8 {
    let mut cursor = position;
    #[cfg_attr(creusot, invariant(cursor@ <= position@))]
    #[cfg_attr(creusot, invariant(forall<j: Int>
        cursor@ <= j && j < position@ ==> classes@[j]@ == 0))]
    #[cfg_attr(creusot, variant(cursor@))]
    while cursor != 0 {
        cursor -= 1;
        let class = classes[cursor];
        if class != 0 {
            return class;
        }
    }
    3
}

#[cfg_attr(creusot, requires(position@ < classes@.len()))]
#[cfg_attr(creusot, ensures(result == is_cut(classes@, position@)))]
#[cfg_attr(creusot, check(terminates))]
fn cut_before(classes: &[u8], position: usize) -> bool {
    if classes[position] != 2 {
        return false;
    }
    let preceding = preceding_class(classes, position);
    preceding == 1
        || (preceding == 2 && position + 1 < classes.len() && classes[position + 1] == 1)
}

#[cfg_attr(creusot, requires(position@ < classes@.len() && classes@[position@]@ != 3))]
#[cfg_attr(creusot, ensures(result == word_start(classes@, position@)))]
#[cfg_attr(creusot, check(terminates))]
fn starts_word(classes: &[u8], position: usize) -> bool {
    position == 0 || classes[position - 1] == 3 || cut_before(classes, position)
}

#[cfg_attr(creusot, requires(position@ < classes@.len() && classes@[position@]@ != 3))]
#[cfg_attr(creusot, ensures(result == word_end(classes@, position@)))]
#[cfg_attr(creusot, check(terminates))]
fn ends_word(classes: &[u8], position: usize) -> bool {
    let next = position + 1;
    next == classes.len() || classes[next] == 3 || cut_before(classes, next)
}

#[cfg_attr(creusot, ensures((^out)@ == out@.concat(chunk@)))]
#[cfg_attr(creusot, check(terminates))]
fn append_chunk(out: &mut Vec<char>, chunk: &[char]) {
    #[cfg(creusot)]
    let before = snapshot! { out@ };
    let mut cursor = 0;
    #[cfg_attr(creusot, invariant(cursor@ <= chunk@.len()))]
    #[cfg_attr(creusot, invariant(out@ == (*before).concat(chunk@.subsequence(0, cursor@))))]
    #[cfg_attr(creusot, variant(chunk@.len() - cursor@))]
    while cursor < chunk.len() {
        out.push(chunk[cursor]);
        cursor += 1;
    }
}

#[cfg_attr(creusot, ensures(
    (^out)@ == out@.concat(map_block(original, lower@, upper@, uppercase, capitalize, first, last))
))]
#[cfg_attr(creusot, check(terminates))]
fn append_scalar(
    out: &mut Vec<char>, original: char, lower: &[char], upper: &[char],
    uppercase: bool, capitalize: bool, first: bool, last: bool,
) {
    if uppercase || (capitalize && first) {
        append_chunk(out, upper);
    } else if last && original == 'Σ' {
        out.push('ς');
    } else {
        append_chunk(out, lower);
    }
}

#[cfg_attr(creusot, ensures(result == family_separator(family)))]
#[cfg_attr(creusot, check(terminates))]
fn separator(family: u8) -> Option<char> {
    match family {
        0 | 2 => Some('_'),
        1 | 3 | 5 => Some('-'),
        4 => Some(' '),
        _ => None,
    }
}

#[cfg_attr(creusot, requires(aligned(
    data.chars@, data.classes@,
    data.lower@.map(|v: Vec<char>| v@),
    data.upper@.map(|v: Vec<char>| v@),
)))]
#[cfg_attr(creusot, ensures(result@ == text_output(
    data.chars@, data.classes@,
    data.lower@.map(|v: Vec<char>| v@),
    data.upper@.map(|v: Vec<char>| v@),
    family, data.chars@.len(),
)))]
#[cfg_attr(creusot, check(terminates))]
fn render(data: &Prepared, family: u8) -> Vec<char> {
    let mut output = Vec::new();
    let mut position = 0;
    let mut seen = false;
    let uppercase = family == 2 || family == 3;
    let separator = separator(family);
    #[cfg(creusot)]
    let lower = snapshot! { data.lower@.map(|v: Vec<char>| v@) };
    #[cfg(creusot)]
    let upper = snapshot! { data.upper@.map(|v: Vec<char>| v@) };
    #[cfg(creusot)]
    proof_assert! { text_output_empty(data.chars@, data.classes@, *lower, *upper, family); true };
    #[cfg_attr(creusot, invariant(position@ <= data.chars@.len()))]
    #[cfg_attr(creusot, invariant(seen == has_prior_text(data.classes@, position@)))]
    #[cfg_attr(creusot, invariant(output@ == text_output(
        data.chars@, data.classes@, *lower, *upper, family, position@,
    )))]
    #[cfg_attr(creusot, variant(data.chars@.len() - position@))]
    while position < data.chars.len() {
        #[cfg(creusot)]
        let prior = snapshot! { output@ };
        #[cfg(creusot)]
        let had_text = snapshot! { seen };
        if data.classes[position] != 3 {
            let first = starts_word(&data.classes, position);
            let last = ends_word(&data.classes, position);
            let capitalize = family >= 4 && (family != 7 || seen);
            if first && seen {
                if let Some(mark) = separator {
                    output.push(mark);
                }
            }
            append_scalar(
                &mut output, data.chars[position], &data.lower[position], &data.upper[position],
                uppercase, capitalize, first, last,
            );
            seen = true;
        }
        #[cfg(creusot)]
        proof_assert! {
            output@ == (*prior).concat(position_output(
                data.chars@, data.classes@, *lower, *upper,
                uppercase, family@ >= 4, family@ == 7, separator, position@,
            ))
        };
        #[cfg(creusot)]
        proof_assert! {
            text_output_step(data.chars@, data.classes@, *lower, *upper, family, position@);
            *had_text == has_prior_text(data.classes@, position@) &&
                seen == has_prior_text(data.classes@, position@ + 1)
        };
        position += 1;
    }
    output
}

// The concrete standard-library collector over a finite Vec iterator
// terminates under the allocation model. Its output relation is still checked.
#[cfg_attr(creusot, trusted(terminates))]
#[cfg_attr(creusot, check(terminates))]
#[cfg_attr(creusot, ensures(result@ == output@))]
fn collect_string(output: Vec<char>) -> String {
    output.into_iter().collect()
}

#[cfg_attr(creusot, requires(family@ <= 7))]
#[cfg_attr(creusot, ensures(converted(input@, family, result@)))]
#[cfg_attr(creusot, check(terminates))]
pub(crate) fn convert(input: &str, family: u8) -> String {
    let data = prepare(input);
    let output = render(&data, family);
    #[cfg(creusot)]
    let converted_chars = snapshot! { output@ };
    let result = collect_string(output);
    #[cfg(creusot)]
    proof_assert! {
        converted_from_aligned(
            input@, data.classes@,
            data.lower@.map(|v: Vec<char>| v@), data.upper@.map(|v: Vec<char>| v@),
            family
        );
        result@ == *converted_chars
    };
    result
}
