use bitflags::Flags as _;
use bitflags_creusot::{
    rebuild, Flag, Flags, Iter, IterNames, U32Declarations, U32Flags,
};

#[derive(Clone, Copy)]
struct Released(u32);

struct Table;
type Adapted = U32Flags<Table>;

macro_rules! declarations {
    ($flag:ident, $value:path) => {
        &[
            $flag::new("", $value(0x8000_0000)),
            $flag::new("ZERO", $value(0)),
            $flag::new("A", $value(1)),
            $flag::new("AB", $value(5)),
            $flag::new("A", $value(8)),
            $flag::new("Γ", $value(9)),
            $flag::new("OVERLAP", $value(0x1c)),
            $flag::new("", $value(0x80)),
            $flag::new("TOP", $value(0x8000_0000)),
        ]
    };
}

use bitflags::Flag as ReleaseFlag;

impl bitflags::Flags for Released {
    type Bits = u32;
    const FLAGS: &'static [ReleaseFlag<Self>] = declarations!(ReleaseFlag, Released);

    fn bits(&self) -> u32 {
        self.0
    }

    fn from_bits_retain(bits: u32) -> Self {
        Self(bits)
    }
}

impl U32Declarations for Table {
    const FLAGS: &'static [Flag<Adapted>] = declarations!(Flag, Adapted::from_word);
}

#[test]
fn declaration_unions_and_first_name_match() {
    assert_eq!(Adapted::all().0, Released::all().0);
    assert_eq!(Adapted::all_named().0, Released::all_named().0);
    for name in ["", "A", "AB", "Γ", "γ", "OVERLAP", "TOP", "ZERO", " a ", "0x1"] {
        assert_eq!(
            Adapted::from_name(name).map(|flags| flags.0),
            Released::from_name(name).map(|flags| flags.0),
        );
    }
}

#[test]
fn iterator_steps_and_residuals_match_release() {
    for high in [0, 0x8000_0000, 0x4000_0000, 0xffff_ff00] {
        for low in 0..=255 {
            let word = high | low;
            let adapted = Adapted::from_word(word);
            let released = Released(word);
            let mut new_names = IterNames::new(&adapted);
            let mut old_names = released.iter_names();
            let mut new_all = Iter::new(&adapted);
            let mut old_all = released.iter();
            // Call past exhaustion to exercise repeated None and a one-time residual.
            for _ in 0..(Released::FLAGS.len() + 3) {
                assert_eq!(
                    new_names.next().map(|(name, flags)| (name, flags.0)),
                    old_names.next().map(|(name, flags)| (name, flags.0)),
                    "source {word:#010x}",
                );
                assert_eq!(
                    new_names.remaining().0,
                    old_names.remaining().0,
                    "source {word:#010x}",
                );
                assert_eq!(
                    new_all.next().map(|flags| flags.0),
                    old_all.next().map(|flags| flags.0),
                    "source {word:#010x}",
                );
            }
            assert_eq!(rebuild(&adapted).0, word);
        }
    }
}

#[test]
fn named_catalogue_and_equal_word_filters_match_release() {
    let read_adapted = |(name, flags): (&'static str, Adapted)| (name, flags.0);
    let read_released = |(name, flags): (&'static str, Released)| (name, flags.0);
    assert_eq!(
        Adapted::iter_defined_names().map(read_adapted).collect::<Vec<_>>(),
        Released::iter_defined_names().map(read_released).collect::<Vec<_>>(),
    );
    for word in [0, 1, 5, 8, 9, 0x1c, 0x80, 0x8000_0000, 2, 0xffff_ffff] {
        assert_eq!(
            Adapted::from_word(word).iter_equal_names().collect::<Vec<_>>(),
            Released(word).iter_equal_names().collect::<Vec<_>>(),
        );
    }
}

#[test]
fn independent_hidden_constructor_inputs_match_release() {
    for source in [0, 1, 5, 0x1f, 0x8000_0000, 0xffff_ffff] {
        for remaining in [0, 1, 4, 0x7f, 0x8000_0000, 0xffff_ffff] {
            let mut new = Iter::__private_const_new(
                Table::FLAGS,
                Adapted::from_word(source),
                Adapted::from_word(remaining),
            );
            let mut old = bitflags::iter::Iter::__private_const_new(
                Released::FLAGS,
                Released(source),
                Released(remaining),
            );
            for _ in 0..(Released::FLAGS.len() + 3) {
                assert_eq!(
                    new.next().map(|flags| flags.0),
                    old.next().map(|flags| flags.0),
                    "source {source:#010x}, remaining {remaining:#010x}",
                );
            }
        }
    }
}
