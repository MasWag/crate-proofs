use bitflags::{Flag as ReleaseFlag, Flags as ReleaseFlags};
use bitflags_creusot::{parser, Flag, U32Declarations, U32Flags};

struct Released(u32);
struct Table;
type Adapted = U32Flags<Table>;

macro_rules! declarations {
    ($flag:ident, $value:path) => {
        &[
            $flag::new("", $value(0x80)),
            $flag::new("ZERO", $value(0)),
            $flag::new("A", $value(1)),
            $flag::new("AB", $value(5)),
            $flag::new("A", $value(8)),
            $flag::new("Γ", $value(9)),
            $flag::new("0x1", $value(0x10)),
            $flag::new("0X1", $value(0x20)),
        ]
    };
}

impl ReleaseFlags for Released {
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

fn compare(input: &str) {
    let released_parsers = [
        bitflags::parser::from_str_strict::<Released>,
        bitflags::parser::from_str::<Released>,
        bitflags::parser::from_str_truncate::<Released>,
    ];
    let adapted_parsers = [
        parser::from_str_strict::<Adapted>,
        parser::from_str::<Adapted>,
        parser::from_str_truncate::<Adapted>,
    ];
    for (released, adapted) in released_parsers.into_iter().zip(adapted_parsers) {
        let expected = released(input)
            .map(|flag| flag.0)
            .map_err(|error| format!("{error:?}"));
        let observed = adapted(input)
            .map(|flag| flag.0)
            .map_err(|error| format!("{error:?}"));
        assert_eq!(observed, expected, "{input:?}");
    }
}

#[test]
fn parsers_match_release_on_text_boundaries() {
    let tokens = [
        "",
        " ",
        "\t",
        "\u{85}",
        "\u{a0}",
        "\u{1680}",
        "\u{2007}",
        "\u{2028}",
        "\u{202f}",
        "\u{205f}",
        "\u{3000}",
        "\u{200b}",
        "\u{feff}",
        "A",
        "a",
        " Γ ",
        "γ",
        "AB",
        "ZERO",
        "\u{2007}A\u{202f}",
        "0x1",
        "0X1",
        "0x",
        "0x+f",
        "0x-80",
        "A\u{a0}B",
        "0x00000000000000a",
        "0xFFFFFFFF",
        "0x100000000",
        "0x0_1",
        "0x++1",
        "0x-0",
        "0x１２",
        "0xｆ",
        "0x\u{2007}1",
        "0x+0000000000000008",
        "0x 1",
    ];
    for left in tokens {
        compare(left);
        for right in tokens {
            compare(&format!("{left}|{right}"));
        }
    }
    for input in [
        "|||",
        "A|AB|Γ",
        "A|A|A",
        "A|\u{2007}|Γ",
        "AB|\u{2028}|0x",
        "A|Γ|a",
    ] {
        compare(input);
    }
}
