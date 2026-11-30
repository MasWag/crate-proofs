use std::path::Path;

#[allow(dead_code)]

mod tables {
    include!(concat!(
        env!("UNICODE_IDENT_RELEASE_SOURCE"),
        "/src/tables.rs"
    ));
}

const SCALAR_LIMIT: usize = 0x110000;

fn parse_unicode_properties(path: &Path) -> (Vec<bool>, Vec<bool>) {
    let source = std::fs::read_to_string(path).expect("read Unicode DerivedCoreProperties.txt");
    assert_eq!(
        source.lines().next(),
        Some("# DerivedCoreProperties-18.0.0.txt")
    );
    let mut start = vec![false; SCALAR_LIMIT];
    let mut continue_ = vec![false; SCALAR_LIMIT];

    for line in source.lines() {
        let record = line.split('#').next().unwrap().trim();
        let Some((range, name)) = record.split_once(';') else {
            assert!(record.is_empty(), "malformed property row: {line}");
            continue;
        };
        let property = match name.trim() {
            "XID_Start" => &mut start,
            "XID_Continue" => &mut continue_,
            _ => continue,
        };
        let range = range.trim();
        let (lo, hi) = range.split_once("..").unwrap_or((range, range));
        let lo = usize::from_str_radix(lo, 16).expect("valid lower endpoint");
        let hi = usize::from_str_radix(hi, 16).expect("valid upper endpoint");
        assert!(lo <= hi && hi < SCALAR_LIMIT, "invalid range: {line}");
        for (delta, member) in property[lo..=hi].iter_mut().enumerate() {
            let scalar = lo + delta;
            assert!(char::from_u32(scalar as u32).is_some(), "{line}");
            assert!(!*member, "duplicate U+{scalar:04X}: {line}");
            *member = true;
        }
    }
    assert!(start.iter().any(|&value| value));
    assert!(continue_.iter().any(|&value| value));
    (start, continue_)
}

struct Lookup<'a> {
    name: &'static str,
    implementation: fn(char) -> bool,
    expected: &'a [bool],
    trie: &'static [u8],
    zero_chunk: usize,
    leaf_base: usize,
}

impl Lookup<'_> {
    fn checked_offset(&self, scalar: usize) -> usize {
        let byte = scalar / 8;
        let chunk = *self
            .trie
            .get(byte / tables::CHUNK)
            .unwrap_or(&self.trie[self.zero_chunk]);
        let half_offset = usize::from(chunk)
            .checked_mul(tables::CHUNK)
            .expect("chunk multiplication overflows")
            / 2;
        let offset = self
            .leaf_base
            .checked_add(half_offset)
            .and_then(|base| base.checked_add(byte % tables::CHUNK))
            .expect("leaf offset addition overflows");
        assert!(
            offset < tables::LEAF.0.len(),
            "{} U+{scalar:04X} uses out-of-bounds leaf offset {offset}",
            self.name
        );
        offset
    }

    fn check(&self) {
        assert_eq!(self.trie[self.zero_chunk], 0);
        let zero_end = self.leaf_base.checked_add(tables::CHUNK).unwrap();
        assert!(tables::LEAF.0[self.leaf_base..zero_end]
            .iter()
            .all(|&byte| byte == 0));
        assert!(!(self.implementation)('\u{7F}'));
        assert!(!(self.implementation)('\u{80}'));

        let mut scalar_count = 0;
        let mut member_count = 0;
        let mut max_offset = 0;
        let mut max_offset_scalar = 0;
        for scalar in 0..SCALAR_LIMIT {
            let Some(ch) = char::from_u32(scalar as u32) else {
                continue;
            };
            // Check release index arithmetic before calling the unchecked lookup.
            if !ch.is_ascii() {
                let offset = self.checked_offset(scalar);
                if offset > max_offset {
                    max_offset = offset;
                    max_offset_scalar = scalar;
                }
            }
            let actual = (self.implementation)(ch);
            assert_eq!(
                actual, self.expected[scalar],
                "{} U+{scalar:04X}",
                self.name
            );
            scalar_count += 1;
            member_count += usize::from(actual);
        }
        assert_eq!(scalar_count, 1_112_064);
        println!(
            "{}: {scalar_count} scalars, {member_count} members, zero mismatches, maximum leaf offset {max_offset} at U+{max_offset_scalar:04X} (leaf length {})",
            self.name,
            tables::LEAF.0.len()
        );
    }

    fn check_narrow_pointer_example(&self) {
        let scalar = '\u{10000}';
        let low_bits = scalar as u16;
        let offset = self.checked_offset(usize::from(low_bits));
        let predicted = tables::LEAF.0[offset] >> (scalar as u32 % 8) & 1 != 0;
        let expected = self.expected[scalar as usize];
        assert!(expected);
        assert!(!predicted);
        println!(
            "{}: 16-bit-cast simulation for U+10000 truncates to 0, reads leaf offset {offset}, and predicts {predicted}, with Unicode membership {expected}",
            self.name
        );
    }
}

fn main() {
    let path = std::env::args_os()
        .nth(1)
        .expect("pass DerivedCoreProperties.txt");
    let (start, continue_) = parse_unicode_properties(Path::new(&path));
    assert_eq!(unicode_ident::UNICODE_VERSION, tables::UNICODE_VERSION);
    assert_eq!(tables::UNICODE_VERSION, (18, 0, 0));

    let lookups = [
        Lookup {
            name: "XID_Start",
            implementation: unicode_ident::is_xid_start,
            expected: &start,
            trie: &tables::TRIE_START.0,
            zero_chunk: tables::ZERO_START,
            leaf_base: tables::LEAF_START,
        },
        Lookup {
            name: "XID_Continue",
            implementation: unicode_ident::is_xid_continue,
            expected: &continue_,
            trie: &tables::TRIE_CONTINUE.0,
            zero_chunk: tables::ZERO_CONTINUE,
            leaf_base: tables::LEAF_CONTINUE,
        },
    ];
    for lookup in &lookups {
        lookup.check();
        lookup.check_narrow_pointer_example();
    }
}
