use clap_lex::RawArgs;
use std::panic::{catch_unwind, AssertUnwindSafe};

fn main() {
    let mut args = RawArgs::new(Vec::<String>::new());
    let mut c = args.cursor();
    assert_eq!(args.remaining(&mut c).count(), 0);
    assert_eq!(args.next_os(&mut c), None);
    assert!(args.is_end(&c));
    let after = c.clone();
    assert!(catch_unwind(AssertUnwindSafe(|| args.remaining(&mut c).count())).is_err());
    assert_eq!(c, after);
    assert!(catch_unwind(AssertUnwindSafe(|| args.insert(&c, ["x"]))).is_err());
    args.seek(&mut c, std::io::SeekFrom::End(0));
    assert_eq!(args.remaining(&mut c).count(), 0);
    args.insert(&c, ["x"]);
    assert_eq!(args.next_os(&mut c), Some(std::ffi::OsStr::new("x")));
    assert!(args.next(&mut c).is_none());
    assert!(catch_unwind(AssertUnwindSafe(|| args.remaining(&mut c).count())).is_err());
    println!("001: remaining and insert panic after EOF, seek to end restores access");

    let args = RawArgs::new(["-", "-x", "-3"]);
    let mut c = args.cursor();
    let dash = args.next(&mut c).unwrap();
    assert!(dash.is_stdio() && dash.is_negative_number());
    let mut flags = args.next(&mut c).unwrap().to_short().unwrap();
    assert!(!flags.is_negative_number());
    assert_eq!(flags.next_flag(), Some(Ok('x')));
    assert!(flags.is_empty() && flags.is_negative_number());
    assert!(args.next(&mut c).unwrap().is_negative_number());
    println!("002: bare dash and exhausted short flags both test negative-number positive");
}
