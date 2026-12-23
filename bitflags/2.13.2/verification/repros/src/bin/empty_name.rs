use bitflags::bitflags;

bitflags! {
    struct Flags: u8 {
        #[bitflags(flag_name = "")]
        const EMPTY_NAME = 1;
        const ORDINARY = 2;
    }
}

fn main() {
    let inherent = Flags::from_name("").map(|flags| flags.bits());
    let generic = <Flags as bitflags::Flags>::from_name("").map(|flags| flags.bits());
    println!("empty name: inherent={inherent:?} trait={generic:?}");
    assert_eq!(inherent, Some(1));
    assert_eq!(generic, None);
    assert_eq!(Flags::from_name("ORDINARY").unwrap().bits(), 2);
    assert_eq!(
        <Flags as bitflags::Flags>::from_name("ORDINARY")
            .unwrap()
            .bits(),
        2
    );
}
