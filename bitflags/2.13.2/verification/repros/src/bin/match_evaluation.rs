use bitflags::{bitflags, bitflags_match};

bitflags! {
    #[derive(PartialEq)]
    struct Flags: u8 {
        const A = 1;
        const B = 2;
    }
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
    println!("two arms plus wildcard: arm={arm} evaluations={evaluations}");
    assert_eq!((arm, evaluations), ("B", 2));

    evaluations = 0;
    bitflags_match!({ evaluations += 1; Flags::A }, { _ => () });
    println!("wildcard only: evaluations={evaluations}");
    assert_eq!(evaluations, 0);
}
