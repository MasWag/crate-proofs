use fastrand::Rng;

fn main() {
    let mut parent = Rng::with_seed(0xd2ca_7233_5593_875b);
    let mut child = parent.fork();
    println!("parent = {}, child = {}", parent.get_seed(), child.get_seed());
    assert_eq!((parent.get_seed(), child.get_seed()), (0, 0));
    for _ in 0..1024 {
        assert_eq!(parent.u64(..), child.u64(..));
    }
    let mut control = Rng::with_seed(0);
    let other = control.fork();
    assert_ne!(control.get_seed(), other.get_seed());
    println!("fork collision reproduced, 1024 equal pairs and control passed");
}
