//! SHA1-001 probe: a dependent crate that enables only the `alloc` feature of
//! sha1_smol 1.0.1 and calls `Sha1::hexdigest`, which is documented as
//! available with `alloc`. The build fails while compiling sha1_smol itself.
fn main() {
    let hex = sha1_smol::Sha1::from("Hello World!").hexdigest();
    assert_eq!(hex, "2ef7bde608ce5404e97d5f042f95f89f1c232871");
}
