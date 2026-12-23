use heck::ToSnakeCase;

fn main() {
    assert_eq!("1Ab".to_snake_case(), "1ab");
    assert_eq!("aB".to_snake_case(), "a_b");
    assert_eq!("a1Ab".to_snake_case(), "a1_ab");
    assert_eq!("A1Ab".to_snake_case(), "a1_ab");
    assert_eq!("1_Ab".to_snake_case(), "1_ab");
}
