use heck::{ToSnakeCase, ToTitleCase};

fn main() {
    assert_eq!("Σ".to_snake_case(), "ς");
    assert_eq!("Σ".to_lowercase(), "σ");
    assert_eq!("AΣ1".to_snake_case(), "aσ1");
    assert_eq!("AΣ1".to_lowercase(), "aς1");
    assert_eq!("AΣ".to_snake_case(), "AΣ".to_lowercase());
    assert_eq!("AΣ1".to_title_case(), "Aσ1");
}
