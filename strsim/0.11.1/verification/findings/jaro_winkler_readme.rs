fn main() {
    let score = strsim::jaro_winkler("cheeseburger", "cheese fries");
    assert!((score - 0.911).abs() < 0.001, "actual score: {score}");
}
