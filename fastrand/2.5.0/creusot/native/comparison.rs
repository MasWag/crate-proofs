mod consumer;
mod floats;
mod ranges;
mod sequence;

fn main() {
    ranges::run();
    sequence::run();
    consumer::run();
    floats::run();
    println!("Release comparisons passed");
}
