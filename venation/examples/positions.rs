//! Checks graph files and prints what `lean/Examples.lean` prints for them, so that
//! `tools/compare-check.py` can compare the two.

use venation::check::{check, code};
use venation_core::graph::Spot;

fn main() {
    for path in std::env::args().skip(1) {
        let text = std::fs::read(&path).expect("the file is there");
        let answer = match check(&text) {
            Err(why) => format!("can't be read: {why}"),
            Ok(answer) => match answer.broken {
                None => "ok".into(),
                Some(broken) => {
                    let spot = match broken.problem.spot {
                        Spot::Item(i) => format!("item {i}"),
                        Spot::Link(i) => format!("link {i}"),
                        Spot::Body(i) => format!("body {i}"),
                        Spot::Call(body, i) => format!("body {body} call {i}"),
                    };
                    format!("{} at {spot}", code(&broken.problem.rule))
                }
            },
        };
        println!("{path}: {}", answer.replace('\n', " "));
    }
}
