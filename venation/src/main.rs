use std::process::ExitCode;
use venation::check::{check, code, meaning};

const USAGE: &str = "usage: venation check GRAPH.json...
       venation link FACTS.json

check: checks that graph files follow FORMAT.md. For each one it prints ok, or the first rule that's
broken and where.

Exits with 0 if all are ok, 1 if one breaks a rule, 2 if one can't be read.

link: makes a graph from the facts that a scanner saved, and prints it.";

fn main() -> ExitCode {
    let args: Vec<_> = std::env::args_os().skip(1).collect();
    if args.iter().any(|arg| arg == "-h" || arg == "--help") {
        println!("{USAGE}");
        return ExitCode::SUCCESS;
    }
    match args.split_first() {
        Some((command, files)) if command == "check" && !files.is_empty() => {
            files.iter().map(check_one).max().unwrap_or(0).into()
        }
        Some((command, [path])) if command == "link" => link(path),
        _ => {
            eprintln!("{USAGE}");
            2.into()
        }
    }
}

fn link(path: &std::ffi::OsString) -> ExitCode {
    let text = std::fs::read(path).map_err(|error| error.to_string());
    match text.and_then(|text| venation::link_facts(&text)) {
        Ok(graph) => {
            print!("{graph}");
            ExitCode::SUCCESS
        }
        Err(why) => {
            eprintln!("{}: can't be linked: {why}", path.to_string_lossy());
            2.into()
        }
    }
}

fn check_one(path: &std::ffi::OsString) -> u8 {
    let name = path.to_string_lossy();
    let answer = std::fs::read(path).map_err(|error| error.to_string()).and_then(|text| check(&text));
    match answer {
        Err(why) => {
            eprintln!("{name}: can't be read: {why}");
            2
        }
        Ok(answer) => match answer.broken {
            Some(broken) => {
                let rule = &broken.problem.rule;
                println!("{name}: {}: {}: {}", code(rule), broken.place, meaning(rule));
                1
            }
            None => {
                let (items, links, bodies) = (answer.items, answer.links, answer.bodies);
                println!("{name}: ok, {items} items, {links} links, {bodies} bodies");
                0
            }
        },
    }
}
