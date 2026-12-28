use std::ffi::OsString;
use std::process::ExitCode;
use venation::check::{check, code, meaning};

const USAGE: &str = "usage: venation check GRAPH.json...
       venation link FACTS.json
       venation diff OLD.json NEW.json [OLD_ID=>NEW_ID]...

check: checks that graph files follow FORMAT.md. For each one it prints ok, or the first rule that's
broken and where.

Exits with 0 if all are ok, 1 if one breaks a rule, 2 if one can't be read.

link: makes a graph from the facts that a scanner saved, and prints it.

diff: prints both graphs as one, with what changed marked as DIFF.md says. Each pair of ids counts as
one renamed item. Quote it, because of the >.";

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
        Some((command, [old, new, renames @ ..])) if command == "diff" => diff(old, new, renames),
        _ => {
            eprintln!("{USAGE}");
            2.into()
        }
    }
}

fn link(path: &OsString) -> ExitCode {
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

fn diff(old: &OsString, new: &OsString, renames: &[OsString]) -> ExitCode {
    let read = |path: &OsString| std::fs::read(path).map_err(|error| format!("{}: {error}", path.to_string_lossy()));
    let pair = |words: &OsString| {
        let words = words.to_string_lossy();
        let (from, to) = words.split_once("=>").ok_or_else(|| format!("{words} isn't OLD_ID=>NEW_ID"))?;
        Ok((from.to_string(), to.to_string()))
    };
    let merged = || {
        let renames = renames.iter().map(pair).collect::<Result<Vec<_>, String>>()?;
        venation::diff::diff(&read(old)?, &read(new)?, &renames)
    };
    match merged() {
        Ok(merged) => {
            println!("{merged}");
            ExitCode::SUCCESS
        }
        Err(why) => {
            eprintln!("can't be compared: {why}");
            2.into()
        }
    }
}

fn check_one(path: &OsString) -> u8 {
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
