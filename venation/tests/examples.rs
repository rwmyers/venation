//! The command on every file in `schema/examples`.

use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn examples(kind: &str) -> Vec<PathBuf> {
    let folder = Path::new(env!("CARGO_MANIFEST_DIR")).join("../schema/examples").join(kind);
    let mut found: Vec<_> = folder.read_dir().unwrap().map(|entry| entry.unwrap().path()).collect();
    found.sort();
    assert!(!found.is_empty());
    found
}

fn run(args: &[&Path]) -> Output {
    Command::new(env!("CARGO_BIN_EXE_venation")).arg("check").args(args).output().unwrap()
}

#[test]
fn good_ones_pass() {
    for path in examples("good") {
        let out = run(&[&path]);
        let said = String::from_utf8(out.stdout).unwrap();
        assert!(out.status.success() && said.contains(": ok, "), "{path:?}: {said}");
    }
}

#[test]
fn broken_ones_name_their_rule() {
    let paths = examples("broken");
    assert_eq!(paths.len(), 15);
    for path in paths {
        let out = run(&[&path]);
        let said = String::from_utf8(out.stdout).unwrap();
        let rule = path.file_stem().unwrap().to_str().unwrap();
        assert_eq!(out.status.code(), Some(1), "{path:?}: {said}");
        assert!(said.contains(&format!(".json: {rule}: ")), "{path:?}: {said}");
    }
}

#[test]
fn misshapen_ones_are_refused() {
    for path in examples("misshapen") {
        let out = run(&[&path]);
        let said = String::from_utf8(out.stderr).unwrap();
        assert_eq!(out.status.code(), Some(2), "{path:?}: {said}");
        assert!(said.contains("can't be read: "), "{path:?}: {said}");
    }
}

#[test]
fn the_worst_answer_decides() {
    let (good, broken) = (&examples("good")[0], &examples("broken")[0]);
    let missing = Path::new("no/such/file.json");
    assert_eq!(run(&[good, broken, good]).status.code(), Some(1));
    assert_eq!(run(&[missing, broken, good]).status.code(), Some(2));
    assert_eq!(run(&[]).status.code(), Some(2));
}
