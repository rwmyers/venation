//! Saved views, by name. It turns names into the numbers that `core/src/views.rs` works on, and
//! the answers back. A question and its answer are JSON, because the web UI asks from JavaScript.

use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use venation_core::views::{self, Move, Pair, Place, View};

#[derive(Deserialize)]
#[serde(tag = "ask", rename_all = "snake_case", deny_unknown_fields)]
enum Question {
    /// What's new and what's gone since the view was saved.
    Open { known: Vec<String>, exist: Vec<String>, matching: Vec<String> },
    /// Which places to keep. `places` has the item of each one.
    Save { places: Vec<String>, shown: Vec<String> },
    /// The view after a rename. `moves` pairs each old id with its new one.
    Rename {
        exist: Vec<String>,
        moves: Vec<(String, String)>,
        known: Vec<String>,
        hidden: Vec<String>,
        places: Vec<String>,
    },
    /// Which of these pairs to suggest as renames, best first.
    Suggest { pairs: Vec<Alike> },
}

/// A gone class and a new one, with how many members each has and how many they share.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Alike {
    old: String,
    new: String,
    shared: u32,
    before: u32,
    after: u32,
    same_title: bool,
}

/// In an answer, a place is the position it has in the question.
#[derive(Serialize)]
#[serde(untagged)]
enum Answer<'a> {
    Open { new: Vec<&'a str>, gone: Vec<&'a str> },
    Save { places: Vec<usize> },
    /// `null` if an old id still exists, or if two would end up as one.
    Rename(Option<Renamed<'a>>),
    /// Positions in `pairs`.
    Suggest { pairs: Vec<usize> },
}

#[derive(Serialize)]
struct Renamed<'a> {
    known: Vec<&'a str>,
    hidden: Vec<&'a str>,
    places: Vec<(&'a str, usize)>,
}

/// Each name's position in one sorted list of them all.
struct Numbers<'a> {
    names: Vec<&'a str>,
    of: HashMap<&'a str, usize>,
}

impl<'a> Numbers<'a> {
    fn new(names: impl Iterator<Item = &'a String>) -> Self {
        let mut names: Vec<&str> = names.map(String::as_str).collect();
        names.sort_unstable();
        names.dedup();
        let of = names.iter().enumerate().map(|(number, name)| (*name, number)).collect();
        Numbers { names, of }
    }

    fn all(&self, names: &[String]) -> Vec<usize> {
        names.iter().map(|name| self.of[name.as_str()]).collect()
    }

    fn places(&self, items: &[String]) -> Vec<Place> {
        self.all(items).into_iter().enumerate().map(|(row, item)| Place { item, row }).collect()
    }

    fn back(&self, numbers: &[usize]) -> Vec<&'a str> {
        numbers.iter().map(|number| self.names[*number]).collect()
    }
}

/// Answers a question. The error says what's wrong with the question itself.
pub fn answer(question: &[u8]) -> Result<String, String> {
    let question: Question = serde_json::from_slice(question).map_err(|error| error.to_string())?;
    let answer = decide(&question).ok_or("an id is out of range, which is a bug in venation")?;
    serde_json::to_string(&answer).map_err(|error| error.to_string())
}

/// The same for JavaScript: `{"answer": ...}`, or `{"error": "..."}`.
pub fn reply(question: &[u8]) -> String {
    match answer(question) {
        Ok(text) => format!(r#"{{"answer":{text}}}"#),
        Err(why) => format!(r#"{{"error":{}}}"#, serde_json::Value::from(why)),
    }
}

fn decide(question: &Question) -> Option<Answer<'_>> {
    Some(match question {
        Question::Open { known, exist, matching } => {
            let numbers = Numbers::new(known.iter().chain(exist).chain(matching));
            let view = View { known: numbers.all(known), hidden: vec![], places: vec![] };
            let count = numbers.names.len();
            let opened = views::open_view(count, &view, &numbers.all(exist), &numbers.all(matching))?;
            Answer::Open { new: numbers.back(&opened.new), gone: numbers.back(&opened.gone) }
        }
        Question::Save { places, shown } => {
            let numbers = Numbers::new(places.iter().chain(shown));
            let view = View { known: vec![], hidden: vec![], places: numbers.places(places) };
            let saved = views::save_view(numbers.names.len(), view, vec![], &numbers.all(shown))?;
            Answer::Save { places: saved.places.iter().map(|place| place.row).collect() }
        }
        Question::Rename { exist, moves, known, hidden, places } => {
            let moved = moves.iter().flat_map(|(old, new)| [old, new]);
            let numbers = Numbers::new(exist.iter().chain(moved).chain(known).chain(hidden).chain(places));
            let moves = moves.iter().map(|(old, new)| Move { old: numbers.of[old.as_str()], new: numbers.of[new.as_str()] });
            let view = View { known: numbers.all(known), hidden: numbers.all(hidden), places: numbers.places(places) };
            let after = views::accept_rename(numbers.names.len(), &numbers.all(exist), &moves.collect(), &view);
            Answer::Rename(after.map(|after| Renamed {
                known: numbers.back(&after.known),
                hidden: numbers.back(&after.hidden),
                places: after.places.iter().map(|place| (numbers.names[place.item], place.row)).collect(),
            }))
        }
        Question::Suggest { pairs } => {
            let numbers = Numbers::new(pairs.iter().flat_map(|pair| [&pair.old, &pair.new]));
            let asked: Vec<Pair> = pairs.iter().map(|pair| Pair {
                old: numbers.of[pair.old.as_str()],
                new: numbers.of[pair.new.as_str()],
                shared: pair.shared,
                before: pair.before,
                after: pair.after,
                same_title: pair.same_title,
            }).collect();
            // No class is in two suggestions, so its two classes tell which pair one came from
            let mut position = HashMap::new();
            for (at, pair) in asked.iter().enumerate() {
                position.entry((pair.old, pair.new)).or_insert(at);
            }
            let chosen = views::suggest_renames(&asked);
            Answer::Suggest { pairs: chosen.iter().map(|pair| position[&(pair.old, pair.new)]).collect() }
        }
    })
}

#[cfg(test)]
mod tests {
    use super::{answer, reply};

    fn ask(question: &str) -> String {
        answer(question.as_bytes()).unwrap()
    }

    #[test]
    fn marks_what_is_new_and_gone() {
        let said = ask(r#"{"ask": "open", "known": ["b", "a", "c"], "exist": ["d", "a", "e", "c"], "matching": ["d", "a"]}"#);
        assert_eq!(said, r#"{"new":["d"],"gone":["b"]}"#);
    }

    #[test]
    fn saving_keeps_the_places_of_what_is_shown() {
        let said = ask(r#"{"ask": "save", "places": ["b", "a", "c"], "shown": ["c", "b", "x"]}"#);
        assert_eq!(said, r#"{"places":[0,2]}"#);
    }

    #[test]
    fn the_old_place_wins_wherever_it_is_in_the_list() {
        for (places, kept) in [(r#"["Old::In", "New::In", "z"]"#, "0"), (r#"["New::In", "Old::In", "z"]"#, "1")] {
            let said = ask(&format!(
                r#"{{"ask": "rename", "exist": ["New", "New::In", "z"], "moves": [["Old", "New"], ["Old::In", "New::In"]],
                "known": ["Old", "Old::In", "z"], "hidden": ["Old::In", "New::In"], "places": {places}}}"#
            ));
            let expected = format!(r#"{{"known":["New","New::In","z"],"hidden":["New::In"],"places":[["New::In",{kept}],["z",2]]}}"#);
            assert_eq!(said, expected);
        }
    }

    #[test]
    fn an_id_that_still_exists_does_not_move() {
        let said = ask(r#"{"ask": "rename", "exist": ["a", "b"], "moves": [["a", "b"]], "known": [], "hidden": [], "places": []}"#);
        assert_eq!(said, "null");
    }

    #[test]
    fn suggests_the_best_pairs_first() {
        let pair = |old, new, shared, title| {
            format!(r#"{{"old": "{old}", "new": "{new}", "shared": {shared}, "before": 4, "after": 4, "same_title": {title}}}"#)
        };
        let pairs = [pair("a", "x", 3, false), pair("a", "y", 4, false), pair("b", "x", 3, true), pair("c", "z", 2, true)];
        assert_eq!(ask(&format!(r#"{{"ask": "suggest", "pairs": [{}]}}"#, pairs.join(","))), r#"{"pairs":[1,2]}"#);
    }

    #[test]
    fn says_what_is_wrong_with_a_question() {
        let said: serde_json::Value = serde_json::from_str(&reply(br#"{"ask": "close"}"#)).unwrap();
        assert!(said["error"].as_str().unwrap().contains("unknown variant"));
    }
}
