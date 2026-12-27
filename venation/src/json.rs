//! JSON, but strict: a key that's there twice is an error, instead of the last one winning.

use serde::de::{DeserializeSeed, Deserializer, Error, MapAccess, SeqAccess, Visitor};
use serde_json::{Map, Value};
use std::fmt;

/// Each `else if` adds two levels, so this is far more than any code needs.
const DEEPEST: usize = 10_000;

/// Enough for `DEEPEST` levels, even in a debug build.
const STACK: usize = 512 << 20;

/// Parses a file strictly, and runs `then` on it.
pub fn with_parsed<T: Send>(
    text: &[u8],
    then: impl FnOnce(&Value) -> Result<T, String> + Send,
) -> Result<T, String> {
    deep(text, |text| then(&parse(text)?))
}

/// Runs `read` with a big stack, unless the text is nested too deep even for that. It's for
/// code that calls itself for each level.
pub fn deep<T: Send>(
    text: &[u8],
    read: impl FnOnce(&[u8]) -> Result<T, String> + Send,
) -> Result<T, String> {
    if depth(text) > DEEPEST {
        return Err(format!("it's nested more than {DEEPEST} levels deep"));
    }
    std::thread::scope(|scope| {
        std::thread::Builder::new()
            .stack_size(STACK)
            .spawn_scoped(scope, || read(text))
            .map_err(|error| format!("there's no memory to read it: {error}"))?
            .join()
            .unwrap_or_else(|panic| std::panic::resume_unwind(panic))
    })
}

/// Parses into types that have no limit on depth. Call it from `deep`.
pub fn typed<T: serde::de::DeserializeOwned>(text: &[u8]) -> Result<T, String> {
    let mut json = serde_json::Deserializer::from_slice(text);
    json.disable_recursion_limit();
    let value = T::deserialize(&mut json).map_err(|error| error.to_string())?;
    json.end().map_err(|error| error.to_string())?;
    Ok(value)
}

fn parse(text: &[u8]) -> Result<Value, String> {
    let mut json = serde_json::Deserializer::from_slice(text);
    json.disable_recursion_limit();
    let value = Strict.deserialize(&mut json).map_err(|error| error.to_string())?;
    json.end().map_err(|error| error.to_string())?;
    Ok(value)
}

/// How many lists and objects are open at once, at most.
fn depth(text: &[u8]) -> usize {
    let (mut open, mut most) = (0usize, 0);
    let (mut quoted, mut escaped) = (false, false);
    for byte in text {
        if quoted {
            match byte {
                _ if escaped => escaped = false,
                b'\\' => escaped = true,
                b'"' => quoted = false,
                _ => {}
            }
            continue;
        }
        match byte {
            b'"' => quoted = true,
            b'[' | b'{' => {
                open += 1;
                most = most.max(open);
            }
            b']' | b'}' => open = open.saturating_sub(1),
            _ => {}
        }
    }
    most
}

#[derive(Clone, Copy)]
struct Strict;

impl<'de> DeserializeSeed<'de> for Strict {
    type Value = Value;

    fn deserialize<D: Deserializer<'de>>(self, json: D) -> Result<Value, D::Error> {
        json.deserialize_any(self)
    }
}

impl<'de> Visitor<'de> for Strict {
    type Value = Value;

    fn expecting(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.write_str("JSON")
    }

    fn visit_unit<E>(self) -> Result<Value, E> {
        Ok(Value::Null)
    }

    fn visit_bool<E>(self, value: bool) -> Result<Value, E> {
        Ok(value.into())
    }

    fn visit_i64<E>(self, value: i64) -> Result<Value, E> {
        Ok(value.into())
    }

    fn visit_u64<E>(self, value: u64) -> Result<Value, E> {
        Ok(value.into())
    }

    fn visit_f64<E>(self, value: f64) -> Result<Value, E> {
        Ok(value.into())
    }

    fn visit_str<E>(self, value: &str) -> Result<Value, E> {
        Ok(value.into())
    }

    fn visit_seq<A: SeqAccess<'de>>(self, mut list: A) -> Result<Value, A::Error> {
        let mut found = Vec::new();
        while let Some(value) = list.next_element_seed(self)? {
            found.push(value);
        }
        Ok(found.into())
    }

    fn visit_map<A: MapAccess<'de>>(self, mut object: A) -> Result<Value, A::Error> {
        let mut found = Map::new();
        while let Some(key) = object.next_key::<String>()? {
            if found.contains_key(&key) {
                return Err(A::Error::custom(format!("{key:?} is there twice")));
            }
            let value = object.next_value_seed(self)?;
            found.insert(key, value);
        }
        Ok(found.into())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn reads_what_serde_json_reads() {
        let text = r#"{"b": [1, -2, 2.5, true, null, "\"[é"], "a": {}}"#;
        assert_eq!(parse(text.as_bytes()).unwrap(), serde_json::from_str::<Value>(text).unwrap());
    }

    #[test]
    fn refuses_a_repeated_key() {
        let error = parse(br#"{"a": {"cpp:f()": [], "cpp:f()": []}}"#).unwrap_err();
        assert!(error.contains("\"cpp:f()\" is there twice"), "{error}");
        assert!(parse(br#"[{"a": 1}, {"a": 1}]"#).is_ok());
    }

    #[test]
    fn refuses_more_after_the_end() {
        assert!(parse(b"{} {}").is_err());
    }

    #[test]
    fn survives_deep_nesting() {
        let nested = |levels: usize| "[".repeat(levels) + &"]".repeat(levels);
        let is_list = |value: &Value| Ok(value.is_array());
        assert_eq!(with_parsed(nested(DEEPEST).as_bytes(), is_list), Ok(true));
        assert!(with_parsed(nested(DEEPEST + 1).as_bytes(), is_list).is_err());
        assert_eq!(depth(br#"["[[\"[[", {}]"#), 2);
    }
}
