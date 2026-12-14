use crate::proof_tooling::{Error, ErrorCode};

const WORDS: &[&str] = &[
    "structure",
    "inductive",
    "def",
    "impl_def",
    "abbrev",
    "opaque",
    "axiom",
    "class",
    "instance",
];
type Result<T> = std::result::Result<T, Error>;

fn error(detail: impl Into<String>) -> Error {
    Error::new(ErrorCode::DeclarationSharing, "Lean", detail)
}

pub(crate) fn header(block: &str) -> &str {
    block.split('\n').next().unwrap_or("")
}

pub(crate) fn declarations(source: &str) -> Result<Vec<&str>> {
    let begin = source
        .find("/-- ")
        .ok_or_else(|| error("generated declaration envelope"))?;
    let end = source
        .rfind("\nend ")
        .filter(|end| *end > begin)
        .ok_or_else(|| error("generated declaration envelope"))?;
    let source = &source[begin..end];
    let mut starts = vec![0];
    starts.extend(source.match_indices("\n/-- ").map(|(index, _)| index + 1));
    starts.push(source.len());
    Ok(starts
        .windows(2)
        .map(|pair| &source[pair[0]..pair[1]])
        .filter(|block| !block.trim().is_empty())
        .collect())
}

pub(crate) fn exact<'a>(blocks: &[&'a str], name: &str) -> Result<&'a str> {
    let found = blocks
        .iter()
        .filter(|block| header(block) == name)
        .collect::<Vec<_>>();
    if found.len() == 1 {
        Ok(found[0])
    } else {
        Err(error(format!("expected one declaration: {name}")))
    }
}

pub(crate) fn js_whitespace(c: char) -> bool {
    matches!(c, '\u{0009}'..='\u{000d}' | ' ' | '\u{00a0}' | '\u{1680}' | '\u{2000}'..='\u{200a}' | '\u{2028}' | '\u{2029}' | '\u{202f}' | '\u{205f}' | '\u{3000}' | '\u{feff}')
}

pub(crate) fn body(block: &str) -> Result<String> {
    let mut offset = 0;
    let mut start = None;
    for line in block.split_inclusive('\n') {
        if ["structure", "inductive", "def", "impl_def"]
            .iter()
            .any(|word| {
                line.strip_prefix(word)
                    .is_some_and(|tail| tail.chars().next().is_some_and(js_whitespace))
            })
        {
            start = Some(offset);
            break;
        }
        offset += line.len();
    }
    let source = block
        .get(start.ok_or_else(|| error("declaration body"))?..)
        .ok_or_else(|| error("declaration body"))?
        .replace("minerva.metis.", "metis.");
    Ok(source
        .split(js_whitespace)
        .filter(|part| !part.is_empty())
        .collect::<Vec<_>>()
        .join(" "))
}

fn is_word(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_'
}

pub(crate) fn declaration_count(source: &str, modifiers: bool) -> usize {
    source
        .lines()
        .filter(|line| {
            let mut line = if modifiers {
                line.trim_start_matches(js_whitespace)
            } else {
                *line
            };
            if modifiers {
                loop {
                    let found = ["private", "protected", "noncomputable"]
                        .iter()
                        .find_map(|word| {
                            line.strip_prefix(word)
                                .filter(|tail| tail.chars().next().is_some_and(js_whitespace))
                        });
                    if let Some(tail) = found {
                        line = tail.trim_start_matches(js_whitespace);
                    } else {
                        break;
                    }
                }
            }
            WORDS.iter().any(|word| {
                line.strip_prefix(word)
                    .is_some_and(|tail| tail.chars().next().is_none_or(|c| !is_word(c)))
            })
        })
        .count()
}

pub(crate) fn body_declarations(body: &str) -> usize {
    body.split(|c| !is_word(c))
        .filter(|word| WORDS.contains(word))
        .count()
}
