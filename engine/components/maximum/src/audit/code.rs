//! Which characters of a source file are code, for rules that a comment must not set off.
//!
//! Only what surely is a comment or a literal is blanked. Whatever has no end, as in half a file or in
//! another language, stays as it is, with all that follows.

use alloc::{format, string::String, vec, vec::Vec};

mod lean;
pub(crate) use lean::{char_len as lean_char_len, lean_code_without_literals};
pub use lean::{is_in_a_name as is_in_a_lean_name, lean_code, names_doc_verso};

/// `source` with a space for every character of a comment, a string or a character literal, and of a
/// first line that is for a shell. Lines keep their numbers.
///
/// Before the edition of 2021, `cr"a"` was a name and then any other string. Nothing in a file tells
/// its edition, so there is a second reading if it can be right. Each is only good by itself: a word of
/// one next to a mark of the other is no code.
pub(crate) fn rust_readings(source: &str) -> Vec<String> {
    let (newer, newer_end) = read_rust(source, true);
    let mut readings = vec![newer];
    if source.contains("cr#") || source.contains("cr\"") {
        let (older, older_end) = read_rust(source, false);
        if (newer_end, older_end) != (End::Reached, End::Missing) {
            readings.push(older);
        }
    }
    readings
}

/// How far a file could be read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum End {
    Reached,
    /// Something has no end, so this is no way to read a file that compiles.
    Missing,
    /// It is not known what comes next, so nothing is known of the rest.
    Unclear,
}

/// The code of a file in which `cr"a"` is a string or not.
fn read_rust(source: &str, has_c_strings: bool) -> (String, End) {
    let mut code = Code::of(source);
    let mut is_unclear = false;
    // Where the last `'r#`, and each `r#` right after it, ends. Only since the edition of 2021 is `'r#r` one
    // lifetime, so one edition has the start of a name there and the other has a whole one before it.
    let mut lifetime_end = None;
    match shebang_len(source) {
        Some(len) => code.blank(Some(len)),
        None => code.keep(source.len()),
    }
    while let Some(next) = code.rest.chars().next() {
        let rest = code.rest;
        match next {
            '/' if rest.starts_with("//") => code.blank(Some(line_len(rest))),
            '/' if rest.starts_with("/*") => code.blank(nested_len(rest, "/*", "*/")),
            '"' => code.blank_literal(string_len(rest)),
            '\'' => match word_len(&rest[1..]) {
                // The name of a lifetime is never the start of a string.
                name if name > 0 && rest.chars().nth(2) != Some('\'') => {
                    code.keep(1 + name);
                    lifetime_end = code.end_of_a_mark().filter(|_| &rest[1..=name] == "r");
                }
                _ => code.blank_literal(char_len(rest)),
            },
            _ => match word_len(rest) {
                0 => code.keep(next.len_utf8()),
                word => {
                    let is_in_a_lifetime = lifetime_end == Some(code.kept.len());
                    code.keep(word);
                    let string = code.rest;
                    match &rest[..word] {
                        "r" | "br" | "cr" if is_in_a_lifetime && is_raw_string(string) => {
                            is_unclear = true;
                            code.keep_all();
                        }
                        "r" if is_in_a_lifetime => lifetime_end = code.end_of_a_mark(),
                        _ if is_in_a_lifetime => {}
                        // All of `r#r` is a name, so no string starts with the second one.
                        "r" if raw_name_len(string) > 0 => code.keep(raw_name_len(string)),
                        "r" | "br" | "cr" if !is_raw_string(string) => {}
                        "r" | "br" => code.blank_literal(raw_string_len(string)),
                        "cr" if has_c_strings => code.blank_literal(raw_string_len(string)),
                        _ => {}
                    }
                }
            },
        }
    }
    let end = match code.unsure_from {
        None => End::Reached,
        Some(_) if is_unclear => End::Unclear,
        Some(_) => End::Missing,
    };
    (code.kept, end)
}

struct Code<'a> {
    rest: &'a str,
    kept: String,
    /// Where in `kept` everything stays as it was, as something has no end or may be read in two ways.
    unsure_from: Option<usize>,
}

impl<'a> Code<'a> {
    fn of(source: &'a str) -> Self {
        Self {
            rest: source,
            kept: String::with_capacity(source.len()),
            unsure_from: None,
        }
    }

    fn keep(&mut self, len: usize) {
        let (kept, rest) = self.rest.split_at(len);
        self.kept.push_str(kept);
        self.rest = rest;
    }

    /// Keeps the next `len` bytes, but with a `0` for each character that is no letter or digit of ASCII, and no
    /// `_`. No rule looks for a word with a digit, so this makes none that one looks for.
    fn keep_as_a_word(&mut self, len: usize) {
        let (word, rest) = self.rest.split_at(len);
        let is_plain = |c: char| c.is_ascii_alphanumeric() || c == '_';
        self.kept
            .extend(word.chars().map(|c| if is_plain(c) { c } else { '0' }));
        self.rest = rest;
    }

    /// Where in `kept` a `#` will end, if that is next.
    fn end_of_a_mark(&self) -> Option<usize> {
        self.rest.starts_with('#').then_some(self.kept.len() + 1)
    }

    fn keep_all(&mut self) {
        self.unsure_from = Some(self.kept.len());
        self.keep(self.rest.len());
    }

    /// Blanks the next `len` bytes, or keeps everything from here on if it is not known how many.
    fn blank(&mut self, len: Option<usize>) {
        let Some(len) = len else {
            return self.keep_all();
        };
        let (blanked, rest) = self.rest.split_at(len);
        let blanks = blanked.chars().map(|c| if c == '\n' { '\n' } else { ' ' });
        self.kept.extend(blanks);
        self.rest = rest;
    }

    /// The same for a literal. A name right after it is a part of it, even one such as `r` or
    /// `unsafe`, as macros are given.
    fn blank_literal(&mut self, len: Option<usize>) {
        self.blank(len);
        self.blank(Some(word_len(self.rest)));
    }
}

/// What is white space in Rust. `trim` takes other characters for it too, but not all of these.
const fn is_rust_space(c: char) -> bool {
    matches!(
        c,
        '\t'..='\r' | ' ' | '\u{85}' | '\u{200e}' | '\u{200f}' | '\u{2028}' | '\u{2029}'
    )
}

/// The length of the line that a Rust file starts with if a shell is to run it, or 0. As for the
/// compiler, `#!` starts an attribute if the next that is neither space nor a comment is a bracket.
/// `None` if a comment there has no end.
fn shebang_len(source: &str) -> Option<usize> {
    let Some(after) = source
        .strip_prefix('\u{feff}')
        .unwrap_or(source)
        .strip_prefix("#!")
    else {
        return Some(0);
    };
    let is_one_of = |rest: &str, starts: &[&str]| starts.iter().any(|it| rest.starts_with(it));
    let mut rest = after.trim_start_matches(is_rust_space);
    loop {
        // What documents something counts, as an attribute does.
        let is_line = rest.starts_with("//")
            && (rest.starts_with("////") || !is_one_of(rest, &["///", "//!"]));
        let is_block = rest.starts_with("/*")
            && (is_one_of(rest, &["/***", "/**/"]) || !is_one_of(rest, &["/**", "/*!"]));
        let comment = if is_line {
            line_len(rest)
        } else if is_block {
            nested_len(rest, "/*", "*/")?
        } else {
            break;
        };
        rest = rest[comment..].trim_start_matches(is_rust_space);
    }
    Some(if rest.starts_with('[') {
        0
    } else {
        line_len(source)
    })
}

fn line_len(rest: &str) -> usize {
    rest.find('\n').unwrap_or(rest.len())
}

/// Whether this can be in a Rust name or number. In a file that compiles, all that is not ASCII is, but
/// for white space, what is in comments and literals, and a mark at the start of the file.
pub(crate) const fn is_in_a_rust_word(c: char) -> bool {
    c.is_ascii_alphanumeric() || c == '_' || !c.is_ascii() && !is_rust_space(c) && c != '\u{feff}'
}

/// The length of the Rust name, or the number, that `rest` starts with.
fn word_len(rest: &str) -> usize {
    rest.find(|c| !is_in_a_rust_word(c)).unwrap_or(rest.len())
}

/// The length of a comment from `open` to `close`, which others can be in. Each of the two is the other in
/// reverse and has two ASCII characters.
fn nested_len(rest: &str, open: &str, close: &str) -> Option<usize> {
    let (mut depth, mut at) = (0, 0);
    loop {
        // So every byte that may start one is where a character starts.
        at += rest.as_bytes()[at..]
            .iter()
            .position(|byte| open.as_bytes().contains(byte))?;
        if rest[at..].starts_with(open) {
            (depth, at) = (depth + 1, at + 2);
        } else if rest[at..].starts_with(close) {
            (depth, at) = (depth - 1, at + 2);
            if depth == 0 {
                return Some(at);
            }
        } else {
            at += 1;
        }
    }
}

/// The length of a string in which a backslash escapes.
fn string_len(rest: &str) -> Option<usize> {
    let mut at = 1;
    loop {
        at += rest.as_bytes()[at..]
            .iter()
            .position(|byte| b"\\\"".contains(byte))?;
        if rest.as_bytes()[at] == b'"' {
            return Some(at + 1);
        }
        at += 1 + rest[at + 1..].chars().next()?.len_utf8();
    }
}

/// The length of the `#` and the name after the `r` of a name such as `r#unsafe`, or 0 if it is none.
fn raw_name_len(rest: &str) -> usize {
    match rest.strip_prefix('#').map(word_len) {
        Some(len) if len > 0 => 1 + len,
        _ => 0,
    }
}

fn hashes_len(rest: &str) -> usize {
    rest.len() - rest.trim_start_matches('#').len()
}

fn is_raw_string(rest: &str) -> bool {
    rest[hashes_len(rest)..].starts_with('"')
}

/// The length of a string without escapes, from its first `#` or its quote.
fn raw_string_len(rest: &str) -> Option<usize> {
    let hashes = hashes_len(rest);
    let close = format!("\"{}", &rest[..hashes]);
    let start = hashes + 1;
    rest[start..]
        .find(&close)
        .map(|end| start + end + close.len())
}

/// The length of a Rust character literal, if it is a good one.
fn char_len(rest: &str) -> Option<usize> {
    let inside = &rest[1..];
    let len = match inside.strip_prefix('\\') {
        Some(escape) => 1 + escape_len(escape)?,
        None => inside.chars().next().filter(|&c| c != '\'')?.len_utf8(),
    };
    inside[len..].starts_with('\'').then_some(len + 2)
}

/// The length of what is after the backslash in a character literal, if Rust has such an escape.
fn escape_len(rest: &str) -> Option<usize> {
    match rest.chars().next()? {
        'n' | 'r' | 't' | '0' | '\\' | '\'' | '"' => Some(1),
        'x' => {
            let digits = rest.as_bytes().get(1..3)?;
            digits.iter().all(u8::is_ascii_hexdigit).then_some(3)
        }
        'u' => {
            let digits = rest[1..].strip_prefix('{')?;
            let len = digits.find(|c: char| !c.is_ascii_hexdigit() && c != '_')?;
            digits[len..].starts_with('}').then_some(len + 3)
        }
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    /// The words of `code`, for what is left of it.
    fn words(code: &str) -> Vec<&str> {
        code.split(|c: char| !(c.is_alphanumeric() || c == '_'))
            .filter(|word| !word.is_empty())
            .collect()
    }

    #[test]
    fn only_the_code_of_a_rust_file_is_left() {
        for (source, left) in [
            ("a // x\nb /// y\nc //! z", vec!["a", "b", "c"]),
            ("a /* x /* y */ z */ b /**/ c", vec!["a", "b", "c"]),
            ("a \"x \\\" y \\\\\" b", vec!["a", "b"]),
            ("a \"// x\" b \"/* y\" c", vec!["a", "b", "c"]),
            ("a \"x\n// y\" b", vec!["a", "b"]),
            ("r\"x\\\" b r#\"y \" z\"# c", vec!["r", "b", "r", "c"]),
            ("br##\"x \"# y\"## a b\"z\" c", vec!["br", "a", "b", "c"]),
            (
                "f('\"') a '\"' b '\\'' c '\\\\' d",
                vec!["f", "a", "b", "c", "d"],
            ),
            ("'\\u{10_FFFF}' a '\u{2014}' b", vec!["a", "b"]),
            (
                "'\\x7F' a '\\0' b'\\\\' c '\\'' d",
                vec!["a", "b", "c", "d"],
            ),
            (
                "fn f<'a>(x: &'a str, y: 'x') // z",
                vec!["fn", "f", "a", "x", "a", "str", "y"],
            ),
            ("vowel\"x\" a", vec!["vowel", "a"]),
            ("a cr#\"x \" y\"#; b\n// z\nc", vec!["a", "cr", "b", "c"]),
            ("a cr\"x \\\" b // y\n\"z\"", vec!["a", "cr", "b"]),
            ("a /\\ b / c", vec!["a", "b", "c"]),
            ("a\u{200e}r\"b\" // c\nd", vec!["a", "r", "d"]),
            ("a\u{2028}br#\"b\"# // c\nd", vec!["a", "br", "d"]),
            (
                "fn f<'℘>(x: &'℘ str, y: 'a\u{301}) {} // z\nb",
                vec!["fn", "f", "x", "str", "y", "a", "b"],
            ),
            ("℘r\"x \\\" y\" a // z", vec!["r", "a"]),
            // How the compiler takes them in any edition.
            ("'r#r#tag a // y", vec!["r", "r", "tag", "a"]),
            ("&'r r\"\\\" a // y", vec!["r", "r", "a"]),
            ("'r#r r\"\\\" a // y", vec!["r", "r", "r", "a"]),
            ("'r#r#r#r #r a // y", vec!["r", "r", "r", "r", "r", "a"]),
            ("'r#r#b\"x\\\" y\" a // z", vec!["r", "r", "b", "a"]),
            ("'r#r a r\"\\\" b // y", vec!["r", "r", "a", "r", "b"]),
            ("r#r\" \\\" x \" a // y", vec!["r", "r", "a"]),
            ("r#br\" \\\" x \" a // y", vec!["r", "br", "a"]),
            ("r#r#r\"x\" a\n// y\nb", vec!["r", "r", "r", "a", "b"]),
            ("r#r r\"x\\\" a // y", vec!["r", "r", "r", "a"]),
            ("r#r#\"x\"# a // y", vec!["r", "r", "a"]),
            ("r#a\"x\"r#b'\"' c // y", vec!["r", "a", "b", "c"]),
            ("m!(e\u{301}r\"\\\" x \")", vec!["m", "e", "r"]),
            ("'℘' a '\u{301}' b '🦀' c", vec!["a", "b", "c"]),
        ] {
            for code in rust_readings(source) {
                assert_eq!(words(&code), left, "{source}");
            }
        }
    }

    #[test]
    fn what_only_looks_like_a_literal_hides_nothing() {
        for source in [
            "#!/bin/sh \"\nunsafe // \"",
            "\u{feff}#!/bin/sh /*\nunsafe // */",
            "\u{feff}\u{feff}#!/bin/unsafe",
            "#! [a] /* unsafe",
            "#!\u{200e}[a] unsafe",
            "#! // a\n\u{200f}\u{85}/* a */\u{2028}[a] unsafe",
            "#! /* [a] */ /bin/sh \"\nunsafe // \"",
            "#!/// \"\n[a] unsafe // \"",
            "#! /* a [a] unsafe",
            "m!('r\"\\\"\"); unsafe",
            "m!('a' unsafe '\"')",
            "m!('\\u{0_0_0_0_2_2}' unsafe '\"')",
            "m!(\"a\"r\"\\\"\" unsafe \"\")",
            "a('\\n; unsafe { b() } let c = 'x')",
            "a('\\x4 unsafe ')",
            "a('\\x4g unsafe ')",
            "a('\\u{41 unsafe ')",
            "a('\\u41 unsafe ')",
            "a('\\q' unsafe)",
            "a('\\nn' unsafe)",
            "m!('r#r#r\" unsafe \")",
            "m!('r#r#r#r\"x\\\" unsafe)",
            "m!('r#r#br\"x\\\" unsafe)",
            "m!('r#r#\"x\" unsafe \"#)",
            "m!('r#r\"x\\\" unsafe)",
            "m!('r#r\"x\\\"\" unsafe \"\")",
            "m!('r#r#r\"x\\\"\" unsafe \"\")",
            "m!('r#br#\"x\" unsafe \"#)",
            "m!(ar#r\"x\\\" unsafe) // \"",
            "m!(r#a#unsafe)",
            "m!(cr\"\\\" unsafe \")",
            "m!(cr\"\\\" unsafe \"); // \"",
            "m!(cr#\"a \" unsafe \" \"#); // \"",
            "m!(cr#\"\"#); r\"\"; unsafe",
            "m!(cr#\"a \"); unsafe {} m!(r#r\" b\"#);",
            "m!(cr#\"a \"); unsafe {} m!(e\u{301}r\" b\"#);",
            "m!('' unsafe '\"')",
        ] {
            let readings = rust_readings(source);
            let mut readings = readings.iter().map(|code| words(code));
            assert!(readings.any(|code| code.contains(&"unsafe")), "{source}");
        }
    }

    #[test]
    fn what_has_no_end_hides_nothing() {
        for source in ["a /* b", "a /* /* b */ c", "a \"b", "a r#\"b\"", "a \"b\\"] {
            assert_eq!(rust_readings(source), [source]);
        }
    }

    #[test]
    fn a_long_file_is_soon_read() {
        let started = std::time::Instant::now();
        for many in [
            "/*",
            "/",
            "'",
            "'\\",
            "r#",
            "cr#\"",
            "\"",
            "\\\"",
            "'a",
            "#",
            "br##\"\"#",
        ] {
            let source = many.repeat(500_000 / many.len());
            let readings = rust_readings(&source);
            assert!(readings.iter().all(|code| code.len() == source.len()));
        }
        assert!(started.elapsed() < std::time::Duration::from_secs(20));
    }

    proptest! {
        #[test]
        fn every_character_is_kept_or_blanked_where_it_is(
            source in "([a-z \u{2014}]|\n|//|/\\*|\\*/|(r|br|cr)?#{0,2}\"|'|\\\\){0,40}",
        ) {
            for code in rust_readings(&source) {
                prop_assert_eq!(code.chars().count(), source.chars().count());
                for (left, was) in code.chars().zip(source.chars()) {
                    prop_assert!(left == was || (left == ' ' && was != '\n'));
                }
            }
        }
    }
}
