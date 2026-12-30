//! Whether a `package.json` puts its package under a copyleft license.

use alloc::{string::String, vec::Vec};
use serde::de::{DeserializeOwned, IgnoredAny};

use super::{Terms, judge, names_gpl};

/// How many lists and objects can be around each other in a license.
const MOST_LEVELS: usize = 64;

/// Whether `path` is of the file that npm reads, and not of another whose name only ends so.
#[cfg(test)]
pub(crate) fn is_named_package_json(path: &str) -> bool {
    let name = path.rsplit(['/', '\\']).next();
    name.is_some_and(|name| name.eq_ignore_ascii_case("package.json"))
}

/// The line of the first license in a `package.json` that leaves no way around the GPL, LGPL or AGPL. `Err`
/// is the line where the file cannot be read, so that nobody can say what license it gives.
///
/// Each text counts by itself, also in a list, where some old packages meant a choice.
pub(crate) fn npm_copyleft(manifest: &str) -> Result<Option<usize>, usize> {
    // Some editors begin a file with this, and npm skips it.
    let manifest = manifest.strip_prefix('\u{feff}').unwrap_or(manifest);
    let mut first = None;
    for (key, value) in Json::new(manifest).fields()? {
        if gives_a_license(&key) {
            let terms = terms_in(value, 0)?;
            let copyleft = terms.into_iter().filter(|(_, terms)| terms.are_copyleft());
            first = first
                .into_iter()
                .chain(copyleft.map(|(line, _)| line))
                .min();
        }
    }
    Ok(first)
}

/// Whether a field with this name says what the license is. npm reads `license` and `licence`, and once read
/// `licenses`. Others such as `licenseComments` or `license-checker` have something else in them.
fn gives_a_license(key: &str) -> bool {
    let key = plain(key);
    let key = key.strip_prefix("spdx").unwrap_or(&key);
    let what = ["license", "licence"]
        .iter()
        .find_map(|license| key.strip_prefix(license));
    let kinds = ["", "s", "expression", "id", "identifier", "name", "type"];
    what.is_some_and(|what| kinds.contains(&what))
}

/// Whether a field of a license with this name says something about it and not which one it is, as the
/// `url` in `{"type": "MIT", "url": "…"}`.
fn is_an_aside(key: &str) -> bool {
    let asides = [
        "comment",
        "comments",
        "description",
        "file",
        "href",
        "link",
        "path",
        "text",
        "url",
    ];
    asides.contains(&&*plain(key))
}

/// `key` in lowercase and without what is between its words, as in `license_id` and `licenseId`.
fn plain(key: &str) -> String {
    let letters = key.chars().filter(|c| !matches!(c, '-' | '_' | ' '));
    letters.map(|c| c.to_ascii_lowercase()).collect()
}

/// Each license text and its one-based source line.
fn terms_in(mut value: Json<'_>, levels: usize) -> Result<Vec<(usize, Terms)>, usize> {
    let mut found = Vec::new();
    match value.text.as_bytes().first() {
        Some(b'[' | b'{') if levels == MOST_LEVELS => return Err(value.line),
        Some(b'"') => {
            let (license, source) = value.take::<String>()?;
            if !license.trim().is_empty() {
                found.push((source.line, judge_npm(&license)));
            }
        }
        Some(b'[') => {
            value.consume('[')?;
            while !value.text.starts_with(']') {
                let (_, entry) = value.take::<IgnoredAny>()?;
                found.extend(terms_in(entry, levels + 1)?);
                if !value.text.starts_with(']') {
                    value.consume(',')?;
                }
            }
        }
        Some(b'{') => {
            let fields = value.fields()?;
            let (asides, names): (Vec<_>, Vec<_>) =
                fields.into_iter().partition(|(key, _)| is_an_aside(key));
            for (_, name) in names {
                found.extend(terms_in(name, levels + 1)?);
            }
            // A URL cannot override a known permissive license. Nested
            // fields and ambiguous license declarations still need review.
            let is_free = !found.is_empty() && found.iter().all(|(_, terms)| terms.are_permissive);
            for (_, aside) in asides {
                if !(is_free && aside.text.starts_with('"')) {
                    found.extend(terms_in(aside, levels + 1)?);
                }
            }
        }
        // `null`, a number or a `bool`.
        _ => {}
    }
    Ok(found)
}

/// As [`judge`], but npm has a form of its own for a file with the license.
fn judge_npm(license: &str) -> Terms {
    let forms = ["SEE LICENSE IN ", "SEE LICENCE IN "];
    let file = forms.iter().find_map(|form| {
        let start = license.trim().get(..form.len())?;
        let is_one = start.eq_ignore_ascii_case(form);
        is_one.then(|| &license.trim()[form.len()..])
    });
    match file {
        Some(file) => Terms {
            are_permissive: false,
            name_gpl: names_gpl(file),
        },
        None => judge(license),
    }
}

// Borrow one complete JSON token using Serde's decoder. Enabling raw_value
// here would change how unrelated components deserialize ordinary objects.
struct Json<'a> {
    text: &'a str,
    line: usize,
}

impl<'a> Json<'a> {
    fn new(text: &'a str) -> Self {
        let mut source = Self { text, line: 1 };
        source.skip_space();
        source
    }

    fn advance(&mut self, bytes: usize) -> Self {
        let (text, rest) = self.text.split_at(bytes);
        let line = self.line;
        self.line += text.matches('\n').count();
        self.text = rest;
        Self { text, line }
    }

    fn skip_space(&mut self) {
        let trimmed = self.text.trim_start_matches([' ', '\t', '\r', '\n']);
        self.advance(self.text.len() - trimmed.len());
    }

    fn consume(&mut self, punctuation: char) -> Result<(), usize> {
        self.text = self.text.strip_prefix(punctuation).ok_or(self.line)?;
        self.skip_space();
        Ok(())
    }

    fn take<T: DeserializeOwned>(&mut self) -> Result<(T, Self), usize> {
        let mut tokens = serde_json::Deserializer::from_str(self.text).into_iter::<T>();
        let decoded = tokens
            .next()
            .ok_or(self.line)?
            .map_err(|error| self.line + error.line().saturating_sub(1))?;
        let token = self.advance(tokens.byte_offset());
        self.skip_space();
        Ok((decoded, token))
    }

    // Retain duplicate keys. Readers disagree on which occurrence counts.
    // Non-license values can be deeply nested, so skip them iteratively.
    fn fields(mut self) -> Result<Vec<(String, Self)>, usize> {
        self.consume('{')?;
        let mut entries = Vec::new();
        while !self.text.starts_with('}') {
            if !entries.is_empty() {
                self.consume(',')?;
            }
            let (key, _) = self.take::<String>()?;
            self.consume(':')?;
            let (_, value) = self.take::<IgnoredAny>()?;
            entries.push((key, value));
        }
        self.consume('}')?;
        if !self.text.is_empty() {
            return Err(self.line);
        }
        Ok(entries)
    }
}

#[cfg(test)]
mod tests {
    use alloc::{borrow::ToOwned, format, vec};
    use proptest::prelude::*;

    use super::*;

    #[test]
    fn only_the_file_that_npm_reads_has_its_name() {
        for name in ["package.json", "a/package.json", "a\\Package.JSON"] {
            assert!(is_named_package_json(name), "{name}");
        }
        for name in ["my-package.json", "a/b.package.json", "package.json/a", ""] {
            assert!(!is_named_package_json(name), "{name}");
        }
    }

    #[test]
    fn the_license_of_a_package_is_what_its_own_fields_say() {
        for (fields, line) in [
            (r#""license": "GPL-3.0-only""#, Some(2)),
            (r#""license": "MIT""#, None),
            (r#""license": "(MIT OR GPL-3.0-only)""#, None),
            (r#""license": "MIT AND GPL-3.0-only""#, Some(2)),
            (r#""license": "UNLICENSED""#, None),
            (r#""license": "SEE LICENSE IN LICENSE.md""#, None),
            (r#""license": "SEE LICENSE IN COPYING.GPL""#, Some(2)),
            (r#""license": "see licence in a/LGPL-2.1/LICENSE""#, Some(2)),
            // Only the name of a folder.
            (
                r#""license": "SEE LICENSE IN docs/general-public/LICENSE-MIT""#,
                None,
            ),
            (r#""license": null, "private": true"#, None),
            (r#""l\u0069cense": "\u0047PL-3.0-only""#, Some(2)),
            // Readers do not agree on which of the two counts.
            (r#""license": "GPL-3.0-only", "license": "MIT""#, Some(2)),
            ("\"license\": \"MIT\",\n\"licence\": \"LGPL-3.0\"", Some(3)),
            ("\"license\":\n\"GPL-3.0-only\"", Some(3)),
            (r#""SPDX-License-Identifier": "GPL-3.0-only""#, Some(2)),
            // The old forms of npm.
            (r#""license": {"type": "MIT", "url": "/gpl-3.0"}"#, None),
            (r#""license": {"type": "GPL", "url": "/mit"}"#, Some(2)),
            (r#""licenses": [{"type": "MIT"}, {"type": "ISC"}]"#, None),
            (
                "\"licenses\": [{\"type\": \"MIT\"},\n{\"type\": \"GPL\"}]",
                Some(3),
            ),
            (r#""licenses": ["MIT", "GPL-2.0"]"#, Some(2)),
            // What has no name that is known to be free is looked through.
            (
                r#""license": {"url": "https://www.gnu.org/licenses/gpl-3.0.html"}"#,
                Some(2),
            ),
            (
                r#""license": {"type": "a", "url": "/licenses/gpl-3.0"}"#,
                Some(2),
            ),
            (
                r#""license": {"type": "", "a": {"b": ["GPL-3.0"]}}"#,
                Some(2),
            ),
            (r#""license": {"type": "MIT", "name": "GPL-3.0"}"#, Some(2)),
            (
                r#""license": {"type": "ISC", "more": [{"license": "GPL-3.0-only"}]}"#,
                Some(2),
            ),
            (
                r#""license": {"type": "ISC", "more": {"a": "GPL-3.0-only"}}"#,
                Some(2),
            ),
            (
                r#""license": {"type": "ISC", "url": ["GPL-3.0-only"]}"#,
                Some(2),
            ),
            // Nor does it matter what else a field with a license is called.
            (
                r#""license": {"type": "ISC", "spdxExpression": "GPL-3.0-only"}"#,
                Some(2),
            ),
            (
                r#""license": {"type": "ISC", "a": "GPL-3.0-only"}"#,
                Some(2),
            ),
            // These are about something else.
            (
                r#""name": "gpl", "description": "The license is no GPL-3.0""#,
                None,
            ),
            (
                r#""dependencies": {"license": "npm:gpl-tools@1.0.0"}"#,
                None,
            ),
            (r#""license-checker": {"failOn": "GPL-3.0"}"#, None),
            (r#""licenseComments": "no GPL-3.0""#, None),
        ] {
            for start in ["", "\u{feff}"] {
                let manifest = format!("{start}{{\n{fields}\n}}\n");
                assert_eq!(npm_copyleft(&manifest), Ok(line), "{fields}");
            }
        }
    }

    #[test]
    fn preserves_duplicate_and_escaped_keys_and_tracks_source_lines() {
        let document = r#"{
            "build": [1e400, {"raw": "first\nsecond"}],
            "license": "MIT",
            "lic\u0065nse": [
                {"type": "GPL-3.0-only"}
            ],
            "license": "MIT"
        }"#;
        assert_eq!(npm_copyleft(document), Ok(Some(5)));
        for invalid in [
            r#"{"license":["MIT",]}"#,
            r#"{"license":"MIT" "license":"GPL-2.0"}"#,
            r#"{"license":{"type":"MIT",}}"#,
            r#"{"x": [1,}, "license": "MIT"}"#,
        ] {
            assert!(npm_copyleft(invalid).is_err(), "{invalid}");
        }
    }

    #[test]
    fn what_cannot_be_read_gives_no_license() {
        for (manifest, line) in [
            ("", 1),
            ("[]", 1),
            ("\"GPL-3.0-only\"", 1),
            ("{\n\"license\": \"MIT\",\n}", 3),
            ("{\n// no JSON\n\"license\": \"MIT\"}", 2),
            ("{\"license\": \"MIT\"}\n{}", 2),
            ("{\n\"license\":\n\"\\ud800\"}", 3),
        ] {
            assert_eq!(npm_copyleft(manifest), Err(line), "{manifest}");
        }
    }

    #[test]
    fn a_license_can_be_only_so_deep() {
        let nested = |levels: usize| {
            let (open, close) = ("[".repeat(levels), "]".repeat(levels));
            format!("{{\n\"license\": {open}\"GPL-3.0-only\"{close}}}")
        };
        assert_eq!(npm_copyleft(&nested(MOST_LEVELS)), Ok(Some(2)));
        for levels in [MOST_LEVELS + 1, 1_000_000] {
            assert_eq!(npm_copyleft(&nested(levels)), Err(2));
        }
        let beside = nested(MOST_LEVELS).replace("[\"", "[{\"type\": \"ISC\", \"a\": [\"");
        assert_eq!(npm_copyleft(&beside.replace("\"]", "\"]}]")), Err(2));
        let elsewhere = nested(1_000_000).replace("license", "a");
        assert_eq!(npm_copyleft(&elsewhere), Ok(None));
    }

    /// Licenses, lists of them and objects with them, and whether any in there is the GPL.
    fn licenses() -> impl Strategy<Value = (String, bool)> {
        let one = prop_oneof![
            Just(("\"GPL-3.0-only\"".to_owned(), true)),
            Just(("\"Apache-2.0\"".to_owned(), false)),
            Just(("\"\"".to_owned(), false)),
            Just(("null".to_owned(), false)),
        ];
        one.prop_recursive(5, 24, 4, |inner| {
            let list = prop::collection::vec(inner.clone(), 0..4).prop_map(|entries| {
                let (texts, are_gpl): (Vec<_>, Vec<_>) = entries.into_iter().unzip();
                (format!("[{}]", texts.join(",\n")), are_gpl.contains(&true))
            });
            let named = (
                prop::sample::select(vec!["type", "name", "id", "License"]),
                inner,
            )
                .prop_map(|(key, (text, is_gpl))| (format!("{{\"{key}\": {text}}}"), is_gpl));
            prop_oneof![list, named]
        })
    }

    proptest! {
        #[test]
        fn no_list_or_object_hides_a_license((license, is_gpl) in licenses()) {
            let manifest = format!("{{\"name\": \"a\",\n\"license\": {license}\n}}");
            let line = manifest.lines().position(|line| line.contains("GPL"));
            prop_assert_eq!(line.is_some(), is_gpl);
            prop_assert_eq!(npm_copyleft(&manifest), Ok(line.map(|line| line + 1)));
        }

        #[test]
        fn a_file_that_ends_too_early_is_not_read((license, _) in licenses(), cut: prop::sample::Index) {
            let manifest = format!("{{\"license\": {license}}}");
            prop_assert!(npm_copyleft(&manifest[..cut.index(manifest.len())]).is_err());
        }

        #[test]
        fn no_text_is_too_odd(text in "(\\PC|[\\[\\]{}:,\"\\\\\n]|\"license\":|GPL){0,30}") {
            let _ = npm_copyleft(&text);
            let _ = npm_copyleft(&format!("{{\"license\": {text}}}"));
        }
    }
}
