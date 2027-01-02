//! Which characters of a Lean file are in comments, for rules that those must not set off.

use super::{Code, line_len, nested_len, string_len};
use alloc::{string::String, vec::Vec};
use core::num::NonZeroUsize;

/// Whether `text` names the option `doc.verso` (optionally prefixed with `weak.`) or one below it,
/// with which Lean runs code in documentation.
pub fn names_doc_verso(text: &str) -> bool {
    let is_in_a_part = |c: char| c.is_alphanumeric() || is_in_a_name(c);
    // As in `«doc».«verso»` or `«weak».«doc».«verso»`.
    let text = text.replace(['«', '»'], "");
    text.match_indices("doc.verso").any(|(at, name)| {
        let before = &text[..at];
        let before = before.strip_suffix("weak.").unwrap_or(before);
        let after = &text[at + name.len()..];
        !before.ends_with(|c| is_in_a_part(c) || c == '.') && !after.starts_with(is_in_a_part)
    })
}

/// `source` with a space for every character that surely is in a comment. Lines keep their numbers. What surely
/// is a name in `«»` has a `0` for all in it but `_` and the letters and digits of ASCII, so that it is one word
/// for every rule, as it is for Lean.
///
/// Those that a file imports can define any token, also one with a quote, a brace or a `--` in it. But no
/// token has white space in it, or starts with a quote, except for `''`. So a comment, a string, a character
/// or a name in `«»` is only taken for one right after white space. After anything else that could be one, all
/// stays, and so it does after a string with a brace, as Lean may run what is in that, from documentation on if
/// `runs_docs`, and once the file may define a parser, as that can read the text in its own way. A module that
/// it imports could do that too, but is trusted not to: whoever wrote the file did not choose what there is to
/// import.
pub fn lean_code(source: &str, runs_docs: bool) -> String {
    read_lean(source, runs_docs, false)
}

/// Like [`lean_code`], except the contents of unambiguous string literals and confidently
/// recognized guillemet-quoted identifiers are blanked (keeping outer delimiters and line
/// numbers), and recognized character literals are replaced with quoted spaces (`"..."`) so a
/// closing `'` cannot masquerade as an identifier apostrophe before a following keyword.
/// Opening backticks after a Verso role delimit code instead of quoting a Lean name.
pub(crate) fn lean_code_without_literals(source: &str, runs_docs: bool) -> String {
    let kept = read_lean(source, runs_docs, true);
    if !runs_docs || !kept.contains('`') {
        return kept;
    }
    // An earlier ambiguity can leave the rest of the file unfiltered, including later docs.
    let mut code = Code::of(&kept);
    while let Some(start) = code.rest.find("/-") {
        code.keep(start);
        if !starts_doc(code.rest) {
            code.keep(2);
            continue;
        }
        keep_verso_doc(&mut code);
    }
    code.keep_all();
    code.kept
}

fn starts_doc(rest: &str) -> bool {
    rest.starts_with("/--") || rest.starts_with("/-!")
}

fn keep_verso_doc(code: &mut Code<'_>) {
    fn escaped(prefix: &str) -> bool {
        let slashes = prefix.len() - prefix.trim_end_matches('\\').len();
        !slashes.is_multiple_of(2)
    }

    // Consume the complete opener so the last dash of `/--` cannot close `/--/`.
    code.keep(3);
    // An opener retained inside a string can surround a real doc. Give each nested
    // comment its own delimiters and restore the surrounding span on close.
    let mut parents = Vec::new();
    let mut span: Option<NonZeroUsize> = None;
    while let Some(start) = code.rest.find(['/', '-', '`']) {
        let (before, rest) = code.rest.split_at(start);
        code.keep(start);
        if rest.starts_with("/-") {
            parents.push(span.take());
            code.keep(if starts_doc(rest) { 3 } else { 2 });
            continue;
        }
        if rest.starts_with("-/") {
            code.keep(2);
            let Some(parent) = parents.pop() else {
                return;
            };
            span = parent;
            continue;
        }
        // Verso prose escapes a single character. Inside code, backslashes are literal.
        if !rest.starts_with('`') || (span.is_none() && escaped(before)) {
            code.keep(1);
            continue;
        }
        let width = rest.len() - rest.trim_start_matches('`').len();
        if let Some(open) = span {
            // A shorter run can quote a Lean name, even right after a structure literal.
            if width == open.get() {
                span = None;
            }
        } else {
            // Track plain code too, since its closing delimiter can follow a brace.
            span = NonZeroUsize::new(width);
            let intro = before.strip_suffix('[').unwrap_or(before);
            if let Some(prefix) = intro.strip_suffix('}')
                && !escaped(prefix)
            {
                code.blank(Some(width));
                continue;
            }
        }
        code.keep(width);
    }
    code.keep_all();
}

fn read_lean(source: &str, runs_docs: bool, blank_literals: bool) -> String {
    let mut code = Code::of(source);
    while let Some(next) = code.rest.chars().next() {
        let rest = code.rest;
        let is_apart = code.kept.is_empty() || code.kept.ends_with([' ', '\n', '\r']);
        let len = match next {
            // `/--/` looks like a whole comment, but is only the start of one.
            _ if rest.starts_with("/--/") => None,
            _ if runs_docs && starts_doc(rest) => None,
            '-' if rest.starts_with("--") && is_apart => {
                code.blank(Some(line_len(rest)));
                continue;
            }
            '/' if rest.starts_with("/-") && is_apart => {
                code.blank(nested_len(rest, "/-", "-/"));
                continue;
            }
            '-' | '/' if rest.starts_with("--") || rest.starts_with("/-") => None,
            '"' => {
                let len = string_len(rest).filter(|&len| is_apart && !rest[..len].contains('{'));
                if blank_literals {
                    match len {
                        Some(len) => {
                            // Keep outer quotes so `is_apart` for the next token matches `lean_code`.
                            code.keep(1);
                            code.blank(Some(len - 2));
                            code.keep(1);
                        }
                        None => code.keep_all(),
                    }
                    continue;
                }
                len
            }
            '\'' => match char_len(rest) {
                Some(len) if is_apart => {
                    if blank_literals {
                        // Replace recognized char literals with equal-length quoted spaces so
                        // `is_apart` stays false like `lean_code` without leaving a trailing `'`.
                        code.kept.push('"');
                        code.rest = &code.rest[1..];
                        code.blank(Some(len - 2));
                        code.kept.push('"');
                        code.rest = &code.rest[1..];
                        continue;
                    }
                    Some(len)
                }
                Some(_) => None,
                None => Some(1),
            },
            '«' => {
                let end = rest.find(['»', '\n']).filter(|_| is_apart);
                let end = end.filter(|&at| rest[at..].starts_with('»'));
                // An attribute is the same with and without the quotes.
                let is_safe = |at: &usize| !may_define_a_parser(&rest[next.len_utf8()..*at]);
                end.filter(is_safe).map(|at| {
                    code.keep(next.len_utf8());
                    if blank_literals {
                        code.blank(Some(at - next.len_utf8()));
                    } else {
                        code.keep_as_a_word(at - next.len_utf8());
                    }
                    '»'.len_utf8()
                })
            }
            c if starts_a_name(c) => {
                // Elsewhere, a `'` can be the start of a character after a token that ends in a letter.
                let is_in_it = |c| is_in_a_name(c) && (is_apart || c != '\'');
                let len = rest.find(|c| !is_in_it(c)).unwrap_or(rest.len());
                (!may_define_a_parser(&rest[..len])).then_some(len)
            }
            c => Some(c.len_utf8()),
        };
        match len {
            Some(len) => code.keep(len),
            None => code.keep_all(),
        }
    }
    code.kept
}

/// Whether what a file defines with this `word` can come with a parser. A `notation` only has tokens.
fn may_define_a_parser(word: &str) -> bool {
    // Such as `leading_parser`, or `term_parser` in an attribute.
    matches!(word, "syntax" | "macro" | "elab") || word.ends_with("_parser")
}

/// Whether a name can start with `c`, in every version of Lean.
const fn starts_a_name(c: char) -> bool {
    let is_script = matches!(c, '\u{2100}'..='\u{214f}' | '\u{1d49c}'..='\u{1d59f}');
    let is_greek = matches!(c, 'α'..='ω' | 'Α'..='Ω') && !matches!(c, 'λ' | 'Π' | 'Σ');
    c.is_ascii_alphabetic() || c == '_' || is_greek || is_script
}

/// Whether a name can have `c` in it, so that a `'` in one is no quote.
pub const fn is_in_a_name(c: char) -> bool {
    let is_low = matches!(c, '₀'..='₉' | '\u{2090}'..='\u{209c}');
    starts_a_name(c) || c.is_ascii_digit() || matches!(c, '\'' | '!' | '?') || is_low
}

/// The length of the character literal that `rest` starts with, if it does.
pub(crate) fn char_len(rest: &str) -> Option<usize> {
    let mut inside = rest[1..].chars();
    let len = match inside.next()? {
        '\'' => return None,
        '\\' => match inside.next()? {
            '\\' | '\'' | '"' | 'n' | 'r' | 't' => 2,
            'x' => {
                let hex = rest.get(3..5)?;
                hex.bytes().all(|b| b.is_ascii_hexdigit()).then_some(4)?
            }
            'u' => {
                let hex = rest.get(3..7)?;
                hex.bytes().all(|b| b.is_ascii_hexdigit()).then_some(6)?
            }
            _ => return None,
        },
        c => c.len_utf8(),
    };
    rest.get(1 + len..)?.starts_with('\'').then_some(len + 2)
}

#[cfg(test)]
mod tests {
    use alloc::{format, vec, vec::Vec};
    use proptest::prelude::*;

    use super::*;

    #[test]
    fn an_option_is_named_by_all_of_its_parts() {
        for (text, is_named) in [
            ("doc.verso", true),
            ("set_option «doc».«verso» true", true),
            ("set_option doc.verso.module true", true),
            ("set_option weak.doc.verso true", true),
            ("set_option «weak».«doc».«verso».module true", true),
            ("def My.doc.verso : Nat := 1", false),
            ("def My.weak.doc.verso : Nat := 1", false),
            ("def myweak.doc.verso : Nat := 1", false),
            ("doc.versor", false),
            ("mydoc.verso", false),
            ("doc verso", false),
        ] {
            assert_eq!(names_doc_verso(text), is_named, "{text}");
        }
    }

    #[test]
    fn char_len_requires_hex_digits_for_x_and_u_escapes() {
        assert_eq!(char_len("'\\x41'"), Some(6));
        assert_eq!(char_len("'\\u0041'"), Some(8));
        assert_eq!(char_len("'\\xZZ'"), None);
        assert_eq!(char_len("'\\x--'"), None);
        assert_eq!(char_len("'\\xé'"), None);
        assert_eq!(char_len("'\\u----'"), None);
        assert_eq!(char_len("'\\u00GZ'"), None);
    }

    fn may_have_a_hole(source: &str) -> bool {
        lean_code(source, false).contains("sorry")
    }

    #[test]
    fn a_word_in_a_comment_is_gone() {
        for source in [
            "-- sorry",
            "example : 1 = 1 := rfl -- no sorry",
            "/- no sorry -/ example : 1 = 1 := rfl",
            "/-! no\nsorry -/\n/-- no sorry -/\nexample : 1 = 1 := rfl",
            "/- a /- b -/ sorry -/ example : 1 = 1 := rfl",
            "/- \" -/ example : 1 = 1 := rfl -- \" sorry",
            "example : String := \"-- /-\" -- sorry",
            "example : String := \"a \\\" b\" -- sorry",
            "example : Char := '\"' -- sorry",
            "example : Char := '\\\"' -- sorry \"",
            "example : Char := '\\x41' -- sorry",
            "theorem a' : 1 = 1 := rfl -- sorry",
            "example (α₁' ℓ? : Nat) : α₁' = α₁' := rfl -- sorry",
            "example (f : Nat → Nat) (s : Set Nat) := f ⁻¹' s -- sorry",
            "example : List (Char × Char) := [( 'a', '\"')] -- sorry",
            "example (h'' : 1 = 1) : 1 = 1 := h'' -- sorry",
            "def parseResult := 1 -- sorry",
            "notation \"+/\" => id\nexample : 1 = 1 := +/ rfl -- sorry",
            "def «a -- b» := 1 -- sorry",
        ] {
            assert!(!may_have_a_hole(source), "{source}");
        }
    }

    #[test]
    fn a_name_in_quotes_is_one_word() {
        for (source, code) in [
            ("def «a sorry, b» := 1", "def «a0sorry00b» := 1"),
            ("def «sorry» := 1", "def «sorry» := 1"),
            ("def «λ é» := 1 -- a", "def «000» := 1     "),
            (
                "def «my\u{2014}sorry\u{2014}é» := 1",
                "def «my0sorry00» := 1",
            ),
            // Something else may begin before these.
            ("def a.«b c» := 1 -- a", "def a.«b c» := 1 -- a"),
            ("def «a\nb» := 1 -- a", "def «a\nb» := 1 -- a"),
        ] {
            assert_eq!(lean_code(source, false), code);
        }
    }

    #[test]
    fn a_hole_is_never_gone() {
        for source in [
            "example : 1 = 2 := sorry",
            "example : 1 = 2 := /- a -/ sorry -- b",
            "/- a -/\nexample : 1 = 2 := by\n  sorry",
            "/- /- a -/ -/ example : 1 = 2 := sorry -- -/",
            "example : String := \"-- \" ++ sorry",
            "example : String := \"/-\" ++ sorry ++ \"-/\"",
            "example : String := \"\\\\\" ++ sorry -- \"",
            "example : String := s!\"{\" -- \" ++ sorry}\"",
            "example : String := s!\"{(\" -- \" ++ sorry : String)}\"",
            "example : String := s!\"{1 /- \" -/ + sorry} -- \"",
            "example : String := s!\"{1 -- }\"\n + sorry} -- \"",
            "example : String := s!\"{if '}' == '}' then \" -- \" else sorry}\"",
            "example : String := s!\"{let «}» := 1; if «}» = 1 then \" -- \" else sorry}\"",
            "example : String := s!\"{(fun | {fst := _, snd := _} => \" -- \" ++ sorry : Nat × Nat → String) (1, 2)}\"",
            "example : Bool := !r#\"x \" -- y\"#.isEmpty && (sorry : Bool)",
            "example : Bool := !'\"'.isAlpha && \" -- \".isEmpty && (sorry : Bool)",
            "macro \"f\" num c:char : term => pure c\n\
             example : Nat := (f 1'\"').toNat + \" -- \".length + sorry",
            "def f (_ : Nat) (_ : Char) := 1\npostfix:max \"₊\" => f\n\
             example (h : Nat) : Nat := h₊'\"' + \" -- \".length + sorry",
            "def f (_ : Nat) (_ : String) := 1\n\
             example : Nat := f 1r\"\\\" + \" -- \".length + sorry",
            "example : List Char := ['\"', sorry] -- \"",
            "example : List Char := ['\\\"', sorry, '\"']",
            "example (f' : Nat) : 1 = 2 := sorry -- '",
            "def «a -- » : 1 = 2 := sorry",
            "def «\"» : 1 = 2 := sorry -- \"",
            "example : String := r\"\\\" ++ sorry -- \"",
            "example : String := r#\"\" -- \"# ++ sorry",
            // Tokens that it imports, and then some of its own.
            "example : String := s!\"{⊙} \" -- \" ++ (sorry : String)}\"",
            "example : String := (⊙\"\" -- \" ++ sorry)",
            "notation \"<--\" => id\nexample : 1 = 2 := <-- sorry",
            "infixl:65 \" +/- \" => Nat.add\nexample : Nat := 1 +/- sorry",
            "prefix:max \"⁻¹'\" => id\nexample : Nat := (⁻¹''\"').toNat + \" -- \".length + sorry",
            "prefix:max \"⊙}\" => id\nexample : String := s!\"{⊙} \" -- \" ++ (sorry : String)}\"",
            "prefix:max \"''\" => id\nexample : Char := '' '\"' -- \"\nexample : 1 = 2 := sorry",
        ] {
            assert!(may_have_a_hole(source), "{source}");
        }
    }

    #[test]
    fn unambiguous_literals_are_blanked_when_requested() {
        assert_eq!(
            lean_code_without_literals("def label : String := \"axiom\" -- c", false),
            "def label : String := \"     \"     "
        );
        assert_eq!(
            lean_code_without_literals("def s := \"a\naxiom\nb\"\naxiom c : False", false),
            "def s := \" \n     \n \"\naxiom c : False"
        );
        assert_eq!(
            lean_code_without_literals("def c := 'x'axiom a : False", false),
            "def c := \" \"axiom a : False"
        );
        assert_eq!(
            lean_code_without_literals("def f'axiom : Nat := 1", false),
            "def f'axiom : Nat := 1"
        );
        assert_eq!(
            lean_code_without_literals("def «α axiom» : Nat := 1", false),
            "def «       » : Nat := 1"
        );
        assert_eq!(
            lean_code_without_literals("def «1axiom» : Nat := 1", false),
            "def «      » : Nat := 1"
        );
        let after_punct = "def label := (\"ok\")\n-- an axiom";
        assert_eq!(lean_code_without_literals(after_punct, false), after_punct);
        let with_brace = "def s := \"a {axiom}\"\n-- c";
        assert_eq!(lean_code_without_literals(with_brace, false), with_brace);
    }

    #[test]
    fn documentation_that_lean_may_run_stays() {
        let docs = "/-- See {lean}`(by (run_tac f); exact 1 : Nat)`. -/\ndef a := 1 -- b";
        let source = format!("/- a -/\n{docs}");
        assert!(!lean_code(&source, false).contains("run_tac"));
        assert_eq!(lean_code(&source, true), format!("       \n{docs}"));
    }

    #[test]
    fn what_has_no_end_stays() {
        for source in [
            "a /- b",
            "a /- /- b -/ c",
            "a \"b -- c",
            "«a -- b\n»",
            "a--b\n-- c",
            "/--/ a -/",
        ] {
            assert_eq!(lean_code(source, false), source);
        }
    }

    #[test]
    fn a_long_file_is_read_once() {
        for many in [
            "/-", "-- a\n", "'", "'\\", "\"", "\\\"", "\"{\" ", "\"{a}\" ", "r#\"", "«", "«a» ",
            "a", " /- -/",
        ] {
            let source = many.repeat(500_000 / many.len());
            assert_eq!(lean_code(&source, false).len(), source.len());
        }
    }

    /// The lengths of what Lean takes for tokens, comments and the space between, if these are its `tokens`.
    fn read_with(tokens: &[String], source: &str) -> Vec<(bool, usize)> {
        let mut read = vec![];
        let mut rest = source;
        while let Some(next) = rest.chars().next() {
            let is_comment = rest.starts_with("--") || rest.starts_with("/-");
            let len = match next {
                '-' if is_comment => Some(line_len(rest)),
                '/' if is_comment => nested_len(rest, "/-", "-/"),
                '"' => string_len(rest),
                '«' => rest.find('»').map(|at| at + '»'.len_utf8()),
                '\'' if char_len(rest).is_some() => char_len(rest),
                _ => {
                    let is_name = starts_a_name(next);
                    let name = rest.find(|c| !is_name || !is_in_a_name(c));
                    let token = tokens.iter().filter(|&it| rest.starts_with(it));
                    let longest = token.map(String::len).max().unwrap_or(0);
                    let name = name.unwrap_or(rest.len());
                    Some(longest.max(name).max(next.len_utf8()))
                }
            };
            let len = len.unwrap_or(rest.len());
            read.push((is_comment, len));
            rest = &rest[len..];
        }
        read
    }

    proptest! {
        #[test]
        fn verso_uses_matching_delimiters_across_inline_terms(
            width in 2usize..16,
            name_width in 1usize..3,
            nested in 0usize..5,
        ) {
            let ticks = "`".repeat(width + name_width);
            let blanks = " ".repeat(ticks.len());
            let name = "`".repeat(name_width);
            let comment = format!("{}α{}", "/- ".repeat(nested), " -/".repeat(nested));
            let doc = |opening: &str| format!(
                "/--/ {comment}\n{{lean}}{opening} f {{ x := 0 }}{name}axiom {ticks} {{lean}}[`sorry`] -/"
            );
            let expected = doc(&blanks).replace("[`sorry", "[ sorry");
            prop_assert_eq!(lean_code_without_literals(&doc(&ticks), true), expected);
        }

        #[test]
        fn only_a_comment_is_blanked_whatever_the_tokens(
            tokens in prop::collection::vec("[a⊙}/-]['\"«»{}/⊙a-]{0,3}|''", 0..6),
            source in "([ab⊙ ]|[a⊙]|\n| -- | /- |-/|--|/-|\"| \"|'| '|«|»|\\\\|[}]){0,40}",
        ) {
            let code = lean_code(&source, false);
            let was: Vec<_> = source.chars().collect();
            let left: Vec<_> = code.chars().collect();
            prop_assert_eq!(was.len(), left.len());
            let mut at = 0;
            let mut from = 0;
            for (is_comment, len) in read_with(&tokens, &source) {
                let many = source[from..from + len].chars().count();
                let is_quoted = source[from..].starts_with('«');
                let is_kept = |(was, left): (&char, &char)| {
                    was == left || (is_quoted && *left == '0' && *was != '\n')
                };
                let mut both = was[at..at + many].iter().zip(&left[at..at + many]);
                prop_assert!(is_comment || both.all(is_kept));
                at += many;
                from += len;
            }
        }

        #[test]
        fn every_character_is_kept_or_blanked_where_it_is(
            source in "([a-z «»\u{2014}]|\n| --| /-|-/|r?#{0,2}\"|'|\\\\|[{}]){0,40}",
        ) {
            let code = lean_code(&source, false);
            prop_assert_eq!(code.chars().count(), source.chars().count());
            for (left, was) in code.chars().zip(source.chars()) {
                prop_assert!(left == was || (matches!(left, ' ' | '0') && was != '\n'));
            }
            let without_literals = lean_code_without_literals(&source, false);
            prop_assert_eq!(without_literals.chars().count(), source.chars().count());
            for (left, was) in without_literals.chars().zip(source.chars()) {
                prop_assert!(
                    left == was
                        || (matches!(left, ' ' | '0') && was != '\n')
                        || (left == '"' && was == '\'')
                );
            }
        }
    }
}
