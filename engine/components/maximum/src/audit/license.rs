//! Whether a manifest puts its package under a copyleft license.

use alloc::{
    borrow::{Cow, ToOwned},
    string::{String, ToString},
    vec::Vec,
};

mod package_json;
pub(crate) use package_json::{is_named_package_json, npm_copyleft};

/// How deep the parentheses of a license may be.
const MOST_NESTED: usize = 32;

/// The line of the first license in a `Cargo.toml` that leaves no way around the GPL, LGPL or AGPL.
pub(crate) fn cargo_copyleft(manifest: &str) -> Option<usize> {
    // Some editors begin a file with this.
    let manifest = manifest.strip_prefix('\u{feff}').unwrap_or(manifest);
    copyleft_in(manifest).map(|at| line_of(manifest, at))
}

fn line_of(manifest: &str, at: usize) -> usize {
    1 + manifest[..at].matches('\n').count()
}

/// Where the first copyleft license in a `Cargo.toml` is. Whatever the field has for its value counts, also
/// in an array or a table, which Cargo does not take.
fn copyleft_in(manifest: &str) -> Option<usize> {
    // `project` is an older name of `package`.
    let of_a_package: [&[&str]; 4] = [&[], &["package"], &["project"], &["workspace", "package"]];
    let mut found = None;
    let is_whole = each_toml_value(manifest, |path, at, token, is_in_an_array| {
        let mut fields = of_a_package.iter();
        let field = fields.find_map(|of| license_field(path.strip_prefix(*of)?.first()?));
        if let (None, Some(field)) = (found, field) {
            let value = value_of(manifest, at, token, is_in_an_array);
            found = breaks(field, &value).then_some(at);
        }
    });
    // Cargo cannot read it otherwise, so any license may be meant.
    found.or_else(|| (!is_whole).then(|| broken_toml_copyleft(manifest))?)
}

/// The same in one with an array or a table that does not end, whatever its fields are in.
fn broken_toml_copyleft(manifest: &str) -> Option<usize> {
    // The last field for a license, until its value ends, and whether that is an array or a table.
    let (mut field, mut is_in_a_list) = (None, false);
    let mut is_assigned = false;
    let mut tokens = toml_tokens(manifest).peekable();
    while let Some((at, token)) = tokens.next() {
        let is_first = core::mem::replace(&mut is_assigned, matches!(token, Token::Mark('=')));
        let is_a_key = matches!(tokens.peek(), Some((_, Token::Mark('='))));
        if let Some(name) = token.name().filter(|_| is_a_key).and_then(license_field) {
            (field, is_in_a_list) = (Some(name), false);
            continue;
        }
        match (&token, field) {
            (Token::Mark('[' | '{'), Some(_)) if is_first => is_in_a_list = true,
            (Token::Mark(']' | '}'), _) => field = None,
            // What is in the parentheses comes by itself there.
            (Token::Mark('('), Some(_)) if is_in_a_list => {}
            (Token::Text(_) | Token::Word(_) | Token::Mark('('), Some(name)) => {
                if breaks(name, &value_of(manifest, at, &token, is_in_a_list)) {
                    return Some(at);
                }
                field = field.filter(|_| is_in_a_list);
            }
            _ => {}
        }
    }
    None
}

/// The license that a `Cargo.toml` gives for its package, for an SBOM. One from a workspace is known only
/// if the workspace is in the same file.
pub fn toml_license(manifest: &str) -> Option<String> {
    let (mut own, mut of_workspace, mut is_inherited) = (None, None, false);
    each_toml_value(manifest, |path, _, token, is_in_an_array| {
        // Cargo takes only a string for the one, and only a `true` that is none for the other.
        match (path, token) {
            _ if is_in_an_array => {}
            (["package" | "project", "license"], Token::Text(value)) => {
                own.get_or_insert_with(|| value.to_string());
            }
            (["workspace", "package", "license"], Token::Text(value)) => {
                of_workspace.get_or_insert_with(|| value.to_string());
            }
            (["package" | "project", "license", "workspace"], Token::Word(value)) => {
                is_inherited |= *value == "true";
            }
            _ => {}
        }
    });
    own.or(of_workspace.filter(|_| is_inherited))
}

/// Calls `take` with each text or word in the value of a field: with the names of the tables it is in and its
/// own, but no more than four, with where it is, and whether it is in an array, where the names of fields are
/// taken for values too. Returns whether the end of each array and table is there.
fn each_toml_value(manifest: &str, mut take: impl FnMut(&[&str], usize, &Token, bool)) -> bool {
    /// So that a long path is neither kept nor read again for each of many values.
    const MOST_NAMES: usize = 4;
    /// What the next token is a part of.
    enum Of {
        Header,
        Key,
        Value,
        /// Or an array in so many others.
        Array(usize),
    }
    let (mut table, mut key) = (Vec::<Cow<str>>::new(), Vec::<Cow<str>>::new());
    // How many of the names in `table` are from outside of each `{` that is still open.
    let mut outside = Vec::new();
    let mut of = Of::Key;
    let mut is_assigned = false;
    for (at, token) in toml_tokens(manifest) {
        let is_first = core::mem::replace(&mut is_assigned, matches!(token, Token::Mark('=')));
        match (&of, token) {
            (Of::Array(depth), Token::Mark('[')) => of = Of::Array(depth + 1),
            (Of::Array(0), Token::Mark(']')) => of = Of::Value,
            (Of::Array(depth), Token::Mark(']')) => of = Of::Array(depth - 1),
            (Of::Array(_), Token::Mark(_)) => {}
            (Of::Header, Token::Mark(']')) => {
                table = core::mem::take(&mut key);
                of = Of::Value;
            }
            (_, Token::Mark('\n')) if outside.is_empty() => {
                key.clear();
                of = Of::Key;
            }
            (Of::Key, Token::Mark('[')) if key.is_empty() && outside.is_empty() => of = Of::Header,
            (Of::Header | Of::Key, Token::Word(_) | Token::Text(_)) if key.len() == MOST_NAMES => {}
            (Of::Header | Of::Key, Token::Word(name)) => key.push(name.into()),
            (Of::Header | Of::Key, Token::Text(name)) => key.push(name),
            (Of::Key, Token::Mark('=')) => of = Of::Value,
            (Of::Value, Token::Mark('[')) => of = Of::Array(0),
            (Of::Value, Token::Mark('{')) => {
                outside.push(table.len());
                table.append(&mut key);
                table.truncate(MOST_NAMES);
                of = Of::Key;
            }
            (Of::Value, Token::Mark(',')) => {
                key.clear();
                of = Of::Key;
            }
            (_, Token::Mark('}')) => {
                table.truncate(outside.pop().unwrap_or(table.len()));
                of = Of::Value;
            }
            (Of::Value, Token::Text(_) | Token::Word(_) | Token::Mark('(')) if !is_first => {}
            (
                Of::Array(_) | Of::Value,
                token @ (Token::Text(_) | Token::Word(_) | Token::Mark('(')),
            ) => {
                let path = table.iter().chain(&key).map(|name| &**name);
                let path: Vec<_> = path.take(MOST_NAMES).collect();
                take(&path, at, &token, matches!(of, Of::Array(_)));
            }
            _ => {}
        }
    }
    !matches!(of, Of::Array(_) | Of::Header) && outside.is_empty()
}

/// The value that starts at `at` with `token`. Without quotes, as is not allowed, it is all up to the
/// next one or the end of the line. It ends at a `=` too, so no text is part of two values. In an array or a
/// table, where there may be many, it is only that word.
fn value_of(manifest: &str, at: usize, token: &Token, is_in_a_list: bool) -> String {
    match token {
        Token::Text(value) => value.to_string(),
        Token::Word(word) if is_in_a_list => (*word).to_owned(),
        _ => {
            let ends = ['\n', '#', ',', '}', '='];
            let value = manifest[at..].split(ends).next();
            value.unwrap_or_default().to_owned()
        }
    }
}

/// `name` if a field with it says what the license of a package is.
fn license_field(name: &str) -> Option<&'static str> {
    ["license", "license-file"]
        .into_iter()
        .find(|it| *it == name)
}

/// Whether a package is under a copyleft license if it gives this `value` for the field `key`.
fn breaks(key: &str, value: &str) -> bool {
    match key {
        // Cargo still reads the slash of old manifests. Nothing else does.
        "license" => judge(&value.replace('/', " OR ")).are_copyleft(),
        // The way to a file, and no expression. Each part of it is a name of its own.
        "license-file" => names_gpl(value),
        _ => false,
    }
}

enum Token<'a> {
    /// A key without quotes, a number or a date.
    Word(&'a str),
    /// What a string in quotes stands for.
    Text(Cow<'a, str>),
    Mark(char),
}

impl Token<'_> {
    fn name(&self) -> Option<&str> {
        match self {
            Token::Word(name) => Some(name),
            Token::Text(name) => Some(name),
            Token::Mark(_) => None,
        }
    }
}

/// The parts of a TOML text and where they are, without its comments. The end of a line is one. There can be
/// as many as there are characters, so they are not to be kept.
fn toml_tokens(text: &str) -> impl Iterator<Item = (usize, Token<'_>)> {
    let is_word = |c: char| c.is_alphanumeric() || c == '-' || c == '_';
    let mut at = 0;
    core::iter::from_fn(move || {
        loop {
            let (start, rest) = (at, &text[at..]);
            let first = rest.chars().next()?;
            let (token, len) = match first {
                '#' => (None, rest.find('\n').unwrap_or(rest.len())),
                '"' | '\'' => {
                    let (value, len) = toml_string(rest, first);
                    (Some(Token::Text(value)), len)
                }
                _ if is_word(first) => {
                    let len = rest.find(|c| !is_word(c)).unwrap_or(rest.len());
                    (Some(Token::Word(&rest[..len])), len)
                }
                _ => {
                    let is_a_mark = first == '\n' || !first.is_whitespace();
                    (is_a_mark.then_some(Token::Mark(first)), first.len_utf8())
                }
            };
            at += len;
            if let Some(token) = token {
                return Some((start, token));
            }
        }
    })
}

/// What the string at the start of `text` stands for, and its length. One that is not closed ends
/// with its line, or with the text if it may have several.
fn toml_string(text: &str, quote: char) -> (Cow<'_, str>, usize) {
    let several = quote.to_string().repeat(3);
    let quotes = if text.starts_with(&several) {
        &several
    } else {
        &several[..1]
    };
    let body = &text[quotes.len()..];
    let mut is_escaped = false;
    let end = body.char_indices().find(|&(at, c)| {
        if is_escaped || (quote == '"' && c == '\\') {
            is_escaped = !is_escaped;
            return false;
        }
        body[at..].starts_with(quotes) || (quotes.len() == 1 && c == '\n')
    });
    let mut len = end.map_or(body.len(), |(at, _)| at);
    // Up to two more quotes at the end are a part of what it stands for.
    for _ in 0..2 {
        if quotes.len() == 3 && body[len..].starts_with(&several) {
            len += usize::from(body[len + 1..].starts_with(&several));
        }
    }
    let closing = if body[len..].starts_with(quotes) {
        quotes.len()
    } else {
        0
    };
    let mut value = &body[..len];
    // The end of the line right after the first three quotes is no part of it. Cargo leaves any other as it
    // is, also a `\r\n`.
    if quotes.len() == 3 {
        value = value
            .strip_prefix("\r\n")
            .or_else(|| value.strip_prefix('\n'))
            .unwrap_or(value);
    }
    let value = if quote == '"' && value.contains('\\') {
        unescaped(value).into()
    } else {
        value.into()
    };
    (value, quotes.len() + len + closing)
}

/// What `text` stands for between double quotes.
fn unescaped(text: &str) -> String {
    /// All white space that TOML knows.
    const SPACES: [char; 4] = [' ', '\t', '\n', '\r'];
    let (mut out, mut rest) = (String::new(), text);
    while let Some((before, after)) = rest.split_once('\\') {
        out.push_str(before);
        let Some(kind) = after.chars().next() else {
            return out;
        };
        rest = &after[kind.len_utf8()..];
        let digits = match kind {
            'x' => 2,
            'u' => 4,
            'U' => 8,
            'b' | 'e' | 'f' | 'n' | 'r' | 't' => {
                out.push(match kind {
                    'b' => '\u{8}',
                    'e' => '\u{1b}',
                    'f' => '\u{c}',
                    'n' => '\n',
                    'r' => '\r',
                    _ => '\t',
                });
                continue;
            }
            // The string goes on in the next line that is not empty.
            _ if SPACES.contains(&kind) => {
                rest = rest.trim_start_matches(SPACES);
                continue;
            }
            _ => {
                out.push(kind);
                continue;
            }
        };
        let code = rest.get(..digits);
        let code = code.and_then(|code| u32::from_str_radix(code, 16).ok());
        if let Some(c) = code.and_then(char::from_u32) {
            out.push(c);
            rest = &rest[digits..];
        }
    }
    out + rest
}

/// Only one of these is a choice instead of the GPL. The MPL and others that are copyleft in what they
/// cover themselves are not.
const PERMISSIVE: [&str; 38] = [
    "0BSD",
    "AFL-2.1",
    "AFL-3.0",
    "Apache-1.1",
    "Apache-2.0",
    "Artistic-1.0",
    "Artistic-1.0-Perl",
    "Artistic-2.0",
    "BlueOak-1.0.0",
    "BSD-1-Clause",
    "BSD-2-Clause",
    "BSD-2-Clause-Patent",
    "BSD-3-Clause",
    "BSD-3-Clause-Clear",
    "BSD-4-Clause",
    "BSL-1.0",
    "bzip2-1.0.6",
    "CC-BY-3.0",
    "CC-BY-4.0",
    "CC0-1.0",
    "CDLA-Permissive-2.0",
    "FTL",
    "HPND",
    "ICU",
    "ISC",
    "MIT",
    "MIT-0",
    "MulanPSL-2.0",
    "NCSA",
    "OpenSSL",
    "PostgreSQL",
    "PSF-2.0",
    "Python-2.0",
    "Unicode-3.0",
    "Unicode-DFS-2016",
    "Unlicense",
    "WTFPL",
    "Zlib",
];

/// The exceptions that are added to one of those.
const PERMISSIVE_EXCEPTIONS: [&str; 2] = ["LLVM-exception", "Swift-exception"];

/// All exceptions in the SPDX list, also those that are no longer to be used.
const EXCEPTIONS: [&str; 84] = [
    "389-exception",
    "Asterisk-exception",
    "Asterisk-linking-protocols-exception",
    "Autoconf-exception-2.0",
    "Autoconf-exception-3.0",
    "Autoconf-exception-generic",
    "Autoconf-exception-generic-3.0",
    "Autoconf-exception-macro",
    "Bison-exception-1.24",
    "Bison-exception-2.2",
    "Bootloader-exception",
    "CGAL-linking-exception",
    "Classpath-exception-2.0",
    "Classpath-exception-2.0-short",
    "CLISP-exception-2.0",
    "cryptsetup-OpenSSL-exception",
    "Digia-Qt-LGPL-exception-1.1",
    "DigiRule-FOSS-exception",
    "eCos-exception-2.0",
    "erlang-otp-linking-exception",
    "Fawkes-Runtime-exception",
    "FLTK-exception",
    "fmt-exception",
    "Font-exception-2.0",
    "freertos-exception-2.0",
    "GCC-exception-2.0",
    "GCC-exception-2.0-note",
    "GCC-exception-3.1",
    "Gmsh-exception",
    "GNAT-exception",
    "GNOME-examples-exception",
    "GNU-compiler-exception",
    "gnu-javamail-exception",
    "GPL-3.0-389-ds-base-exception",
    "GPL-3.0-interface-exception",
    "GPL-3.0-linking-exception",
    "GPL-3.0-linking-source-exception",
    "GPL-CC-1.0",
    "GStreamer-exception-2005",
    "GStreamer-exception-2008",
    "harbour-exception",
    "i2p-gpl-java-exception",
    "Independent-modules-exception",
    "KiCad-libraries-exception",
    "kvirc-openssl-exception",
    "LGPL-3.0-linking-exception",
    "libpri-OpenH323-exception",
    "Libtool-exception",
    "Linux-syscall-note",
    "LLGPL",
    "LLVM-exception",
    "LZMA-exception",
    "mif-exception",
    "mxml-exception",
    "Nokia-Qt-exception-1.1",
    "OCaml-LGPL-linking-exception",
    "OCCT-exception-1.0",
    "OpenJDK-assembly-exception-1.0",
    "openvpn-openssl-exception",
    "PCRE2-exception",
    "polyparse-exception",
    "PS-or-PDF-font-exception-20170817",
    "QPL-1.0-INRIA-2004-exception",
    "Qt-GPL-exception-1.0",
    "Qt-LGPL-exception-1.1",
    "Qwt-exception-1.0",
    "romic-exception",
    "RRDtool-FLOSS-exception-2.0",
    "rsync-linking-exception",
    "SANE-exception",
    "SHL-2.0",
    "SHL-2.1",
    "Simple-Library-Usage-exception",
    "sqlitestudio-OpenSSL-exception",
    "stunnel-exception",
    "SWI-exception",
    "Swift-exception",
    "Texinfo-exception",
    "u-boot-exception-2.0",
    "UBDL-exception",
    "Universal-FOSS-exception-1.0",
    "vsftpd-openssl-exception",
    "WxWindows-exception-3.1",
    "x11vnc-openssl-exception",
];

/// What the SPDX expression `license` comes to. What is no such expression gives no choice that is known
/// to be of [`PERMISSIVE`] ones.
fn judge(license: &str) -> Terms {
    if let Some(terms) = expression(license) {
        return terms;
    }
    let spaced = spaced(license);
    let mut names = Vec::new();
    let mut is_added = false;
    for word in spaced.split_whitespace() {
        // What `DocumentRef-a:LicenseRef-b` names is the `b`, whatever its document is called.
        let name = of_a_document(word).unwrap_or(word);
        // An exception is no license.
        if !(is_added && is_an_exception(word)) {
            names.push(name);
        }
        is_added = word.eq_ignore_ascii_case("with");
    }
    Terms {
        are_permissive: false,
        name_gpl: is_gpl(&names.join(" ")),
    }
}

/// The `LicenseRef-b` in `DocumentRef-a:LicenseRef-b`, in any case.
fn of_a_document(id: &str) -> Option<&str> {
    let (document, name) = id.split_once(':')?;
    let start = document.get(.."DocumentRef-".len())?;
    start.eq_ignore_ascii_case("DocumentRef-").then_some(name)
}

/// What `license` comes to if it is an SPDX expression.
fn expression(license: &str) -> Option<Terms> {
    let spaced = spaced(license);
    let mut words = spaced.split_whitespace().peekable();
    let terms = any_of(&mut words, 0)?;
    words.next().is_none().then_some(terms)
}

/// `license` with its parentheses as words of their own.
fn spaced(license: &str) -> String {
    license.replace('(', " ( ").replace(')', " ) ")
}

/// Whether `name` is that of an exception to a license, and not only spelled like one.
fn is_an_exception(name: &str) -> bool {
    let is_listed = |it: &&str| name.eq_ignore_ascii_case(it);
    EXCEPTIONS.iter().any(is_listed) || reference(name, "AdditionRef-").is_some()
}

/// Whether a part of the path to a file with a license does.
fn names_gpl(path: &str) -> bool {
    path.split(['/', '\\']).any(is_gpl)
}

fn is_gpl(name: &str) -> bool {
    let name = name.to_ascii_lowercase();
    let words = name.split(|c: char| !c.is_alphabetic());
    let words: Vec<_> = words.filter(|word| !word.is_empty()).collect();
    // As in `COPYING.GPL`, `GNUGPLv3`, `LicenseRef-AGPL-3.0` and `LLGPL`, that of Lisp, but not in
    // `longplay` or `NGPL`, that of NetHack.
    let is_short = |word: &&str| {
        let word = word.strip_prefix("gnu").unwrap_or(word);
        let kinds = ["agpl", "llgpl", "lgpl", "gpl"];
        let rest = kinds.iter().find_map(|kind| word.strip_prefix(kind));
        rest.is_some_and(|rest| ["", "s", "v", "lr"].contains(&rest))
    };
    // As in `GNU Lesser General Public License`, but not in a folder `general-public`.
    let is_long = |at: usize| match words[at..] {
        ["general", "public", "license" | "licence", ..] => at == 0 || words[at - 1] != "nethack",
        ["gnu", "public", "license" | "licence", ..] | ["gnu", "v" | "version", ..] => true,
        _ => false,
    };
    words.iter().any(is_short) || (0..words.len()).any(is_long)
}

type Words<'a> = core::iter::Peekable<core::str::SplitWhitespace<'a>>;

/// What an expression, or a part of one, comes to.
#[derive(Clone, Copy)]
struct Terms {
    /// Whether one of the choices is of permissive licenses only.
    are_permissive: bool,
    /// Whether any license in it is the GPL, LGPL or AGPL.
    name_gpl: bool,
}

impl Terms {
    /// Whether there is no way around one of those.
    fn are_copyleft(self) -> bool {
        self.name_gpl && !self.are_permissive
    }
}

/// `None` if it is no expression, as for the others below.
fn any_of(words: &mut Words, depth: usize) -> Option<Terms> {
    let mut any = all_of(words, depth)?;
    while words
        .next_if(|word| word.eq_ignore_ascii_case("or"))
        .is_some()
    {
        let next = all_of(words, depth)?;
        any.are_permissive |= next.are_permissive;
        any.name_gpl |= next.name_gpl;
    }
    Some(any)
}

fn all_of(words: &mut Words, depth: usize) -> Option<Terms> {
    let mut all = license(words, depth)?;
    while words
        .next_if(|word| word.eq_ignore_ascii_case("and"))
        .is_some()
    {
        let next = license(words, depth)?;
        all.are_permissive &= next.are_permissive;
        all.name_gpl |= next.name_gpl;
    }
    Some(all)
}

fn license(words: &mut Words, depth: usize) -> Option<Terms> {
    let is_in = |known: &[&str], word: &str| known.iter().any(|it| word.eq_ignore_ascii_case(it));
    let name = match words.next()? {
        "(" if depth < MOST_NESTED => {
            let terms = any_of(words, depth + 1)?;
            return (words.next()? == ")").then_some(terms);
        }
        name => name,
    };
    let mut terms = if let Some(own) = reference(name, "LicenseRef-") {
        Terms {
            are_permissive: false,
            name_gpl: is_gpl(own),
        }
    } else {
        // Or a later version of it, which only one in the SPDX list has.
        let name = name.strip_suffix('+').unwrap_or(name);
        let is_one = is_an_id(name) && !is_a_reference(name) && !is_an_exception(name);
        is_one.then(|| Terms {
            are_permissive: is_in(&PERMISSIVE, name),
            name_gpl: is_gpl(name),
        })?
    };
    if words
        .next_if(|word| word.eq_ignore_ascii_case("with"))
        .is_some()
    {
        let exception = words.next()?;
        terms.are_permissive &= is_in(&PERMISSIVE_EXCEPTIONS, exception);
        is_an_exception(exception).then_some(())?;
    }
    Some(terms)
}

/// Whether `word` may be in the SPDX list. All that are start and end with a letter or a digit.
fn is_an_id(word: &str) -> bool {
    !["and", "or", "with"].contains(&&*word.to_ascii_lowercase())
        && word.starts_with(|c: char| c.is_ascii_alphanumeric())
        && word.ends_with(|c: char| c.is_ascii_alphanumeric())
        && is_an_id_string(word)
}

/// Whether `word` starts as a [`reference`] does, though it may be none.
fn is_a_reference(word: &str) -> bool {
    let word = word.to_ascii_lowercase();
    let kinds = ["licenseref-", "documentref-", "additionref-"];
    kinds.iter().any(|kind| word.starts_with(kind))
}

fn is_an_id_string(word: &str) -> bool {
    let is_in_place = |c: char| c.is_ascii_alphanumeric() || c == '-' || c == '.';
    !word.is_empty() && word.chars().all(is_in_place)
}

/// What a package calls something of its own, as the `b` in `LicenseRef-b`. With `DocumentRef-a:`
/// before it, it is one that another document has.
fn reference<'a>(word: &'a str, kind: &str) -> Option<&'a str> {
    let own = match word.strip_prefix("DocumentRef-") {
        Some(rest) => {
            let (document, own) = rest.split_once(':')?;
            is_an_id_string(document).then_some(own)?
        }
        None => word,
    };
    own.strip_prefix(kind).filter(|own| is_an_id_string(own))
}

#[cfg(test)]
mod tests {
    use alloc::{format, vec};
    use proptest::prelude::*;

    use super::*;

    /// Whether it is copyleft, if it names such a license or gives a choice of permissive ones.
    fn judged(license: &str) -> Option<bool> {
        let terms = judge(license);
        (terms.are_permissive || terms.name_gpl).then_some(!terms.are_permissive)
    }

    #[test]
    fn a_license_is_copyleft_if_there_is_no_other_to_choose() {
        for copyleft in [
            "GPL-3.0-only",
            "AGPL-3.0-or-later",
            "LGPL-2.1",
            "GPL",
            "GPLv3",
            "MIT AND GPL-3.0-only",
            "GPL-2.0-only OR AGPL-3.0-only",
            "(MIT OR Apache-2.0) AND GPL-2.0-only WITH Classpath-exception-2.0",
            "GNU General Public License, version 3",
            "MIT OR GPL-3.0-only)",
            "GPL-3.0-only OR AND",
            "GPL-3.0-only OR or",
            "GPL-3.0-only OR WITH",
            "GPL-3.0-only OR",
            "GPL-3.0-only OR MIT WITH AND",
            "GPL-3.0-only OR MIT WITH ()",
            "GPL-3.0-only OR ()",
            "GPL-3.0-only OR ???",
            "GPL-3.0-only/ISC",
            "GPL-3.0-only OR MPL-2.0",
            "GPL-2.0-only OR EPL-2.0",
            "MIT AND (GPL-2.0-only OR CDDL-1.0)",
            "GPL-3.0-only OR Unheard-Of-1.0",
            "GPL-3.0-only OR MIT WITH ???",
            "ISC OR GPL-3.0-only WITH +",
            "GPL-3.0-only OR ISC WITH LLVM-exception+",
            "GPL-3.0-only OR ISC WITH -",
            "GPL-3.0-only OR ISC++",
            "ISC OR + OR GPL-3.0-only",
            "ISC OR GPL-3.0-only WITH A::B",
            "ISC OR GPL-3.0-only WITH A:B",
            // These are no exceptions, so it is no expression.
            "ISC OR GPL-3.0-only WITH GPL-2.0-only",
            "ISC OR GPL-3.0-only WITH MIT",
            "ISC OR GPL-3.0-only WITH LicenseRef-a",
            "ISC OR GPL-3.0-only WITH LicenseRef-exception",
            "ISC OR GPL-3.0-only WITH DocumentRef-a:LicenseRef-exception",
            "ISC OR GPL-3.0-only WITH Unheard-Of-exception-1.0",
            "MIT WITH LicenseRef-GPL-exception",
            "MIT WITH GPL-exception",
            // Nor is any of these a license.
            "ISC OR GPL-3.0-only OR LLVM-exception",
            "ISC OR GPL-3.0-only OR AdditionRef-a",
            "ISC OR GPL-3.0-only OR DocumentRef-a",
            "ISC OR GPL-3.0-only OR licenseref-a",
            "ISC OR GPL-3.0-only WITH Unheard-Of-1.0",
            "ISC OR GPL-3.0-only OR A:B",
            "MIT OR GPL-3.0-only WITH ???",
            "GPL-3.0-only OR LicenseRef-Ours",
            "MIT AND (GPL-3.0-only OR LicenseRef-Ours)",
            "GPL-3.0-only AND LicenseRef-Ours",
            "(GPL-3.0-only OR MIT) AND MPL-2.0",
            "(GPL-3.0-only AND MPL-2.0) OR (MIT AND MPL-2.0)",
            "ISC WITH GPL-3.0-only",
            "Affero General Public License",
            "GNU Public License",
            "GNU v3",
            "GNU Lesser General Public Licence",
            "LLGPL",
            "GNUAGPL-3.0",
            "GNUGPLv3",
            "gnulgpl",
            "LGPLLR",
            "MIT AND DocumentRef-tools:LicenseRef-GPL-3.0",
            "Apache-2.0 WITH GPL-3.0-linking-exception AND GPL-3.0-only",
            "GPL-3.0-only WITH GPL-3.0-linking-exception",
            "MIT OR (GPL-3.0-only AND LicenseRef-)",
            "MIT OR (GPL-3.0-only AND LicenseRef-a+)",
            "MIT OR (GPL-3.0-only AND DocumentRef-:LicenseRef-a)",
            "MIT OR (GPL-3.0-only AND DocumentRef-a:MIT)",
            "ISC AND LicenseRef-.GPL-3.0-",
        ] {
            assert_eq!(judged(copyleft), Some(true), "{copyleft}");
        }
        for permissive in [
            "MIT OR Apache-2.0",
            "MIT/Apache-2.0",
            "MIT OR GPL-3.0-only",
            "GPL-2.0-only or (BSD-3-Clause and ISC)",
            "Apache-2.0 WITH LLVM-exception",
            "GPL-2.0-only OR Apache-2.0 WITH LLVM-exception",
            "MIT OR GPL-2.0-or-later WITH Classpath-exception-2.0",
            "MIT OR GPL-2.0-only WITH Linux-syscall-note",
            "MIT OR GPL-3.0-only WITH SHL-2.1",
            "MIT WITH LicenseRef-a",
            "LGPL-2.1+ OR Apache-1.1+",
            "GPL-3.0-only OR MPL-2.0 OR MIT",
            "MPL-2.0",
            "EPL-2.0 AND CDDL-1.0",
            "MIT OR (GPL-3.0-only AND LicenseRef-Ours)",
            "(DocumentRef-a:LicenseRef-b AND GPL-3.0-only) OR Unheard-Of-1.0 OR MIT",
            "Unheard-Of-1.0",
            "Apache-2.0 WITH GPL-3.0-linking-exception",
            "Apache-2.0 WITH LGPL-3.0-linking-exception AND MPL-2.0",
            "MIT WITH GPL-CC-1.0",
            "MIT WITH AdditionRef-GPL-.",
            "MIT WITH DocumentRef-a:AdditionRef-GPL",
            "MIT OR (GPL-3.0-only AND LicenseRef-local-)",
            "MIT OR (GPL-3.0-only AND DocumentRef--.:LicenseRef-.b.)",
            "MIT AND DocumentRef-gpl-tools:LicenseRef-Internal",
            "SEE LICENSE IN LICENSE.md",
            "GNU All-Permissive License",
            "NGPL",
            "Nethack General Public License",
            "",
        ] {
            assert_ne!(judged(permissive), Some(true), "{permissive}");
        }
        // An exception is no license, however deep it is.
        for (license, is_copyleft) in [
            ("MIT WITH Qt-GPL-exception-1.0", false),
            ("MIT WITH Qt-LGPL-exception-1.1", false),
            ("MIT WITH GPL-3.0-389-ds-base-exception", false),
            ("Apache-2.0 WITH GPL-3.0-linking-exception", false),
            ("Apache-2.0 WITH GPL-CC-1.0", false),
            ("Apache-2.0 WITH LLGPL", false),
            ("LGPL-2.1-only WITH LLGPL", true),
            ("Apache-2.0 WITH AdditionRef-GPL", false),
            ("Apache-2.0 WITH DocumentRef-a:AdditionRef-GPL", false),
            ("Apache-2.0 WITH GPL-3.0-only", true),
            ("LGPL-2.1-only WITH Qt-LGPL-exception-1.1", true),
            ("MIT WITH Qt-GPL-exception-1.0 AND GPL-3.0-only", true),
        ] {
            for deep in [0, 1, MOST_NESTED - 1, MOST_NESTED, MOST_NESTED + 1, 1_000] {
                let nested = "(".repeat(deep) + license + &")".repeat(deep);
                assert_eq!(
                    judged(&nested) == Some(true),
                    is_copyleft,
                    "{deep} {license}"
                );
            }
        }
        let nested = "(".repeat(100_000) + "MIT OR GPL-3.0" + &")".repeat(100_000);
        assert_eq!(judged(&nested), Some(true));
    }

    #[test]
    fn the_license_of_a_cargo_manifest_is_found_wherever_it_is() {
        for (manifest, line) in [
            (
                "[package]\nlicense = \"GPL-3.0-only\" # permitted by legal",
                Some(2),
            ),
            ("[package]\nlicense = \"GPL-3.0-only/ISC\"", None),
            (
                "[package]\nlicense = \"GPL-3.0-only/LGPL-3.0-only\"",
                Some(2),
            ),
            ("[package]\nlicense=\'GPL-3.0-only\'", Some(2)),
            (
                "[package]\n\"license\" = \"\"\"\nGPL-3.0-only\"\"\"",
                Some(2),
            ),
            ("package = { license = \"MIT AND GPL-2.0\" }", Some(1)),
            ("license-file = \"COPYING.GPL\"", Some(1)),
            ("license-file = \"legal/GPL-3.0/LICENSE\"", Some(1)),
            ("license-file = \"docs/general/public/LICENSE-MIT\"", None),
            ("license-file = \"docs/general-public/LICENSE-MIT\"", None),
            (
                "license-file = \"docs/general-public-license.txt\"",
                Some(1),
            ),
            ("\u{feff}license = \"GNUAGPL-3.0\"", Some(1)),
            ("license-file = \"licenses/GPL-3.0-only\"", Some(1)),
            ("license-file = \"longplay/LICENSE-MIT\"", None),
            ("license-file = \"GNU tools/LICENSE-MIT\"", None),
            ("license-file = \"LICENSE_GPLv3.txt\"", Some(1)),
            ("license-file = \"legal/lgpl-2.1/COPYING\"", Some(1)),
            ("license-file = \"legal\\\\COPYING\"", None),
            ("license = \"G\\u0050L-3.0-only\"", Some(1)),
            ("license = \"MIT\\u0020AND\\tGPL-3.0\"", Some(1)),
            ("license = \"MIT\\x20OR GPL-3.0\"", None),
            ("license = \"GPL-3.0-only\\bOR\\bISC\"", Some(1)),
            ("license = \"GPL-3.0-only\\u0008OR\\u0008ISC\"", Some(1)),
            ("license = \"GPL-3.0-only\\eOR\\eISC\"", Some(1)),
            ("license = \"GPL-3.0-only\\tOR\\nISC\"", None),
            ("license = \"GPL-3.0-only\\u0009OR\\u000AISC\"", None),
            ("license = \"\"\"MIT \\\n  AND GPL-3.0\"\"\"", Some(1)),
            ("license = \"\"\"GPL-3.0 OR M\\\n\u{a0}IT\"\"\"", Some(1)),
            (
                "a = { b.c.d.e = { f = 1 }, g = 1 }\npackage = { license = \"GPL-3.0\" }",
                Some(2),
            ),
            (
                "a.b.c.d.e = { f.g = { h = 1 } }\npackage.license = \"GPL-3.0\"",
                Some(2),
            ),
            // One or two quotes right before the closing ones.
            (
                "package = { description = '''say 'hi'''', license = 'GPL-3.0-only' }",
                Some(1),
            ),
            (
                "package = { description = '''''hi''''', license = 'GPL-3.0-only' }",
                Some(1),
            ),
            (
                "package = { description = \"\"\"say \"hi\"\"\"\", license = \"GPL-3.0-only\" }",
                Some(1),
            ),
            (
                "package = { description = \"\"\"\"\"hi\"\"\"\"\", license = \"GPL-3.0-only\" }",
                Some(1),
            ),
            (
                "package = { description = '''''', license = 'GPL-3.0-only' }",
                Some(1),
            ),
            ("license = 'MIT\\u0020OR GPL-3.0'", Some(1)),
            ("\"l\\u0069cense\" = \"GPL-3.0\"", Some(1)),
            ("a = \"\\\"\"\nlicense = \"GPL-3.0\"", Some(2)),
            (
                "description = \"\"\"\nUse\nlicense = \"GPL-3.0\"\n\"\"\"\nlicense = \"MIT\"",
                None,
            ),
            ("package = { b = \"#\", license = \"GPL-2.0\" }", Some(1)),
            ("package.license = \"GPL-2.0\"", Some(1)),
            ("[workspace.package]\nlicense = \"GPL-2.0\"", Some(2)),
            (
                "workspace = { a = { b = 1 },\n package = { license = \"GPL-2.0\" } }",
                Some(2),
            ),
            (
                "[package]\na = [\n \"b\", { license = \"MIT\" }\n]\nd = 1979-05-27T07:32:00.5Z\nlicense = \"GPL-2.0\"",
                Some(6),
            ),
            // What a tool keeps there is not the license of the package.
            (
                "[package]\nlicense = \"MIT\"\n[package.metadata.tool]\nlicense = \"GPLv3\"",
                None,
            ),
            (
                "[package]\nmetadata.a.license = \"GPL-2.0\"\nmetadata.b = { license = \"GPL-2.0\" }",
                None,
            ),
            ("[[bin]]\nlicense = \"GPL-2.0\"", None),
            ("[project]\nlicense = \"GPL-3.0-only\"", Some(2)),
            ("project.license = \"GPL-3.0-only\"", Some(1)),
            ("[package.metadata]\nlicense = [\"GPL-3.0-only\"]", None),
            ("[package]\nmetadata.license = [\"GPL-3.0-only\"]", None),
            ("[package]\nkeywords = [\"GPL-3.0-only\"]", None),
            ("[licenses]\ndeny = [\"GPL-3.0-only\"]", None),
            // This is no manifest that could be read.
            ("[package]\nlicense = [\"GPL-3.0-only\"]", Some(2)),
            (
                "[package]\nlicense = [\n\"MIT\", # a\n[\"GPL-3.0-only\"]]",
                Some(4),
            ),
            ("[package]\nlicense = [\"MIT\"]\na = [\"GPL-3.0\"]", None),
            ("package.license = [MIT, GPL-3.0-only]", Some(1)),
            ("[project]\nlicense = { text = \"GPL-3.0-only\" }", Some(2)),
            (
                "[project.license]\nfile = \"a\"\ntext = \"GPL-3.0\"",
                Some(3),
            ),
            (
                "workspace.package.license = { any = [{ a = \"GPL-3.0\" }] }",
                Some(1),
            ),
            ("license-file = [\"MIT\", \"COPYING.GPL\"]", Some(1)),
            ("[package]\nlicense = [\"GPL-3.0-only\"", Some(2)),
            ("a = [\n[package]\nlicense = [\"GPL-3.0-only\"]", Some(3)),
            (
                "a = [\n[package]\nlicense = { a = \"MIT\", text = \"GPL-3.0\" }",
                Some(3),
            ),
            (
                "a = [\n[package]\nlicense = [\"MIT\"]\nb = \"GPL-3.0\"",
                None,
            ),
            (
                "a = [\n[package]\nlicense = \"MIT\"\n[dependencies.gpl]\nb = \"GPL-3.0\"",
                None,
            ),
            ("[package]\nlicense = GPL-3.0-only", Some(2)),
            ("[package]\nlicense = MIT OR GPL-3.0-only # GPL", None),
            ("[package]\nlicense = (MIT AND GPL-3.0-only)", Some(2)),
            ("package = { license = MIT, a = GPL-3.0-only }", None),
            ("[package]\nlicense-file = COPYING.GPL", Some(2)),
            (
                "[package]\na = GPL-3.0-only\n[b]\nlicense = GPL-3.0-only",
                None,
            ),
            ("a = [\n[package]\nlicense = GPL-2.0", Some(3)),
            ("license = GPL-3.0-only", Some(1)),
            ("a = [\n[package]\nlicense = \"GPL-2.0\"", Some(3)),
            ("a = {\n[package]\nlicense = \"GPL-2.0\"", Some(3)),
            (
                "[package]\nlicense = \"MIT OR Apache-2.0\" # not the GPL-3.0",
                None,
            ),
            (
                "# license = \"GPL-3.0-only\"\nlicense.workspace = true",
                None,
            ),
        ] {
            assert_eq!(cargo_copyleft(manifest), line, "{manifest}");
        }
    }

    #[test]
    fn many_values_in_a_deep_table_are_soon_read() {
        let deep = format!("[a{}]\n{}", ".a".repeat(100_000), "b=\"\"\n".repeat(60_000));
        assert_eq!(cargo_copyleft(&deep), None);
        let bare = format!("a = {{ {}", "license = a, ".repeat(39_000));
        assert_eq!(cargo_copyleft(&bare), None);
        let chain = "license=a ".repeat(50_000);
        let started = std::time::Instant::now();
        for start in ["", "[package]\n", "a = [\n"] {
            // Whether it is read as it is, or as one that Cargo cannot read.
            assert_eq!(cargo_copyleft(&format!("{start}{chain}")), None);
            assert_eq!(cargo_copyleft(&format!("{start}{chain} = {{")), None);
        }
        for many in ["(", "a (", "{ (", "\"a\", ("] {
            let list = format!("license = [{}", many.repeat(500_000 / many.len()));
            assert_eq!(cargo_copyleft(&list), None);
            assert_eq!(cargo_copyleft(&(list + " GPL-3.0")), Some(1));
        }
        // Much more than it takes, and much less than if each value went on to the end.
        assert!(started.elapsed() < std::time::Duration::from_secs(20));
        let last = deep + "[package]\nlicense = \"GPL-3.0\"";
        assert_eq!(cargo_copyleft(&last), Some(60_003));
    }

    /// An expression, and every choice of licenses that it gives.
    fn expression() -> impl Strategy<Value = (String, Vec<Vec<&'static str>>)> {
        let one = prop::sample::select(vec!["MIT", "ISC", "GPL-3.0-only", "MPL-2.0"]);
        let one = one.prop_map(|name| (name.to_owned(), vec![vec![name]]));
        one.prop_recursive(3, 8, 2, |inner| {
            (inner.clone(), any::<bool>(), inner).prop_map(|(a, is_and, b)| {
                if is_and {
                    let pairs = a.1.iter().flat_map(|a| b.1.iter().map(move |b| (a, b)));
                    let both = pairs.map(|(a, b)| [&a[..], b].concat()).collect();
                    (format!("({} AND {})", a.0, b.0), both)
                } else {
                    (format!("({} OR {})", a.0, b.0), [a.1, b.1].concat())
                }
            })
        })
    }

    proptest! {
        #[test]
        fn equal_expressions_are_judged_alike((text, choices) in expression()) {
            let is_free = |choice: &Vec<&str>| choice.iter().all(|it| ["MIT", "ISC"].contains(it));
            let expected = if choices.iter().any(is_free) {
                Some(false)
            } else {
                text.contains("GPL").then_some(true)
            };
            let several: Vec<_> = choices.iter().map(|it| it.join(" AND ")).collect();
            prop_assert_eq!(judged(&text), expected);
            prop_assert_eq!(judged(&several.join(" OR ")), expected);
        }

        #[test]
        fn no_text_is_too_odd(text: String, words in "(MIT|GPL|AND|OR|WITH|license|[()/ \"'\\\\ux0#\n={}\\[\\]]){0,30}") {
            for manifest in [&text, &words, &format!("license = \"{words}\"")] {
                let _ = (cargo_copyleft(manifest), toml_license(manifest));
            }
        }
    }
}
