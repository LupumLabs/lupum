//! Named, single-proposition Isar statement headers.

use core::fmt;

use super::{Error, Kind, Token, lex};

/// A parsed statement header. It opens a proof obligation; it proves nothing.
///
/// Only `lemma name: embedded` and `theorem name: embedded` are admitted, with an
/// ASCII identifier not reserved by Pure, and a quoted string or encoded cartouche. Proposition bytes
/// remain opaque. Attributes, assumptions, fixes, patterns, multiple propositions,
/// proof commands, and theory-dependent syntax require a separate elaborator.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Statement<'a> {
    source: &'a str,
    command: Token<'a>,
    name: Token<'a>,
    proposition: Token<'a>,
}

impl<'a> Statement<'a> {
    /// Complete original input, including comments and whitespace.
    pub const fn source(&self) -> &'a str {
        self.source
    }

    /// The `lemma` or `theorem` command and its original range.
    pub const fn command(&self) -> &Token<'a> {
        &self.command
    }

    /// Unqualified ASCII binding and its original range.
    pub const fn name(&self) -> &Token<'a> {
        &self.name
    }

    /// Opaque proposition, with decoded bytes separate from original spelling.
    pub const fn proposition(&self) -> &Token<'a> {
        &self.proposition
    }
}

/// Required syntactic component, without presentation or source text.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Expected {
    /// `lemma` or `theorem`.
    Command,
    /// An unqualified ASCII identifier.
    Name,
    /// The binding separator `:`.
    Colon,
    /// A double-quoted string or encoded cartouche.
    Proposition,
    /// Only whitespace and informal comments may follow the proposition.
    End,
    /// A proof body starts with `proof` or `by`.
    Proof,
}

/// Lexical refusal or the first unsupported statement component.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StatementError {
    /// A lexical or resource-bound violation in the parsed source.
    Lexical(Error),
    /// Original UTF-8 byte offset of the unexpected token, or end of input.
    Expected {
        /// Required component.
        expected: Expected,
        /// Original byte offset.
        offset: usize,
    },
}

impl fmt::Display for StatementError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Lexical(error) => error.fmt(f),
            Self::Expected { expected, offset } => {
                write!(f, "expected {expected} at byte {offset}")
            }
        }
    }
}

impl core::error::Error for StatementError {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Lexical(error) => Some(error),
            Self::Expected { .. } => None,
        }
    }
}

/// Parse one complete statement header in the fixed source profile.
///
/// The lexer checks resource bounds before parsing. Comments and whitespace are
/// skipped only between components; embedded content is never reparsed here.
/// Lexical errors anywhere in the input take precedence over syntax errors.
///
/// # Errors
/// Refuses lexical errors, unsupported statement forms, and trailing commands.
/// Acceptance establishes neither a well-typed proposition nor a theorem.
pub fn parse_statement(source: &str) -> Result<Statement<'_>, StatementError> {
    let tokens = lex(source).map_err(StatementError::Lexical)?;
    let mut tokens = tokens
        .into_iter()
        .filter(|token| !matches!(token.kind(), Kind::Space | Kind::Comment));
    let mut take = |expected, accepts: fn(&Token<'_>) -> bool| match tokens.next() {
        Some(token) if accepts(&token) => Ok(token),
        token => Err(StatementError::Expected {
            expected,
            offset: token.map_or(source.len(), |token| token.range().start),
        }),
    };
    let command = take(Expected::Command, |token| {
        token.kind() == Kind::Command && matches!(token.raw(), "lemma" | "theorem")
    })?;
    let name = take(Expected::Name, |token| {
        token.kind() == Kind::Ident && RESERVED_NAMES.binary_search(&token.raw()).is_err()
    })?;
    take(Expected::Colon, |token| {
        token.kind() == Kind::Keyword && token.raw() == ":"
    })?;
    let proposition = take(Expected::Proposition, |token| {
        matches!(token.kind(), Kind::String | Kind::Cartouche)
    })?;
    if let Some(token) = tokens.next() {
        return Err(StatementError::Expected {
            expected: Expected::End,
            offset: token.range().start,
        });
    }
    Ok(Statement {
        source,
        command,
        name,
        proposition,
    })
}

// ASCII identifier keywords exported by pinned Isabelle2025-2 Pure.
// The differential check exercises every reserved name against the real parser.
const RESERVED_NAMES: &[&str] = &[
    "ML",
    "ML_command",
    "ML_export",
    "ML_file",
    "ML_file_debug",
    "ML_file_no_debug",
    "ML_prf",
    "ML_val",
    "ROOTS_file",
    "SML_export",
    "SML_file",
    "SML_file_debug",
    "SML_file_no_debug",
    "SML_import",
    "abbreviation",
    "abbrevs",
    "adhoc_overloading",
    "alias",
    "also",
    "and",
    "apply",
    "apply_end",
    "assume",
    "assumes",
    "attribute_setup",
    "axiomatization",
    "back",
    "begin",
    "bibtex_file",
    "binder",
    "bundle",
    "by",
    "case",
    "chapter",
    "class",
    "class_deps",
    "code_datatype",
    "compile_generated_files",
    "congproc",
    "consider",
    "constrains",
    "consts",
    "context",
    "corollary",
    "declaration",
    "declare",
    "default_sort",
    "defer",
    "define",
    "defines",
    "definition",
    "done",
    "end",
    "experiment",
    "export_classpath",
    "export_files",
    "export_generated_files",
    "export_prefix",
    "external_file",
    "external_files",
    "extract",
    "extract_type",
    "finally",
    "find_consts",
    "find_theorems",
    "fix",
    "fixes",
    "for",
    "from",
    "full_prf",
    "generate_file",
    "global_interpretation",
    "have",
    "help",
    "hence",
    "hide_class",
    "hide_const",
    "hide_fact",
    "hide_type",
    "identifier",
    "if",
    "imports",
    "in",
    "include",
    "includes",
    "including",
    "infix",
    "infixl",
    "infixr",
    "instance",
    "instantiation",
    "interpret",
    "interpretation",
    "is",
    "judgment",
    "keywords",
    "lemma",
    "lemmas",
    "let",
    "local_setup",
    "locale",
    "locale_deps",
    "method_setup",
    "moreover",
    "named_theorems",
    "next",
    "no_adhoc_overloading",
    "no_notation",
    "no_syntax",
    "no_translations",
    "no_type_notation",
    "nonterminal",
    "notation",
    "note",
    "notepad",
    "notes",
    "obtain",
    "obtains",
    "oops",
    "open",
    "open_bundle",
    "opening",
    "oracle",
    "output",
    "overloaded",
    "overloading",
    "paragraph",
    "parse_ast_translation",
    "parse_translation",
    "passive",
    "pervasive",
    "prefer",
    "premises",
    "presume",
    "prf",
    "print_ML_antiquotations",
    "print_abbrevs",
    "print_antiquotations",
    "print_ast_translation",
    "print_attributes",
    "print_bundles",
    "print_cases",
    "print_classes",
    "print_codesetup",
    "print_commands",
    "print_context",
    "print_context_tracing",
    "print_definitions",
    "print_defn_rules",
    "print_facts",
    "print_interps",
    "print_locale",
    "print_locales",
    "print_methods",
    "print_options",
    "print_rules",
    "print_simpset",
    "print_state",
    "print_statement",
    "print_syntax",
    "print_term_bindings",
    "print_theorems",
    "print_theory",
    "print_trans_rules",
    "print_translation",
    "private",
    "proof",
    "prop",
    "proposition",
    "qed",
    "qualified",
    "realizability",
    "realizers",
    "rewrites",
    "scala_build_generated_files",
    "schematic_goal",
    "section",
    "setup",
    "show",
    "shows",
    "simproc_setup",
    "sorry",
    "structure",
    "subclass",
    "subgoal",
    "sublocale",
    "subparagraph",
    "subsection",
    "subsubsection",
    "supply",
    "syntax",
    "syntax_consts",
    "syntax_declaration",
    "syntax_types",
    "term",
    "text",
    "text_raw",
    "then",
    "theorem",
    "theory",
    "thm",
    "thm_deps",
    "thm_oracles",
    "thus",
    "thy_deps",
    "translations",
    "txt",
    "typ",
    "type_alias",
    "type_notation",
    "type_synonym",
    "typed_print_translation",
    "typedecl",
    "ultimately",
    "unbundle",
    "unchecked",
    "unfolding",
    "unused_thms",
    "using",
    "weak_congproc",
    "welcome",
    "when",
    "where",
    "with",
    "write",
];

impl fmt::Display for Expected {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Command => "`lemma` or `theorem`",
            Self::Name => "an identifier",
            Self::Colon => "`:`",
            Self::Proposition => "a proposition",
            Self::End => "the end of the statement",
            Self::Proof => "`proof` or `by`",
        })
    }
}
