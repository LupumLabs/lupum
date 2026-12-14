//! Parsers for what checkers print. Each takes the captured text and returns
//! only what the text proves; anything unrecognized is left out, so a
//! verdict can never be read from output that does not state it.

use std::collections::BTreeMap;

use crate::{LeanModule, LeanName};

/// The axioms a passing theorem may depend on: Lean's standard three.
/// `sorryAx` marks an open proof; anything else fails the check.
pub const AXIOM_CEILING: [&str; 3] = ["propext", "Classical.choice", "Quot.sound"];

/// Removes ANSI escape sequences such as terminal colors.
fn plain(text: &str) -> String {
    let mut out = String::with_capacity(text.len());
    let mut chars = text.chars().peekable();
    while let Some(char) = chars.next() {
        if char == '\u{1b}' {
            if chars.peek() == Some(&'[') {
                chars.next();
                for code in chars.by_ref() {
                    if code.is_ascii_alphabetic() {
                        break;
                    }
                }
            }
        } else {
            out.push(char);
        }
    }
    out
}

/// What Kani printed about one harness run.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KaniSummary {
    /// Verification conditions checked.
    pub checks: u32,
    /// Verification conditions that failed.
    pub failed: u32,
    /// Whether Kani printed `VERIFICATION:- SUCCESSFUL` and no failure.
    pub successful: bool,
}

/// Reads `** <failed> of <checks> failed` and the verification line from
/// Kani's terse output. Refuses output that names more than one result.
#[must_use]
pub fn kani_summary(output: &str) -> Option<KaniSummary> {
    let output = plain(output);
    let mut counts = None;
    let mut verdicts = Vec::new();
    for line in output.lines().map(str::trim) {
        if let Some(rest) = line.strip_prefix("** ") {
            let mut words = rest.split_whitespace();
            let parsed = match (
                words.next(),
                words.next(),
                words.next(),
                words.next(),
                words.next(),
            ) {
                (Some(failed), Some("of"), Some(checks), Some("failed"), None) => {
                    failed.parse().ok().zip(checks.parse().ok())
                }
                _ => None,
            };
            if counts.replace(parsed?).is_some() {
                return None;
            }
        } else if let Some(verdict) = line.strip_prefix("VERIFICATION:- ") {
            verdicts.push(verdict.to_owned());
        }
    }
    let (failed, checks) = counts?;
    let [verdict] = verdicts.as_slice() else {
        return None;
    };
    Some(KaniSummary {
        checks,
        failed,
        successful: verdict == "SUCCESSFUL" && failed == 0,
    })
}

/// A message's severity.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Severity {
    /// `error:`
    Error,
    /// `warning:`
    Warning,
    /// `info:`
    Info,
}

/// One positioned message from Lean.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LeanMessage {
    /// One-based line.
    pub line: u32,
    /// Zero-based column.
    pub column: u32,
    /// Severity.
    pub severity: Severity,
    /// First line of the message text.
    pub text: String,
}

impl LeanMessage {
    /// Whether Lean reports a `sorry` at this position.
    #[must_use]
    pub fn is_sorry(&self) -> bool {
        // Lean 4.31 quotes with backticks; earlier releases used single quotes.
        self.severity == Severity::Warning
            && matches!(
                self.text.as_str(),
                "declaration uses `sorry`" | "declaration uses 'sorry'"
            )
    }
}

/// Reads `<file>:<line>:<column>: <severity>: <text>` lines that name `file`.
#[must_use]
pub fn lean_messages(output: &str, file: &str) -> Vec<LeanMessage> {
    plain(output)
        .lines()
        .filter_map(|line| {
            let rest = line.strip_prefix(file)?.strip_prefix(':')?;
            let (line_number, rest) = rest.split_once(':')?;
            let (column, rest) = rest.split_once(':')?;
            let rest = rest.strip_prefix(' ')?;
            let (severity, text) = [
                ("error: ", Severity::Error),
                ("warning: ", Severity::Warning),
                ("info: ", Severity::Info),
            ]
            .into_iter()
            .find_map(|(prefix, severity)| {
                rest.strip_prefix(prefix).map(|text| (severity, text))
            })?;
            Some(LeanMessage {
                line: line_number.parse().ok()?,
                column: column.parse().ok()?,
                severity,
                text: text.trim_end().to_owned(),
            })
        })
        .collect()
}

/// Axioms of each theorem, from `#print axioms` output.
pub type LeanAxioms = BTreeMap<LeanName, Vec<String>>;

/// Reads `'<name>' depends on axioms: [..]` and `'<name>' does not depend
/// on any axioms`, including lists Lean wraps over several lines.
#[must_use]
pub fn lean_axioms(output: &str) -> LeanAxioms {
    let output = plain(output);
    let mut found = LeanAxioms::new();
    let mut rest = output.as_str();
    while let Some(start) = rest.find('\'') {
        rest = &rest[start + 1..];
        let Some(end) = rest.find('\'') else { break };
        let (name, after) = (&rest[..end], &rest[end + 1..]);
        let Ok(name) = LeanName::new(name) else {
            continue;
        };
        if let Some(after) = after.strip_prefix(" does not depend on any axioms") {
            found.insert(name, Vec::new());
            rest = after;
        } else if let Some(after) = after.strip_prefix(" depends on axioms: [") {
            let Some(close) = after.find(']') else { break };
            let axioms = after[..close]
                .split(',')
                .map(|axiom| axiom.split_whitespace().collect::<String>())
                .filter(|axiom| !axiom.is_empty())
                .collect();
            found.insert(name, axioms);
            rest = &after[close + 1..];
        }
    }
    found
}

/// Declarations the probe's sweep reports as depending on `sorryAx`, as Lean
/// spells them. Kept as text: a private declaration's mangled name is not a
/// [`LeanName`], and dropping it would hide the very thing the sweep finds.
#[must_use]
pub fn lean_unfinished(output: &str) -> Vec<String> {
    plain(output)
        .lines()
        .filter_map(|line| line.split_once("merci-unfinished '").map(|(_, rest)| rest))
        .map(|rest| {
            rest.strip_suffix('\'')
                .unwrap_or(rest)
                .chars()
                .take(MAX_NAME_TEXT)
                .collect()
        })
        .collect()
}

/// Longest declaration name kept from tool output, in characters.
const MAX_NAME_TEXT: usize = 512;

/// Most declarations a recorded graph may hold, and most edges of one.
const MAX_GRAPH_NODES: usize = 1 << 20;
const MAX_GRAPH_EDGES: usize = 1 << 16;

/// The declaration graph the probe printed, one `merci-graph` line per
/// declaration, sorted by name. A malformed, oversized, or repeated line
/// refuses the whole graph: a partial graph would hide uses.
///
/// # Errors
///
/// Names the first line that is not a declaration of the graph.
pub fn lean_graph(output: &str) -> Result<Vec<crate::Declaration>, String> {
    let mut graph: Vec<crate::Declaration> = Vec::new();
    for line in plain(output).lines() {
        let Some((_, json)) = line.split_once("merci-graph ") else {
            continue;
        };
        let node: crate::Declaration =
            serde_json::from_str(json).map_err(|error| format!("malformed graph line: {error}"))?;
        let names = std::iter::once(&node.name)
            .chain(&node.uses)
            .chain(&node.reaches);
        if names
            .clone()
            .any(|name| name.is_empty() || name.chars().count() > MAX_NAME_TEXT)
            || node.uses.len() + node.reaches.len() > MAX_GRAPH_EDGES
        {
            return Err(format!("graph line for {} is out of bounds", node.name));
        }
        graph.push(node);
        if graph.len() > MAX_GRAPH_NODES {
            return Err("the declaration graph is too large to record".into());
        }
    }
    graph.sort_by(|a, b| a.name.cmp(&b.name));
    match crate::record::graph_problem(&graph) {
        Some(problem) => Err(problem),
        None => Ok(graph),
    }
}

/// The first error Aeneas reports, with the source location it names, if it
/// says the source uses a construct Aeneas does not support. Any other error
/// is a failure of the run, not a refusal of the source.
#[must_use]
pub fn aeneas_refusal(output: &str) -> Option<String> {
    let output = plain(output);
    let mut lines = output.lines();
    let message = lines
        .find_map(|line| line.trim().strip_prefix("[Error] "))?
        .trim()
        .to_owned();
    let lowered = message.to_ascii_lowercase();
    if !(lowered.contains("not supported") || lowered.contains("unsupported")) {
        return None;
    }
    let source = lines
        .next()
        .map(str::trim)
        .filter(|line| line.starts_with("Source:"));
    Some(source.map_or_else(|| message.clone(), |source| format!("{message} ({source})")))
}

/// Lean source that defines `MerciProbe.report`: a transitive-axiom provider
/// that recomputes closures from checked bodies with fresh recursion state.
pub const AXIOM_PROVIDER: &str = include_str!("axioms.lean");

/// A Lean file that imports `modules` and, for each theorem, first fails
/// unless it proves a proposition and then reports its axioms through
/// [`AXIOM_PROVIDER`]. Returns the text and the one-based line of the first
/// theorem's check; each theorem takes two lines.
#[must_use]
pub fn lean_axiom_probe(modules: &[LeanModule], theorems: &[LeanName]) -> (String, usize) {
    let mut probe: String = modules
        .iter()
        .map(|module| format!("import {module}\n"))
        .collect();
    probe.push_str("import Lean\n");
    probe.push_str(AXIOM_PROVIDER);
    if !probe.ends_with('\n') {
        probe.push('\n');
    }
    let first = probe.lines().count() + 1;
    for theorem in theorems {
        probe.push_str(&format!(
            "example : Prop := type_of% @{theorem}\n#eval MerciProbe.report ``{theorem}\n"
        ));
    }
    // Then every declaration of the checked modules, named or not.
    let roots: Vec<String> = modules.iter().map(|module| format!("`{module}")).collect();
    probe.push_str(&format!("#eval MerciProbe.sweep #[{}]\n", roots.join(", ")));
    // And the declaration graph of the checked modules.
    probe.push_str(&format!("#eval MerciProbe.graph #[{}]\n", roots.join(", ")));
    (probe, first)
}

/// Words of Lean source outside comments: `--` to end of line and nested
/// `/- ... -/` blocks (including doc comments) are dropped.
fn lean_words(source: &str) -> Vec<&str> {
    let bytes = source.as_bytes();
    let mut words = Vec::new();
    let (mut index, mut depth, mut start) = (0, 0usize, None);
    while index < bytes.len() {
        let pair = &bytes[index..bytes.len().min(index + 2)];
        if depth > 0 {
            if pair == b"/-" {
                depth += 1;
                index += 2;
            } else if pair == b"-/" {
                depth -= 1;
                index += 2;
            } else {
                index += 1;
            }
            continue;
        }
        let boundary = pair == b"--" || pair == b"/-" || bytes[index].is_ascii_whitespace();
        if boundary {
            if let Some(from) = start.take() {
                words.push(&source[from..index]);
            }
            if pair == b"--" {
                index = bytes[index..]
                    .iter()
                    .position(|&byte| byte == b'\n')
                    .map_or(bytes.len(), |offset| index + offset);
            } else if pair == b"/-" {
                depth = 1;
                index += 2;
            } else {
                index += 1;
            }
        } else {
            start.get_or_insert(index);
            index += 1;
        }
    }
    if let Some(from) = start {
        words.push(&source[from..]);
    }
    words
}

/// The modules a Lean file's header imports. The header is an optional
/// `module` or `prelude`, then `import` commands, each optionally `public`,
/// `private`, or `meta`, naming one module; it ends at the first other word.
///
/// # Errors
///
/// Refuses an `import` whose module this reader does not parse, such as a
/// quoted `«name»`, so no import escapes a freshness check unnoticed.
pub fn lean_imports(source: &str) -> Result<Vec<String>, String> {
    let module_name = |word: &str| {
        word.split('.').all(|segment| {
            let mut chars = segment.chars();
            matches!(chars.next(), Some(first) if first.is_alphabetic() || first == '_')
                && chars.all(|char| char.is_alphanumeric() || matches!(char, '_' | '\''))
        })
    };
    let mut imports = Vec::new();
    let mut words = lean_words(source).into_iter().peekable();
    while matches!(words.peek(), Some(&("module" | "prelude"))) {
        words.next();
    }
    loop {
        while matches!(words.peek(), Some(&("public" | "private" | "meta"))) {
            words.next();
        }
        if words.next_if_eq(&"import").is_none() {
            break;
        }
        words.next_if_eq(&"all");
        match words.next() {
            Some(name) if module_name(name) => imports.push(name.to_owned()),
            other => {
                return Err(format!(
                    "unsupported import syntax: import {}",
                    other.unwrap_or("<end of file>")
                ));
            }
        }
    }
    Ok(imports)
}

#[cfg(test)]
mod tests {
    use super::*;

    const KANI: &str = "Checking harness budget_is_total_and_transactional...\n\n\
        VERIFICATION RESULT:\n ** 0 of 24 failed\n\nVERIFICATION:- SUCCESSFUL\n\
        Verification Time: 0.05s\n\nManual Harness Summary:\n\
        Complete - 1 successfully verified harnesses, 0 failures, 1 total.\n";

    #[test]
    fn kani_success_and_failure() {
        assert_eq!(
            kani_summary(KANI),
            Some(KaniSummary {
                checks: 24,
                failed: 0,
                successful: true
            })
        );
        let failed = KANI
            .replace("0 of 24", "2 of 24")
            .replace("SUCCESSFUL", "FAILED");
        assert_eq!(
            kani_summary(&failed),
            Some(KaniSummary {
                checks: 24,
                failed: 2,
                successful: false
            })
        );
    }

    #[test]
    fn kani_refuses_output_without_a_single_result() {
        assert_eq!(kani_summary("VERIFICATION:- SUCCESSFUL\n"), None);
        assert_eq!(kani_summary(&format!("{KANI}{KANI}")), None);
        assert_eq!(
            kani_summary(&KANI.replace("** 0 of 24 failed", "** zero of 24 failed")),
            None
        );
    }

    #[test]
    fn lean_messages_and_sorry() {
        let output = "Merci/A.lean:1:8: warning: declaration uses `sorry`\n\
            Merci/A.lean:9:2: error: unsolved goals\nx : Nat\n\
            Other.lean:1:0: error: elsewhere\n";
        let messages = lean_messages(output, "Merci/A.lean");
        assert_eq!(messages.len(), 2);
        assert!(messages[0].is_sorry());
        assert_eq!((messages[1].line, messages[1].column), (9, 2));
        assert_eq!(messages[1].severity, Severity::Error);
        assert_eq!(messages[1].text, "unsolved goals");
    }

    #[test]
    fn lean_axioms_including_wrapped_lists() {
        let output = "'A.b' depends on axioms: [propext, Classical.choice, Quot.sound]\n\
            'A.c' does not depend on any axioms\n\
            'A.d' depends on axioms: [propext,\n sorryAx,\n Classical.choice]\n";
        let axioms = lean_axioms(output);
        assert_eq!(axioms[&LeanName::new("A.b").unwrap()], AXIOM_CEILING);
        assert!(axioms[&LeanName::new("A.c").unwrap()].is_empty());
        assert_eq!(
            axioms[&LeanName::new("A.d").unwrap()],
            ["propext", "sorryAx", "Classical.choice"]
        );
    }

    #[test]
    fn the_axiom_probe_checks_each_theorem_on_two_known_lines() {
        let modules = [LeanModule::new("Merci.A").unwrap()];
        let theorems = [
            LeanName::new("Merci.t").unwrap(),
            LeanName::new("Merci.u").unwrap(),
        ];
        let (probe, first) = lean_axiom_probe(&modules, &theorems);
        let lines: Vec<&str> = probe.lines().collect();
        assert_eq!(lines[0], "import Merci.A");
        assert_eq!(lines[first - 1], "example : Prop := type_of% @Merci.t");
        assert_eq!(lines[first], "#eval MerciProbe.report ``Merci.t");
        assert_eq!(lines[first + 1], "example : Prop := type_of% @Merci.u");
        assert!(!probe.contains("#print axioms"));
    }

    #[test]
    fn lean_imports_read_only_the_header_and_skip_comments() {
        let source = "/-! # Title\n  with /- nested -/ text -/\nmodule\n\
            import Aeneas -- library\npublic import Merci.A\nimport all Batteries.Data.List.Perm\n\
            /- import Not.This -/\nnamespace X\nimport Never\n";
        assert_eq!(
            lean_imports(source).unwrap(),
            ["Aeneas", "Merci.A", "Batteries.Data.List.Perm"]
        );
        assert!(
            lean_imports("def x := 1\nimport Late\n")
                .unwrap()
                .is_empty()
        );
        assert_eq!(
            lean_imports("import A--comment\nimport B").unwrap(),
            ["A", "B"]
        );
        // Syntax this reader cannot normalize is refused, never skipped.
        assert!(lean_imports("import «Batteries».Data.List.Perm\nimport Aeneas\n").is_err());
        assert!(lean_imports("import").is_err());
    }

    #[test]
    fn aeneas_refusal_names_the_construct_and_place() {
        let output = "[\u{1b}[92mInfo\u{1b}[39m ] Imported: out/audit.llbc\n\
            [\u{1b}[91mError\u{1b}[39m] Returns inside of nested loops are not supported yet\n\
            Source: 'src/correspondence.rs', lines 182:0-253:1\n";
        assert_eq!(
            aeneas_refusal(output).as_deref(),
            Some(
                "Returns inside of nested loops are not supported yet \
                 (Source: 'src/correspondence.rs', lines 182:0-253:1)"
            )
        );
        assert_eq!(aeneas_refusal("[Info ] fine\n"), None);
        // Errors that do not name an unsupported construct are failures.
        assert_eq!(
            aeneas_refusal("[Error] Internal error, please file an issue\n"),
            None
        );
        assert!(aeneas_refusal("[Error] Unsupported: dynamic trait objects\n").is_some());
    }

    #[test]
    fn the_graph_is_read_whole_or_refused() {
        let line = |json: &str| format!("Axioms.lean:9:0: info: merci-graph {json}\n");
        let output = [
            line(r#"{"name":"B.y","module":"B","uses":["B.x"],"reaches":["Init.Core"]}"#),
            "Axioms.lean:3:0: info: 'B.y' depends on axioms: []\n".into(),
            line(r#"{"name":"B.x","module":"B"}"#),
        ]
        .concat();
        let graph = lean_graph(&output).unwrap();
        let names: Vec<&str> = graph.iter().map(|node| node.name.as_str()).collect();
        assert_eq!(names, ["B.x", "B.y"]);
        assert_eq!(graph[1].uses, ["B.x"]);
        assert_eq!(graph[1].reaches, ["Init.Core"]);
        // A name with an apostrophe survives: it is JSON, not a quoted word.
        let primed = lean_graph(&line(r#"{"name":"B.x'","module":"B"}"#)).unwrap();
        assert_eq!(primed[0].name, "B.x'");
        for broken in [
            line(r#"{"name":"B.x","module":"B","extra":1}"#),
            line(r#"{"name":"","module":"B"}"#),
            line(r#"{"name":"B.x","module":"not a module"}"#),
            line(&format!(
                r#"{{"name":"{}","module":"B"}}"#,
                "x".repeat(MAX_NAME_TEXT + 1)
            )),
            line(r#"{"name":"B.x","module":"B"}"#).repeat(2),
            line("{truncated"),
        ] {
            assert!(lean_graph(&broken).is_err(), "{broken}");
        }
        assert_eq!(lean_graph("no graph here\n").unwrap(), []);
    }
}
