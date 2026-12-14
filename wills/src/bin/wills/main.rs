//! `wills`: slim read-only judgement utility over Merci records.
//!
//! `wills` reads committed manifests, pins, and evidence records without
//! running checkers or mutating the workspace. To pin revisions, run checkers,
//! check Lean boundaries, or run proof-graph analyses (`merciless` /
//! `merciful`), use MerCI.

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::ExitCode;

use wills::exec;
use wills::git::Checkout;
use wills::{
    ClaimId, ComponentId, Evaluator, Freshness, Impact, Pin, PointerWidth, Project, ProjectId,
    SupportEval, Target, Workspace,
};

const USAGE: &str = "\
usage: wills [--root DIR] COMMAND

  validate                                  validate every project
  status PROJECT [--pointer-width N]        evidence freshness and claim standing
  relies PROJECT COMPONENT [--pointer-width N]
                                            claims the component relies on
  evidence PROJECT CLAIM [--pointer-width N]
                                            what checks the claim
  stale PROJECT --to REV [--checkout DIR]   what moving the pin to REV reruns

`wills` is read-only judgement analysis. To pin revisions, run checks, audit
sources, check Lean boundaries, or run proof-graph analyses (`merciless` /
`merciful`), use MerCI.
";

struct Args {
    root: PathBuf,
    words: Vec<String>,
    flags: BTreeMap<String, Vec<String>>,
    switches: Vec<String>,
}

fn parse(mut raw: impl Iterator<Item = String>) -> Result<Args, String> {
    let mut args = Args {
        root: PathBuf::from("."),
        words: Vec::new(),
        flags: BTreeMap::new(),
        switches: Vec::new(),
    };
    while let Some(arg) = raw.next() {
        match arg.as_str() {
            "--help" | "-h" => args.switches.push(arg),
            flag if flag.starts_with("--") => {
                let value = raw.next().ok_or_else(|| format!("{flag} needs a value"))?;
                match flag {
                    "--root" => args.root = value.into(),
                    "--to" | "--checkout" | "--pointer-width" => {
                        args.flags
                            .entry(flag[2..].to_owned())
                            .or_default()
                            .push(value);
                    }
                    _ => return Err(format!("unknown flag {flag}")),
                }
            }
            _ => args.words.push(arg),
        }
    }
    Ok(args)
}

impl Args {
    fn one(&self, flag: &str) -> Result<Option<&str>, String> {
        match self.flags.get(flag).map(Vec::as_slice) {
            None => Ok(None),
            Some([value]) => Ok(Some(value)),
            Some(_) => Err(format!("--{flag} given twice")),
        }
    }

    fn has_switch(&self, switch: &str) -> bool {
        self.switches.iter().any(|item| item == switch)
    }

    fn target(&self) -> Result<Target, String> {
        let pointer_width = self
            .one("pointer-width")?
            .map(|bits| {
                bits.parse::<u8>()
                    .map_err(|_| format!("bad pointer width {bits}"))
                    .and_then(|bits| {
                        PointerWidth::try_from(bits).map_err(|error| error.to_string())
                    })
            })
            .transpose()?;
        Ok(Target { pointer_width })
    }

    fn checkout(&self, workspace: &Workspace, project: &ProjectId) -> Result<Checkout, String> {
        let dir = match self.one("checkout")? {
            Some(dir) => PathBuf::from(dir),
            None => workspace
                .checkout(project)
                .map_err(|error| error.to_string())?,
        };
        Checkout::open(&dir)
    }
}

fn project_id(text: Option<&String>) -> Result<ProjectId, String> {
    ProjectId::new(text.ok_or("missing PROJECT")?).map_err(|error| error.to_string())
}

fn main() -> ExitCode {
    match run(std::env::args().skip(1)) {
        Ok(code) => code,
        Err(error) => {
            eprintln!("wills: {error}");
            ExitCode::FAILURE
        }
    }
}

fn run(raw: impl Iterator<Item = String>) -> Result<ExitCode, String> {
    let args = parse(raw)?;
    exec::install_cancellation()?;
    if args.has_switch("--help") || args.has_switch("-h") || args.words.is_empty() {
        print!("{USAGE}");
        return Ok(ExitCode::SUCCESS);
    }
    let command = args.words[0].as_str();
    let operands = &args.words[1..];
    if matches!(command, "pin" | "check") {
        return Err(format!(
            "`{command}` moved to `merci`; run `merci {command} ...` instead"
        ));
    }
    let workspace = Workspace::open(&args.root).map_err(|error| error.to_string())?;
    match command {
        "validate" => {
            for id in workspace.projects().map_err(|error| error.to_string())? {
                let loaded = workspace.load(&id).map_err(|error| error.to_string())?;
                println!(
                    "{id}: {} claims, {} evidence, {} records, pinned at {}",
                    loaded.project.claims().count(),
                    loaded.project.evidence().count(),
                    loaded.records.len(),
                    loaded.project.pin.revision.short()
                );
            }
            Ok(ExitCode::SUCCESS)
        }
        "status" | "relies" | "evidence" => {
            let id = project_id(operands.first())?;
            let loaded = workspace.load(&id).map_err(|error| error.to_string())?;
            let evaluator = Evaluator::new(
                &loaded.project,
                &loaded.records,
                &loaded.observed,
                args.target()?,
            );
            match command {
                "status" => Ok(status(&evaluator)),
                "relies" => {
                    let component = ComponentId::new(operands.get(1).ok_or("missing COMPONENT")?)
                        .map_err(|error| error.to_string())?;
                    if loaded.project.component(&component).is_none() {
                        return Err(format!("{id} declares no component {component}"));
                    }
                    for claim in evaluator.relied_on(&component) {
                        println!("{claim}\t{}", evaluator.claim(&claim).status.as_str());
                    }
                    Ok(ExitCode::SUCCESS)
                }
                _ => {
                    let claim = ClaimId::new(operands.get(1).ok_or("missing CLAIM")?)
                        .map_err(|error| error.to_string())?;
                    if loaded.project.claim(&claim).is_none() {
                        return Err(format!("{id} declares no claim {claim}"));
                    }
                    explain(&evaluator, &claim, 0);
                    Ok(ExitCode::SUCCESS)
                }
            }
        }
        "stale" => {
            let id = project_id(operands.first())?;
            let loaded = workspace.load(&id).map_err(|error| error.to_string())?;
            let revision = args.one("to")?.ok_or("stale needs --to REV")?;
            let checkout = args.checkout(&workspace, &id)?;
            let (next, files) = moved_pin(&checkout, &loaded.project, revision)?;
            let evaluator = Evaluator::new(
                &loaded.project,
                &loaded.records,
                &loaded.observed,
                args.target()?,
            );
            print_impact(&evaluator.impact(&next));
            for lost in lost_anchors(&loaded.project, &files) {
                println!("lost\t{lost}");
            }
            Ok(ExitCode::SUCCESS)
        }
        other => Err(format!("unknown command {other}\n{USAGE}")),
    }
}

/// A pin of `revision` in `checkout` for `project`.
fn moved_pin(
    checkout: &Checkout,
    project: &Project,
    revision: &str,
) -> Result<(Pin, BTreeMap<wills::RelPath, Vec<u8>>), String> {
    let revision = checkout.resolve(revision)?;
    checkout.pin(&project.id, &project.pin.origin, revision)
}

/// Components whose file or anchor is missing from `files`.
fn lost_anchors(project: &Project, files: &BTreeMap<wills::RelPath, Vec<u8>>) -> Vec<String> {
    project
        .components()
        .filter_map(|component| {
            let file = component.file.as_ref()?;
            let Some(bytes) = files.get(file) else {
                return Some(format!("component {}: {file} is gone", component.id));
            };
            let anchor = component.anchor.as_ref()?;
            (!String::from_utf8_lossy(bytes).contains(anchor.as_str())).then(|| {
                format!(
                    "component {}: anchor {anchor:?} is gone from {file}",
                    component.id
                )
            })
        })
        .collect()
}

fn freshness(state: &Freshness) -> String {
    match state {
        Freshness::Current => "current".into(),
        Freshness::Missing => "missing".into(),
        Freshness::Stale(drift) => format!("stale ({} changes)", drift.len()),
    }
}

fn status(evaluator: &Evaluator<'_>) -> ExitCode {
    let project = evaluator.project();
    println!("{} at {}", project.id, project.pin.revision);
    for evidence in project.evidence() {
        let state = evaluator.evidence(&evidence.id);
        let verdict = state
            .outcome
            .as_ref()
            .map_or("none", wills::Outcome::verdict);
        println!(
            "evidence {}\t{}\t{verdict}",
            evidence.id,
            freshness(&state.freshness)
        );
    }
    for claim in project.claims() {
        println!(
            "claim {}\t{}",
            claim.id,
            evaluator.claim(&claim.id).status.as_str()
        );
    }
    for (evidence, site, current) in evaluator.open_sorry() {
        let note = if current { "" } else { " (stale record)" };
        println!(
            "sorry {}:{}:{} via {evidence}{note}",
            site.module, site.line, site.column
        );
    }
    for (evidence, theorem, current) in evaluator.open_declarations() {
        let note = if current { "" } else { " (stale record)" };
        println!("open {theorem} via {evidence}{note}");
    }
    let stale = project.evidence().any(|evidence| {
        !matches!(
            evaluator.evidence(&evidence.id).freshness,
            Freshness::Current
        )
    });
    if stale {
        ExitCode::FAILURE
    } else {
        ExitCode::SUCCESS
    }
}

fn explain(evaluator: &Evaluator<'_>, claim: &ClaimId, depth: usize) {
    let indent = "  ".repeat(depth);
    let eval = evaluator.claim(claim);
    let statement = &evaluator
        .project()
        .claim(claim)
        .expect("declared")
        .statement;
    println!(
        "{indent}{claim}: {}\n{indent}  {statement}",
        eval.status.as_str()
    );
    for support in &eval.supports {
        let assumed: Vec<String> = evaluator
            .assumptions(claim, support)
            .iter()
            .map(ToString::to_string)
            .collect();
        let assumed = if assumed.is_empty() {
            String::new()
        } else {
            format!(" assuming {}", assumed.join(", "))
        };
        match support {
            SupportEval::Checked { evidence, status } => {
                println!("{indent}  - {} by {evidence}{assumed}", status.as_str());
            }
            SupportEval::Theorem {
                evidence,
                theorem,
                axioms,
                status,
            } => {
                let axioms = axioms
                    .as_ref()
                    .map_or_else(|| "not recorded".into(), |list| list.join(", "));
                println!(
                    "{indent}  - {} by {theorem} in {evidence} (axioms: {axioms}){assumed}",
                    status.as_str()
                );
            }
            SupportEval::ViaModel {
                claim: model,
                correspondence,
                evidence,
                status,
            } => {
                let link = evidence
                    .as_ref()
                    .map_or_else(|| "open".to_owned(), ToString::to_string);
                println!(
                    "{indent}  - {} via {correspondence} ({link}){assumed}",
                    status.as_str()
                );
                explain(evaluator, model, depth + 2);
            }
        }
    }
    for (premise, standing) in &eval.premises {
        println!("{indent}  premise {premise}: {}", standing.as_str());
    }
}

fn print_impact(impact: &Impact) {
    for (path, ..) in &impact.changed {
        println!("changed\t{path}");
    }
    for evidence in &impact.rerun {
        println!("rerun\t{evidence}");
    }
    for evidence in &impact.pending {
        println!("pending\t{evidence}\t(if regenerated outputs change)");
    }
    for (claim, before, after) in &impact.claims {
        println!("claim\t{claim}\t{} -> {}", before.as_str(), after.as_str());
    }
    for component in &impact.components {
        println!("component\t{component}");
    }
    for path in &impact.software_only {
        println!("software-only\t{path}");
    }
    for path in &impact.untracked {
        println!("untracked\t{path}");
    }
    if impact.changed.is_empty() {
        println!("no file changes");
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn args(words: &[&str]) -> Result<Args, String> {
        parse(words.iter().map(|word| (*word).to_owned()))
    }

    #[test]
    fn flags_take_one_value_and_unknown_flags_are_refused() {
        let parsed = args(&["--root", "/r", "status", "p", "--pointer-width", "64"]).unwrap();
        assert_eq!(parsed.root, PathBuf::from("/r"));
        assert_eq!(parsed.words, ["status", "p"]);
        assert!(args(&["--frobnicate", "x"]).is_err());
        assert!(args(&["stale", "p", "--to"]).is_err());
        let twice = args(&["stale", "p", "--to", "a", "--to", "b"]).unwrap();
        assert!(twice.one("to").is_err());
    }

    #[test]
    fn pin_and_check_point_callers_to_merci() {
        let err = run(["check", "demo"].into_iter().map(str::to_owned)).unwrap_err();
        assert!(err.contains("merci check"), "{err}");
        let err = run(["pin", "demo"].into_iter().map(str::to_owned)).unwrap_err();
        assert!(err.contains("merci pin"), "{err}");
    }

    #[test]
    fn pointer_widths_are_closed() {
        assert_eq!(
            args(&["status", "p", "--pointer-width", "32"])
                .unwrap()
                .target()
                .unwrap()
                .pointer_width,
            Some(PointerWidth::W32)
        );
        assert!(
            args(&["status", "p", "--pointer-width", "48"])
                .unwrap()
                .target()
                .is_err()
        );
    }
}
