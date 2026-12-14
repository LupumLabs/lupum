//! The ten legacy reflection controls, using actual instructions and Lean's kernel.
use super::test_support::*;
use super::{encoding, input, inspect, reflection, source_hash};
use crate::LlbcDocument;
use serde_json::{Value, json};
use std::env;
use std::fs::{self, File};
use std::io::Read;
use std::path::PathBuf;
use std::process::{Child, Command, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};
use std::thread;
use std::time::{Duration, Instant};

const INDEX: &str = "vave::petri::continuation_index";
const TIMEOUT: Duration = Duration::from_secs(30);
const DIAGNOSTIC_BYTES: u64 = 256 * 1024;
static INVOCATION: AtomicU64 = AtomicU64::new(0);

fn body<'a>(document: &'a Value, name: &str) -> &'a Value {
    &function(document, name)["body"]["Structured"]["body"]
}

fn body_mut<'a>(document: &'a mut Value, name: &str) -> &'a mut Value {
    &mut function_mut(document, name)["body"]["Structured"]["body"]
}

/// Deliberately omits normal-flow checking and expected paths. Production uses inspect.
fn project(document: &Value, source: &str) -> Result<String, super::Error> {
    let raw = serde_json::to_string(document).expect("serialize reflection mutation");
    let parsed = encoding::parse(&raw)?;
    let mut krate = input::Crate::new(&parsed, source)?;
    krate.census_all()?;
    reflection::project(&mut krate)?.render(&source_hash(source))
}

fn admits(document: &Value, source: &str) {
    let raw = serde_json::to_string(document).expect("serialize reflection mutation");
    inspect(LlbcDocument::try_from(raw.as_str()).unwrap(), source)
        .expect("this semantic mutant passes public structural/frame admission");
}

/// Own the one direct Lean child through success, timeout, I/O failure and panic.
struct OwnedLean(Child);

impl Drop for OwnedLean {
    fn drop(&mut self) {
        if matches!(self.0.try_wait(), Ok(Some(_))) {
            return;
        }
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

fn workspace() -> PathBuf {
    let root = env::var_os("TMPDIR").expect("set a private TMPDIR for Lean controls");
    let root = PathBuf::from(root);
    for _ in 0..100 {
        let id = INVOCATION.fetch_add(1, Ordering::Relaxed);
        let path = root.join(format!("petri-kernel-{}-{id}", std::process::id()));
        match fs::create_dir(&path) {
            Ok(()) => return path,
            Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => {}
            Err(error) => panic!("Lean infrastructure: create {}: {error}", path.display()),
        }
    }
    panic!("Lean infrastructure: no unique workspace");
}

fn bounded_diagnostic(path: &std::path::Path) -> String {
    let mut bytes = Vec::new();
    File::open(path)
        .expect("Lean infrastructure: open diagnostic")
        .take(DIAGNOSTIC_BYTES + 1)
        .read_to_end(&mut bytes)
        .expect("Lean infrastructure: read diagnostic");
    assert!(
        bytes.len() as u64 <= DIAGNOSTIC_BYTES,
        "Lean infrastructure: diagnostic limit exceeded"
    );
    String::from_utf8_lossy(&bytes).into_owned()
}

fn verify(
    document: &Value,
    source: &str,
    declaration: &str,
    frame: &str,
    paths: &str,
    rejected: bool,
) {
    let reflected = project(document, source)
        .expect("project actual mutant instructions")
        .replace("Petri.CallFrame.Reflected", "Petri.CallFrame.Mutant");
    let lean_source = format!(
        "import Petri.ClientCallProfile\n{reflected}\n\nopen Petri.CallFrame\nset_option maxRecDepth 4096 in\nexample : normalize Mutant.{declaration} ({frame}) = some {paths} := by rfl\n"
    );
    let directory = workspace();
    let path = directory.join("Profile.lean");
    let stdout_path = directory.join("stdout.log");
    let stderr_path = directory.join("stderr.log");
    fs::write(&path, lean_source).expect("Lean infrastructure: write profile");
    let stdout = File::create(&stdout_path).expect("Lean infrastructure: create stdout");
    let stderr = File::create(&stderr_path).expect("Lean infrastructure: create stderr");
    let executable = env::var_os("PETRI_FRAME_LEAN").expect("set PETRI_FRAME_LEAN to pinned Lean");
    let lean_path = env::var_os("PETRI_FRAME_LEAN_PATH").expect("set PETRI_FRAME_LEAN_PATH");
    let proofs = env::var_os("PETRI_FRAME_PROOFS").expect("set PETRI_FRAME_PROOFS to proofs root");
    let mut child = OwnedLean(
        Command::new(executable)
            .arg("-DwarningAsError=true")
            .arg(&path)
            .env("LEAN_PATH", lean_path)
            .current_dir(proofs)
            .stdin(Stdio::null())
            .stdout(stdout)
            .stderr(stderr)
            .spawn()
            .expect("Lean infrastructure: start pinned Lean"),
    );
    let started = Instant::now();
    let status = loop {
        for output in [&stdout_path, &stderr_path] {
            assert!(
                fs::metadata(output)
                    .expect("Lean infrastructure: diagnostic metadata")
                    .len()
                    <= DIAGNOSTIC_BYTES,
                "Lean infrastructure: diagnostic limit exceeded in {}",
                directory.display()
            );
        }
        if let Some(status) = child.0.try_wait().expect("Lean infrastructure: poll child") {
            break status;
        }
        assert!(
            started.elapsed() < TIMEOUT,
            "Lean infrastructure: 30-second timeout in {}",
            directory.display()
        );
        thread::sleep(Duration::from_millis(10));
    };
    let output = bounded_diagnostic(&stdout_path) + &bounded_diagnostic(&stderr_path);
    let excerpt: String = output.chars().take(6000).collect();
    if rejected {
        assert_eq!(
            status.code(),
            Some(1),
            "unexpected Lean status {status}: {excerpt}"
        );
        let errors: Vec<_> = output
            .lines()
            .filter(|line| line.contains(": error:"))
            .collect();
        assert!(
            !errors.is_empty()
                && errors
                    .iter()
                    .all(|line| line.contains("Tactic `rfl` failed")),
            "expected only kernel rfl refusal, got infrastructure/other failure: {excerpt}"
        );
    } else {
        assert!(
            status.success(),
            "production normalization failed: {excerpt}"
        );
    }
}

fn tail_uses_first_flag(document: &mut Value) {
    let execute = function_id(document, EXECUTE);
    let b = body(document, BODY);
    let calls: Vec<_> = normal_statement_paths(b)
        .into_iter()
        .filter_map(|path| {
            let node = b.pointer(&path).unwrap();
            (call_target(node) == Some(execute)).then(|| node.clone())
        })
        .collect();
    assert_eq!(calls.len(), 2, "two concrete primitive calls");
    let slots: Vec<_> = calls
        .iter()
        .map(|call| {
            call["kind"]["Call"]["call"]["args"][2]["Move"]["kind"]["Local"]
                .as_u64()
                .unwrap()
        })
        .collect();
    assert_ne!(slots[0], slots[1]);
    let mut changed = 0;
    for slot in slots {
        let assignment = statement_mut(body_mut(document, BODY), |node| {
            node["kind"]["Assign"][0]["kind"] == json!({"Local": slot})
        });
        let value = &mut assignment["kind"]["Assign"][1]["Use"][0]["Copy"]["kind"];
        assert!(
            value.get("Local").is_some(),
            "flag comes from an actual local copy"
        );
        changed += usize::from(*value != json!({"Local": 3}));
        *value = json!({"Local": 3});
    }
    assert_eq!(changed, 1, "only the tail's flag changes");
}

#[test]
#[ignore = "requires fresh Petri fixture and explicit pinned Lean environment"]
fn test_production_profile_in_kernel() {
    let (document, source) = fixture();
    for (name, frame, paths) in [
        ("body", "initial", "bodyPaths"),
        ("wrapper", "initial", "wrapperPaths"),
        (
            "choose",
            "inputs [.input \"choice\", .input \"value\"]",
            "choicePaths",
        ),
        ("index", "inputs [.input \"retired\"]", "indexPaths"),
        (
            "selection",
            "inputs [.input \"application\"]",
            "selectionPaths",
        ),
        (
            "select",
            "inputs [.reference (.input \"source\"), .input \"index\"]",
            "selectPaths",
        ),
    ] {
        verify(&document, &source, name, frame, paths, false);
    }
}

// Retain the original control name for the coverage map; no Python is invoked.
#[test]
#[ignore = "requires fresh Petri fixture"]
fn test_reflection_does_not_use_python_normalized_paths() {
    let (mut document, source) = fixture();
    let before = project(&document, &source).unwrap();
    assert!(before.contains("def body : Code"));
    tail_uses_first_flag(&mut document);
    let raw = serde_json::to_string(&document).unwrap();
    inspect(LlbcDocument::try_from(raw.as_str()).unwrap(), &source)
        .expect_err("flow checker rejects wrong tail flag");
    let projected = project(&document, &source).expect("projector does not call flow checker");
    assert_ne!(projected, before, "mutant actual instructions change");
}

#[test]
#[ignore = "requires fresh Petri fixture"]
fn test_source_statement_after_return_is_rejected() {
    let (mut document, source) = fixture();
    let b = body_mut(&mut document, CHOOSE);
    let returned = normal_statement_paths(b)
        .into_iter()
        .find_map(|path| {
            let statement = b.pointer(&path).unwrap();
            (statement["kind"] == "Return").then(|| statement.clone())
        })
        .expect("actual choice return");
    let path = unique_statement_path(b, |node| node == &returned);
    let (siblings, slot) = path.rsplit_once('/').unwrap();
    let slot = slot.parse::<usize>().unwrap();
    let siblings = b.pointer_mut(siblings).unwrap().as_array_mut().unwrap();
    assert_eq!(slot + 1, siblings.len(), "selected return is final sibling");
    let mut statement = references(&returned);
    statement["kind"] = json!({"StorageDead": 0});
    siblings.push(statement);
    let error = project(&document, &source).unwrap_err();
    assert!(
        error.detail().contains("statements after reflected return"),
        "{error}"
    );
}

#[test]
#[ignore = "requires fresh Petri fixture"]
fn test_reflection_excludes_nonowning_dereference_moves() {
    let (mut document, source) = fixture();
    let reference = statement_mut(body_mut(&mut document, SELECT), |node| {
        node["kind"]["Assign"][1].get("Ref").is_some()
    })
    .clone();
    let place = references(&reference["kind"]["Assign"][1]["Ref"]["place"]);
    assert_eq!(place["kind"]["Projection"][1], json!("Deref"));
    let pointee = references(&place["ty"]);
    let declaration = function_index(&document, SELECT);
    let locals = function_mut(&mut document, SELECT)["body"]["Structured"]["locals"]["locals"]
        .as_array_mut()
        .unwrap();
    let slot = locals.len() as u64;
    assert_eq!(locals.last().unwrap()["index"], json!(slot - 1));
    let mut local = references(&locals[0]);
    local["index"] = json!(slot);
    local["name"] = json!("nonowning_move_probe");
    locals.push(local);
    replace_type(
        &mut document,
        &format!("/translated/fun_decls/{declaration}/body/Structured/locals/locals/{slot}/ty"),
        pointee.clone(),
    );
    let next_id = statement_paths(&document)
        .into_iter()
        .map(|path| document.pointer(&path).unwrap()["id"].as_u64().unwrap())
        .max()
        .unwrap()
        .checked_add(1)
        .unwrap();
    let move_id = next_id.checked_add(1).unwrap();
    let mut live = references(&reference);
    live["id"] = json!(next_id);
    live["kind"] = json!({"StorageLive":slot});
    let mut illegal_move = references(&reference);
    illegal_move["id"] = json!(move_id);
    illegal_move["kind"] = json!({"Assign":[
        {"kind":{"Local":slot},"ty":pointee},
        {"Use":[{"Move":place},"Yes"]}
    ]});
    // Keep the real Ref and later calls intact. The fresh destination agrees
    // with the pointee type, so this tests the nonowning move boundary.
    insert_before_unique(
        body_mut(&mut document, SELECT),
        |node| node == &reference,
        vec![live, illegal_move],
    );
    assert_eq!(
        statement_mut(body_mut(&mut document, SELECT), |node| node == &reference),
        &reference,
        "original reference assignment is unchanged"
    );
    let error = project(&document, &source).unwrap_err();
    assert_eq!(error.reason(), super::Reason::Ownership, "{error}");
    assert_eq!(
        error.detail(),
        "reflected move through dereference",
        "{error}"
    );
    assert_eq!(error.function(), Some(SELECT), "{error}");
    assert_eq!(error.statement(), Some(move_id), "{error}");
}

#[test]
#[ignore = "requires fresh Petri fixture and explicit pinned Lean environment"]
fn test_choice_cannot_ignore_its_boolean() {
    let (mut document, source) = fixture();
    let mut destinations = 0;
    let mut changed = 0;
    statements_mut(body_mut(&mut document, CHOOSE), &mut |node| {
        if node["kind"]["Assign"][0]["kind"] == json!({"Local": 0}) {
            let field = &mut node["kind"]["Assign"][1]["Use"][0]["Copy"]["kind"]["Projection"][1]["Field"]
                [1];
            assert!(matches!(field.as_u64(), Some(0 | 1)));
            changed += usize::from(*field != json!(0));
            *field = json!(0);
            destinations += 1;
        }
    });
    assert_eq!((destinations, changed), (2, 1));
    admits(&document, &source);
    verify(
        &document,
        &source,
        "choose",
        "inputs [.input \"choice\", .input \"value\"]",
        "choicePaths",
        true,
    );
}

#[test]
#[ignore = "requires fresh Petri fixture and explicit pinned Lean environment"]
fn test_index_cannot_swap_its_constants() {
    let (mut document, source) = fixture();
    let mut changed = 0;
    statements_mut(body_mut(&mut document, INDEX), &mut |node| {
        if let Some(scalar) =
            node.pointer_mut("/kind/Assign/1/Use/0/Const/kind/Literal/Scalar/Unsigned")
        {
            assert_eq!(scalar[0], json!("Usize"));
            assert!(matches!(scalar[1].as_str(), Some("0" | "1")));
            scalar[1] = if scalar[1] == "0" {
                json!("1")
            } else {
                json!("0")
            };
            changed += 1;
        }
    });
    assert_eq!(changed, 2, "actual two index constants");
    admits(&document, &source);
    verify(
        &document,
        &source,
        "index",
        "inputs [.input \"retired\"]",
        "indexPaths",
        true,
    );
}

#[test]
#[ignore = "requires fresh Petri fixture and explicit pinned Lean environment"]
fn test_selected_application_cannot_be_discarded() {
    let (mut document, source) = fixture();
    let selected = statement_mut(body_mut(&mut document, SELECT), |node| {
        node["kind"]["Assign"][1]["Aggregate"][0]["Adt"][1] == json!(1)
    });
    assert_eq!(
        selected["kind"]["Assign"][1]["Aggregate"][1]
            .as_array()
            .unwrap()
            .len(),
        1
    );
    selected["kind"]["Assign"][1]["Aggregate"][0]["Adt"][1] = json!(0);
    selected["kind"]["Assign"][1]["Aggregate"][1] = json!([]);
    admits(&document, &source);
    verify(
        &document,
        &source,
        "select",
        "inputs [.reference (.input \"source\"), .input \"index\"]",
        "selectPaths",
        true,
    );
}

#[test]
#[ignore = "requires fresh Petri fixture and explicit pinned Lean environment"]
fn test_tail_flag_is_checked_without_the_python_normalizer() {
    let (mut document, source) = fixture();
    tail_uses_first_flag(&mut document);
    verify(&document, &source, "body", "initial", "bodyPaths", true);
}

#[test]
#[ignore = "requires fresh Petri fixture and explicit pinned Lean environment"]
fn test_dead_storage_is_rejected_in_kernel() {
    let (mut document, source) = fixture();
    let b = body_mut(&mut document, CHOOSE);
    let assignment = normal_statement_paths(b)
        .into_iter()
        .find_map(|path| {
            let node = b.pointer(&path).unwrap();
            node["kind"].get("Assign").is_some().then(|| node.clone())
        })
        .expect("actual choice assignment");
    let slot = assignment["kind"]["Assign"][0]["kind"]["Local"]
        .as_u64()
        .unwrap();
    let mut dead = references(&assignment);
    dead["kind"] = json!({"StorageDead": slot});
    insert_before_unique(b, |node| node == &assignment, vec![dead]);
    verify(
        &document,
        &source,
        "choose",
        "inputs [.input \"choice\", .input \"value\"]",
        "choicePaths",
        true,
    );
}

#[test]
#[ignore = "requires fresh Petri fixture and explicit pinned Lean environment"]
fn test_drop_requires_live_storage_in_kernel() {
    let (mut document, source) = fixture();
    let b = body_mut(&mut document, BODY);
    let dropped = normal_statement_paths(b)
        .into_iter()
        .find_map(|path| {
            let node = b.pointer(&path).unwrap();
            node["kind"].get("Drop").is_some().then(|| node.clone())
        })
        .expect("actual normal drop");
    let slot = dropped["kind"]["Drop"]["place"]["kind"]["Local"]
        .as_u64()
        .unwrap();
    let mut dead = references(&dropped);
    dead["kind"] = json!({"StorageDead": slot});
    insert_before_unique(b, |node| node == &dropped, vec![dead]);
    verify(&document, &source, "body", "initial", "bodyPaths", true);
}
