use super::*;
use crate::proof_tooling::{JsonProfile, decode_json};
use std::{
    fs,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::atomic::{AtomicUsize, Ordering},
    time::{Duration, Instant},
};

// The retained LLBC fixture names its original checkout. This mapping belongs
// only to that immutable fixture; fresh captures retain actual path admission.
const RECORDED_REPOSITORY: &str = "/Users/alp/minerva";

fn source_candidate(repo: &Path, source: &str, recorded: bool) -> Option<PathBuf> {
    if Path::new(source).is_absolute() {
        if recorded {
            Some(repo.join(Path::new(source).strip_prefix(RECORDED_REPOSITORY).ok()?))
        } else {
            Some(PathBuf::from(source))
        }
    } else if source == "root.rs" || source.starts_with("../") {
        Some(
            repo.join("proofs/MinervaExtract/intuitif-capture")
                .join(source),
        )
    } else {
        Some(repo.join(source))
    }
}

fn retained_source_path(repo: &Path, source: &str, recorded: bool) -> Option<(PathBuf, String)> {
    let resolved = source_candidate(repo, source, recorded)?
        .canonicalize()
        .ok()?;
    let relative = resolved.strip_prefix(repo).ok()?.to_str()?.to_owned();
    Some((resolved, relative))
}

struct Harness {
    repo: PathBuf,
    files: BTreeMap<String, Vec<u8>>,
    resolutions: BTreeMap<String, String>,
    contract: Value,
    inventory: Value,
    canonical_types: String,
    canonical_funs: String,
    document: Value,
    initial: Value,
    types: String,
    funs: String,
    external: bool,
}
fn read_json(path: &Path) -> Value {
    decode_json(&std::fs::read(path).unwrap(), JsonProfile::Intuitif).unwrap()
}
fn repository_root() -> PathBuf {
    std::env::var_os("MINERVA_PROOF_TOOLING_ROOT")
        .map(PathBuf::from)
        .unwrap_or_else(|| {
            Path::new(env!("CARGO_MANIFEST_DIR"))
                .parent()
                .unwrap()
                .to_owned()
        })
        .canonicalize()
        .unwrap()
}
impl Harness {
    fn load() -> Self {
        let repo = repository_root();
        let raw = std::env::var_os("MINERVA_INTUITIF_PREPARE_RAW").map(PathBuf::from);
        let capture = std::env::var_os("MINERVA_INTUITIF_PREPARE_CAPTURE").map(PathBuf::from);
        let inputs = std::env::var_os("MINERVA_INTUITIF_PREPARE_INPUTS").map(PathBuf::from);
        Self::from_paths(repo, raw, capture, inputs)
    }
    fn recorded_at(repo: &Path) -> Self {
        Self::from_paths(repo.canonicalize().unwrap(), None, None, None)
    }
    fn from_paths(
        repo: PathBuf,
        raw: Option<PathBuf>,
        capture: Option<PathBuf>,
        inputs: Option<PathBuf>,
    ) -> Self {
        assert!(
            raw.is_some() == capture.is_some() && raw.is_some() == inputs.is_some(),
            "supply raw/capture/inputs together"
        );
        let document = capture.as_ref().map(|p| read_json(p)).unwrap_or_else(|| {
            decode_json(
                include_bytes!("../fixtures/intuitif-capture.json"),
                JsonProfile::Intuitif,
            )
            .unwrap()
        });
        let mut files = BTreeMap::new();
        let mut resolutions = BTreeMap::new();
        for file in document["translated"]["files"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|v| !v.is_null())
        {
            let Some(source) = file["name"]["Local"].as_str() else {
                continue;
            };
            let Some((resolved, relative)) = retained_source_path(&repo, source, raw.is_none())
            else {
                continue;
            };
            files.insert(relative.clone(), std::fs::read(&resolved).unwrap());
            resolutions.insert(source.to_owned(), relative.clone());
            resolutions.insert(relative.clone(), relative.clone());
            resolutions.insert(resolved.to_str().unwrap().to_owned(), relative);
        }
        for name in [
            "Desc/Discriminant.lean",
            "Intuit/Types.lean",
            "Intuit/Funs.lean",
        ] {
            let relative = format!("proofs/MinervaExtract/{name}");
            files.insert(
                relative.clone(),
                std::fs::read(repo.join(&relative)).unwrap(),
            );
            resolutions.insert(relative.clone(), relative);
        }
        let initial = if let Some(path) = inputs {
            let value = read_json(&path);
            for relative in value["sha256"].as_object().unwrap().keys() {
                files.insert(
                    relative.clone(),
                    std::fs::read(repo.join(relative)).unwrap(),
                );
                resolutions.insert(relative.clone(), relative.clone());
            }
            value
        } else {
            freeze_inputs(&files)
        };
        let types = raw
            .as_ref()
            .map(|p| std::fs::read_to_string(p.join("Types.lean")).unwrap())
            .unwrap_or_else(|| include_str!("../fixtures/RawTypes.txt").to_owned());
        let funs = raw
            .as_ref()
            .map(|p| std::fs::read_to_string(p.join("Funs.lean")).unwrap())
            .unwrap_or_else(|| include_str!("../fixtures/RawFuns.txt").to_owned());
        Self {
            contract: read_json(&repo.join("proofs/MinervaExtract/intuitif-native/contract.json")),
            inventory: read_json(
                &repo.join("proofs/MinervaExtract/intuitif-capture/capture-inventory.json"),
            ),
            canonical_types: std::fs::read_to_string(
                repo.join("proofs/MinervaExtract/Intuit/Types.lean"),
            )
            .unwrap(),
            canonical_funs: std::fs::read_to_string(
                repo.join("proofs/MinervaExtract/Intuit/Funs.lean"),
            )
            .unwrap(),
            repo,
            files,
            resolutions,
            document,
            initial,
            types,
            funs,
            external: raw.is_some(),
        }
    }
    fn inputs(&self) -> PreparationInputs<'_> {
        PreparationInputs {
            repository_root: self.repo.to_str().unwrap(),
            source_files: &self.files,
            source_resolutions: &self.resolutions,
            contract: &self.contract,
            inventory: &self.inventory,
            canonical_types: &self.canonical_types,
            canonical_functions: &self.canonical_funs,
        }
    }
    fn current(&self) -> BTreeMap<String, String> {
        prepare(
            &self.types,
            &self.funs,
            &self.document,
            &self.initial,
            &self.inputs(),
        )
        .unwrap()
    }
    fn transform(&self, types: &str, funs: &str, initial: &Value) -> Result<Transformation> {
        super::transform(types, funs, initial, &self.inputs())
    }
}
fn changed(text: &str, before: &str, after: &str) -> String {
    assert!(
        text.contains(before),
        "missing actual mutation anchor {before}"
    );
    text.replacen(before, after, 1)
}
fn refused<T>(result: Result<T>, pattern: &str) {
    let Err(error) = result else {
        panic!("accepted mutation expected {pattern}");
    };
    assert!(
        Regex::new(pattern).unwrap().is_match(&error.detail),
        "{error}, expected {pattern}"
    );
}
fn empty_namespace(source: &str, namespace: &str, separator: &str) -> String {
    let marker = format!("namespace {namespace}\n");
    let (prelude, _) = source.split_once(&marker).unwrap();
    format!("{prelude}{marker}{separator}end {namespace}\n")
}
fn namespace_refused(result: Result<BTreeMap<String, String>>) {
    let Err(error) = result else {
        panic!("accepted an empty generated namespace");
    };
    assert_eq!(error.code, ErrorCode::Preparation, "{error}");
    assert_eq!(error.path, "preparation", "{error}");
}
fn declaration<'a>(document: &'a mut Value, label: &str) -> &'a mut Value {
    document["translated"]["fun_decls"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|d| !d.is_null() && name(&d["item_meta"]) == label)
        .unwrap()
}

struct RelocatedRepository(PathBuf);
impl RelocatedRepository {
    fn copy(harness: &Harness) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let directory = std::env::temp_dir().canonicalize().unwrap().join(format!(
            "minerva-preparation-fixture-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::SeqCst)
        ));
        fs::create_dir(&directory).unwrap();
        let result = Self(directory);
        fs::create_dir(result.repo()).unwrap();
        for (relative, bytes) in &harness.files {
            result.write(relative, bytes);
        }
        for relative in [
            "proofs/MinervaExtract/intuitif-native/contract.json",
            "proofs/MinervaExtract/intuitif-capture/capture-inventory.json",
        ] {
            result.write(relative, &fs::read(harness.repo.join(relative)).unwrap());
        }
        result
    }
    fn repo(&self) -> PathBuf {
        self.0.join("repo")
    }
    fn write(&self, relative: &str, bytes: &[u8]) {
        let path = self.repo().join(relative);
        fs::create_dir_all(path.parent().unwrap()).unwrap();
        fs::write(path, bytes).unwrap();
    }
}
impl Drop for RelocatedRepository {
    fn drop(&mut self) {
        if std::thread::panicking() {
            eprintln!("retained preparation fixture {}", self.0.display());
        } else {
            fs::remove_dir_all(&self.0).unwrap();
        }
    }
}

fn assert_recorded_output_parity(harness: &Harness) {
    let provenance = decode_json(
        include_bytes!("../fixtures/actual-capture-provenance.json"),
        JsonProfile::Intuitif,
    )
    .unwrap();
    assert_eq!(
        sha256(include_bytes!("../fixtures/intuitif-capture.json")),
        provenance["fixtureSha256"].as_str().unwrap()
    );
    let artifacts = harness.current();
    for name in [
        "Types.lean",
        "Funs.lean",
        "Shared.lean",
        "RawTypes.txt",
        "RawFuns.txt",
    ] {
        assert_eq!(
            sha256(artifacts[name].as_bytes()),
            provenance["outputs"][name].as_str().unwrap(),
            "relocated pinned {name} parity"
        );
    }
}

#[test]
fn recorded_fixture_relocates_with_exact_outputs_from_filesystem_cwd() {
    const CHILD_ROOT: &str = "MINERVA_PREPARATION_FIXTURE_CHILD_ROOT";
    if let Some(root) = std::env::var_os(CHILD_ROOT) {
        assert_eq!(std::env::current_dir().unwrap(), Path::new("/"));
        let harness = Harness::recorded_at(Path::new(&root));
        assert_ne!(harness.repo, Path::new(RECORDED_REPOSITORY));
        assert_recorded_output_parity(&harness);
        println!("PASS relocated retained fixture and all five original output hashes");
        return;
    }
    let fixture = RelocatedRepository::copy(&Harness::recorded_at(&repository_root()));
    let stdout = fixture.0.join("child.stdout");
    let stderr = fixture.0.join("child.stderr");
    let mut child = Command::new(std::env::current_exe().unwrap())
        .args([
            "--exact",
            "intuitif::preparation::tests::recorded_fixture_relocates_with_exact_outputs_from_filesystem_cwd",
            "--nocapture",
        ])
        .current_dir("/")
        .env(CHILD_ROOT, fixture.repo())
        .stdout(Stdio::from(fs::File::create(&stdout).unwrap()))
        .stderr(Stdio::from(fs::File::create(&stderr).unwrap()))
        .spawn()
        .unwrap();
    let deadline = Instant::now() + Duration::from_secs(120);
    let status = loop {
        if let Some(status) = child.try_wait().unwrap() {
            break status;
        }
        if Instant::now() >= deadline {
            child.kill().unwrap();
            child.wait().unwrap();
            panic!("relocated preparation child exceeded its deadline");
        }
        std::thread::sleep(Duration::from_millis(10));
    };
    assert!(fs::metadata(&stdout).unwrap().len() <= 1024 * 1024);
    assert!(fs::metadata(&stderr).unwrap().len() <= 1024 * 1024);
    let output = fs::read_to_string(stdout).unwrap();
    assert!(status.success(), "{}", fs::read_to_string(stderr).unwrap());
    assert!(output.contains("running 1 test"));
    assert!(output.contains("PASS relocated retained fixture and all five original output hashes"));
}

#[test]
fn recorded_fixture_rebases_only_declared_contacts_and_keeps_snapshot_refusals() {
    let original = Harness::recorded_at(&repository_root());
    let fixture = RelocatedRepository::copy(&original);
    let harness = Harness::recorded_at(&fixture.repo());
    let source = "/Users/alp/minerva/intuit/src/frontier.rs";
    let relative = "intuit/src/frontier.rs";
    assert_eq!(harness.resolutions[source], relative);
    assert_eq!(harness.files[relative], original.files[relative]);
    assert_eq!(
        retained_source_path(&harness.repo, source, true).unwrap().0,
        fixture.repo().join(relative)
    );
    assert!(retained_source_path(&harness.repo, source, false).is_none());
    let current = fixture.repo().join(relative);
    assert_eq!(
        retained_source_path(&harness.repo, current.to_str().unwrap(), false)
            .unwrap()
            .0,
        current
    );
    assert_eq!(
        source_candidate(Path::new("/"), source, true).unwrap(),
        Path::new("/intuit/src/frontier.rs")
    );
    for unknown in [
        "/Users/alp/minerva-other/intuit/src/frontier.rs",
        "/foreign/intuit/src/frontier.rs",
    ] {
        assert!(source_candidate(&harness.repo, unknown, true).is_none());
        let mut document = harness.document.clone();
        let file = document["translated"]["files"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|file| file["name"]["Local"] == source)
            .unwrap();
        file["name"]["Local"] = json!(unknown);
        refused(
            check_capture(&document, &harness.initial, &harness.inputs()),
            "source outside snapshot",
        );
    }
    let outside = fixture.0.join("outside.rs");
    fs::write(&outside, "outside retained root").unwrap();
    assert!(
        retained_source_path(&harness.repo, "/Users/alp/minerva/../outside.rs", true,).is_none()
    );
    std::os::unix::fs::symlink(&outside, fixture.repo().join("escaped.rs")).unwrap();
    assert!(retained_source_path(&harness.repo, "/Users/alp/minerva/escaped.rs", true).is_none());
    fixture.write("not-in-snapshot.rs", b"present but not frozen");
    refused(
        source_path(
            fixture.repo().join("not-in-snapshot.rs").to_str().unwrap(),
            &harness.inputs(),
        ),
        "source outside snapshot",
    );
    let mut missing = harness.files.clone();
    missing.remove(relative).unwrap();
    let mut inputs = harness.inputs();
    inputs.source_files = &missing;
    refused(source_path(source, &inputs), "source outside snapshot");
}

#[test]
fn lexical_profile_freezes_reference_unicode_and_ecmascript_whitespace() {
    let data: Value = serde_json::from_str(include_str!("../unicode-letter-number.json")).unwrap();
    assert_eq!(data["unicodeVersion"], "15.0");
    assert_eq!(data["referenceRuntime"], "v20.10.0");
    let intervals = data["ranges"].as_array().unwrap();
    assert_eq!(intervals.len(), 747);
    let mut previous = None;
    for interval in intervals {
        let first = interval[0].as_u64().unwrap() as u32;
        let last = interval[1].as_u64().unwrap() as u32;
        assert!(first <= last && last <= 0x10ffff);
        assert!(previous.is_none_or(|end| end + 1 < first));
        previous = Some(last);
        for point in [first, last] {
            assert!(super::letter_or_number(char::from_u32(point).unwrap()));
        }
        for point in [first.checked_sub(1), last.checked_add(1)]
            .into_iter()
            .flatten()
        {
            if let Some(c) = char::from_u32(point) {
                assert!(!super::letter_or_number(c));
            }
        }
    }
    assert!(!super::letter_or_number('\u{1c89}'));
    assert!(super::js_whitespace('\u{feff}'));
    assert!(!super::js_whitespace('\u{85}'));
    assert_eq!(
        super::tokens("a\u{feff}b a\u{85}b", ""),
        ["a", "b", "a", "\u{85}", "b"]
    );
    assert_eq!(
        super::tokens("intuit.aé ββ \"intuit.aé\"", "intuit."),
        ["aé", "β", "β", "\"intuit.aé\""]
    );
    assert_eq!(
        super::normalized_whitespace("\u{feff}a\u{feff}b\u{85}c\u{feff}"),
        "a b\u{85}c"
    );
    assert_eq!(
        super::tokens("\"a\\\nb\"", ""),
        ["\"", "a", "\\", "b", "\""]
    );
}

#[test]
fn preparation_multiline_guards_and_census_use_ecmascript_line_starts_without_rewriting_source() {
    let h = Harness::load();
    for separator in ["\r", "\u{2028}", "\u{2029}"] {
        let proof = changed(
            &h.funs,
            "namespace intuitif_capture\n",
            &format!("namespace intuitif_capture\n{separator}#check True\n"),
        );
        refused(h.transform(&h.types, &proof, &h.initial), "proof command");
        let declaration = changed(
            &h.funs,
            "end intuitif_capture\n",
            &format!("{separator}def hidden := 0\nend intuitif_capture\n"),
        );
        refused(h.transform(&h.types, &declaration, &h.initial), "inventory");
        let docs = h.funs.replace("\n/-- ", &format!("{separator}/-- "));
        assert_ne!(docs, h.funs);
        let result = h.transform(&h.types, &docs, &h.initial).unwrap();
        assert_eq!(
            result.artifacts["RawFuns.txt"],
            super::normalized(&docs, h.repo.to_str().unwrap())
        );
    }
}

#[test]
fn empty_generated_namespace_in_selected_types_is_refused() {
    let h = Harness::load();
    for separator in ["", "\n"] {
        let types = empty_namespace(&h.types, "intuitif_capture", separator);
        namespace_refused(prepare(
            &types,
            &h.funs,
            &h.document,
            &h.initial,
            &h.inputs(),
        ));
    }
}

#[test]
fn empty_generated_namespace_in_selected_functions_is_refused() {
    let h = Harness::load();
    for separator in ["", "\n"] {
        let funs = empty_namespace(&h.funs, "intuitif_capture", separator);
        namespace_refused(prepare(
            &h.types,
            &funs,
            &h.document,
            &h.initial,
            &h.inputs(),
        ));
    }
}

#[test]
fn empty_generated_namespace_in_provider_types_is_refused() {
    let h = Harness::load();
    for separator in ["", "\n"] {
        let provider = empty_namespace(&h.canonical_types, "intuit", separator);
        let mut files = h.files.clone();
        files.insert(
            "proofs/MinervaExtract/Intuit/Types.lean".to_owned(),
            provider.as_bytes().to_vec(),
        );
        let initial = freeze_inputs(&files);
        let inputs = PreparationInputs {
            source_files: &files,
            canonical_types: &provider,
            ..h.inputs()
        };
        namespace_refused(prepare(&h.types, &h.funs, &h.document, &initial, &inputs));
    }
}

#[test]
fn empty_generated_namespace_in_provider_functions_is_refused() {
    let h = Harness::load();
    for separator in ["", "\n"] {
        let provider = empty_namespace(&h.canonical_funs, "intuit", separator);
        let mut files = h.files.clone();
        files.insert(
            "proofs/MinervaExtract/Intuit/Funs.lean".to_owned(),
            provider.as_bytes().to_vec(),
        );
        let initial = freeze_inputs(&files);
        let inputs = PreparationInputs {
            source_files: &files,
            canonical_functions: &provider,
            ..h.inputs()
        };
        namespace_refused(prepare(&h.types, &h.funs, &h.document, &initial, &inputs));
    }
}

#[test]
fn all_37_named_preparation_controls_and_actual_five_output_parity() {
    let h = Harness::load();
    let baseline = h.current();
    let inventory: Value = serde_json::from_str(&baseline["inventory.json"]).unwrap();
    let attribute = "@[discriminant isize, rust_type \"intuitif::error::SelectionError\"]";
    let cases = [
        "test_concrete_calls_reuse_one_canonical_carrier_family",
        "test_shared_carrier_layout_drift_refuses",
        "test_only_enrolled_enum_instances_are_qualified",
        "test_missing_discriminant_rewrite_refuses",
        "test_unsupported_discriminant_scalar_refuses",
        "test_unsupported_discriminant_values_refuse",
        "test_extra_discriminant_rewrite_refuses",
        "test_prequalified_raw_discriminant_refuses",
        "test_discriminant_attribute_whitespace_drift_refuses",
        "test_non_enum_discriminant_target_refuses",
        "test_missing_discriminant_provider_fingerprint_refuses",
        "test_changed_discriminant_provider_fingerprint_refuses",
        "test_shared_checker_body_drift_refuses",
        "test_canonical_checker_body_drift_refuses",
        "test_provider_origin_drift_refuses",
        "test_source_location_drift_refuses",
        "test_source_span_drift_refuses",
        "test_missing_explicit_identity_refuses",
        "test_pattern_drift_refuses",
        "test_extra_or_duplicate_generated_declaration_refuses",
        "test_hidden_proof_command_refuses",
        "test_hidden_namespace_refuses",
        "test_hidden_prelude_command_refuses",
        "test_hidden_theorem_refuses",
        "test_empty_capture_refuses",
        "test_wrong_root_crate_refuses",
        "test_opaque_checker_refuses",
        "test_missing_checker_body_refuses",
        "test_opaque_continuation_preparation_refuses",
        "test_missing_selected_observation_body_refuses",
        "test_continuation_source_is_bound_to_initial_capture",
        "test_missing_public_wrapper_refuses",
        "test_recorded_row_operations_require_actual_transparent_bodies",
        "test_recorded_row_sources_and_runtime_calls_are_bound",
        "test_missing_recorded_row_wrapper_refuses",
        "test_captured_local_source_bytes_refuse_drift",
        "test_initial_manifest_binds_provider_digest",
    ];
    assert_eq!(cases.len(), 37);
    for (index, case) in cases.iter().enumerate() {
        match index {
            0=>{
                assert_eq!(baseline.keys().map(String::as_str).collect::<Vec<_>>(),["Funs.lean","RawFuns.txt","RawTypes.txt","Shared.lean","Types.lean","inventory.json"]);
                assert!(baseline["Types.lean"].contains("import Intuit.Types") && !baseline["Types.lean"].contains("structure intuit.frontier.FrontierQuery") && !baseline["Types.lean"].contains("structure intuit.frontier.FrontierWitness"));
                assert!(baseline["Funs.lean"].contains("import Intuit.Funs") && !baseline["Funs.lean"].contains("def intuit.frontier.FrontierQuery.check"));
                assert!(baseline["Shared.lean"].contains("_root_.intuit.frontier.FrontierQuery.check"));
                for call in ["runtime.Owner.observe","continuation.Continuation.prepare","continuation.Prepared.step","continuation.Pending.observe","recorded_rows_runtime.Source.new","recorded_rows_runtime.Owner.inspect","recorded_rows.Continuation.prepare","recorded_rows.Prepared.step","recorded_rows.Pending.observe"] {assert!(baseline["Funs.lean"].contains(call),"{call}");}
                assert!(!inventory["checked_provider_declarations"].as_array().unwrap().is_empty() && !inventory["concrete_source_contacts"].as_array().unwrap().is_empty());
                for contact in inventory["checked_provider_declarations"].as_array().unwrap() {assert_eq!(contact["source_sha256"],h.initial["sha256"][contact["source"].as_str().unwrap()]);}
            }
            1=>refused(h.transform(&changed(&h.types,"  worlds : Std.Usize","  worlds : Bool"),&h.funs,&h.initial),"layout or body"),
            2=>{
                assert_eq!(inventory["qualified_discriminants"].as_array().unwrap().iter().map(|d|d["captured"].clone()).collect::<Vec<_>>(),h.contract["qualifiedDiscriminants"].as_array().unwrap().clone());
                assert_eq!(inventory["qualified_discriminants"].as_array().unwrap().len(),25);
                assert_eq!(baseline["Types.lean"].matches("@[desc_discriminant isize").count(),25);
                assert!(!baseline["Types.lean"].contains("@[discriminant ") && baseline["Types.lean"].contains("import Desc.Discriminant\n"));
                for d in inventory["qualified_discriminants"].as_array().unwrap() {let name=d["captured"].as_str().unwrap();assert_eq!(d["reader"],format!("intuitif_capture.{name}.read_discriminant"));assert_eq!(d["instance"],format!("intuitif_capture.{name}.instDiscriminantIsize"));}
                let provider=&inventory["qualified_discriminant_provider"];assert_eq!(provider["source_sha256"],h.initial["sha256"][provider["source"].as_str().unwrap()]);
            }
            3=>refused(h.transform(&changed(&h.types,attribute,"@[rust_type \"intuitif::error::SelectionError\"]"),&h.funs,&h.initial),"target inventory"),
            4=>refused(h.transform(&changed(&h.types,attribute,"@[discriminant u8, rust_type \"intuitif::error::SelectionError\"]"),&h.funs,&h.initial),"unsupported qualified"),
            5=>refused(h.transform(&changed(&h.types,attribute,"@[discriminant isize [3, 7], rust_type \"intuitif::error::SelectionError\"]"),&h.funs,&h.initial),"unsupported generated attribute"),
            6=>refused(h.transform(&changed(&h.types,"@[rust_type \"intuitif::catalog::Probe\"]","@[discriminant isize, rust_type \"intuitif::catalog::Probe\"]"),&h.funs,&h.initial),"target inventory"),
            7=>refused(h.transform(&changed(&h.types,attribute,"@[desc_discriminant isize, rust_type \"intuitif::error::SelectionError\"]"),&h.funs,&h.initial),"unsupported qualified"),
            8=>for spelling in ["discriminant  isize","discriminant\tisize"," discriminant isize"] {refused(h.transform(&changed(&h.types,attribute,&format!("@[{spelling}, rust_type \"intuitif::error::SelectionError\"]")),&h.funs,&h.initial),"attribute spelling");},
            9=>refused(h.transform(&changed(&h.types,"inductive intuitif.error.SelectionError where","structure intuitif.error.SelectionError where"),&h.funs,&h.initial),"unsupported qualified"),
            10|11=>{let mut initial=h.initial.clone();if index == 10 {initial["sha256"].as_object_mut().unwrap().remove("proofs/MinervaExtract/Desc/Discriminant.lean");}else{initial["sha256"]["proofs/MinervaExtract/Desc/Discriminant.lean"]=json!("0".repeat(64));}refused(h.transform(&h.types,&h.funs,&initial),"provider differs from initial manifest");}
            12=>refused(h.transform(&h.types,&changed(&h.funs,"if source >= self.query.model.frame.worlds","if source > self.query.model.frame.worlds"),&h.initial),"layout or body"),
            13=>{let provider=changed(&h.canonical_funs,"if source >= self.query.model.frame.worlds","if source > self.query.model.frame.worlds");let mut inputs=h.inputs();inputs.canonical_functions=&provider;refused(super::transform(&h.types,&h.funs,&h.initial,&inputs),"layout or body");}
            14=>refused(h.transform(&changed(&h.types,"/-- [intuit::frame::Frame]","/-- [intuit::frame::Other]"),&h.funs,&h.initial),"source-item identity"),
            15=>refused(h.transform(&changed(&h.types,"intuit/src/frame.rs'","intuit/src/query.rs'"),&h.funs,&h.initial),"source-item identity"),
            16=>refused(h.transform(&changed(&h.types,"lines 7:0-7:","lines 8:0-7:"),&h.funs,&h.initial),"source-item start"),
            17=>refused(h.transform(&changed(&h.types,"@[rust_type \"intuit::frame::Frame\"]\n",""),&h.funs,&h.initial),"explicit Intuit Rust identity"),
            18=>refused(h.transform(&changed(&h.types,"Name pattern: [intuit::frame::Frame]","Name pattern: [intuit::frame::Other]"),&h.funs,&h.initial),"identity attribute"),
            19=>for added in ["def hidden := 0","def step := 0"] {refused(h.transform(&h.types,&changed(&h.funs,"end intuitif_capture\n",&format!("{added}\nend intuitif_capture\n")),&h.initial),"inventory|duplicate");},
            20=>refused(h.transform(&h.types,&changed(&h.funs,"namespace intuitif_capture\n","namespace intuitif_capture\naxiom hidden : False\n"),&h.initial),"proof command"),
            21=>refused(h.transform(&h.types,&changed(&h.funs,"namespace intuitif_capture\n","namespace intuitif_capture\nnamespace Hidden\n"),&h.initial),"command"),
            22=>refused(h.transform(&h.types,&changed(&h.funs,"import Aeneas\n","import Aeneas\naxiom hidden : False\n"),&h.initial),"prelude"),
            23=>refused(h.transform(&h.types,&changed(&h.funs,"end intuitif_capture\n","theorem hidden : True := by trivial\nend intuitif_capture\n"),&h.initial),"command"),
            24..=29=>{
                let mut doc=h.document.clone();let pattern=match index {24=>{doc["translated"]["ordered_decls"]=json!([]);"empty selected"},25=>{doc["translated"]["crate_name"]=json!("shadow_caller");"wrong or empty"},26=>{declaration(&mut doc,"intuit::frontier::{impl}::check")["item_meta"]["opacity"]=json!("Opaque");"opaque selected"},27=>{declaration(&mut doc,"intuit::frontier::{impl}::check")["body"]=json!("Opaque");"missing concrete"},28=>{declaration(&mut doc,"intuitif_capture::continuation::{impl}::prepare")["item_meta"]["opacity"]=json!("Opaque");"opaque selected"},_=>{declaration(&mut doc,"intuitif_capture::continuation::{impl}::observe")["body"]=json!("Opaque");"missing concrete"}};
                refused(prepare(&h.types,&h.funs,&doc,&h.initial,&h.inputs()),pattern);
            }
            30=>{let source="intuitif/examples/support/continuation.rs";assert_eq!(inventory["input_sha256"][source],h.initial["sha256"][source]);for method in ["prepare","observe"] {assert!(inventory["concrete_source_contacts"].as_array().unwrap().iter().any(|c|c["source"] == source && c["name"].as_str().unwrap().ends_with(&format!("::{{impl}}::{method}"))));}}
            31|34=>{
                for root in if index == 31 {vec!["step"]}else{vec!["rows_source","rows_owner_inspect","rows_prepare","rows_observe"]} {
                    let mut doc=h.document.clone();doc["translated"]["fun_decls"].as_array_mut().unwrap().retain(|d|d.is_null() || name(&d["item_meta"]) != format!("intuitif_capture::{root}"));refused(prepare(&h.types,&h.funs,&doc,&h.initial,&h.inputs()),"inventory differs");
                }
            }
            32=>for (module,method) in [("recorded_rows_runtime","inspect"),("recorded_rows","prepare"),("recorded_rows","step"),("recorded_rows","observe")] {let mut doc=h.document.clone();declaration(&mut doc,&format!("intuitif_capture::{module}::{{impl}}::{method}"))["body"]=json!("Opaque");refused(prepare(&h.types,&h.funs,&doc,&h.initial,&h.inputs()),"missing concrete");},
            33=>for module in ["recorded_rows_runtime","recorded_rows"] {let source=format!("intuitif/examples/support/{module}.rs");assert_eq!(inventory["input_sha256"][&source],h.initial["sha256"][&source]);assert!(inventory["concrete_source_contacts"].as_array().unwrap().iter().any(|c|c["source"] == source));let mut initial=h.initial.clone();initial["sha256"].as_object_mut().unwrap().remove(&source);refused(prepare(&h.types,&h.funs,&h.document,&initial,&h.inputs()),"absent from initial manifest");},
            35=>{let mut doc=h.document.clone();let root=doc["translated"]["files"].as_array_mut().unwrap().iter_mut().find(|f|f["name"] == json!({"Local":"root.rs"})).unwrap();root["contents"]=json!(format!("{}\n// mutation\n",root["contents"].as_str().unwrap()));refused(prepare(&h.types,&h.funs,&doc,&h.initial,&h.inputs()),"contents differ");}
            36=>{
                let mut initial=h.initial.clone();for (key,hash) in initial["sha256"].as_object_mut().unwrap() {if key.starts_with("intuit/src/") {*hash=json!("0".repeat(64));}}
                let result=prepare(&h.types,&h.funs,&h.document,&initial,&h.inputs()).unwrap();let result:Value=serde_json::from_str(&result["inventory.json"]).unwrap();let hashes=result["checked_provider_declarations"].as_array().unwrap().iter().map(|c|c["source_sha256"].as_str().unwrap()).collect::<std::collections::BTreeSet<_>>();assert_eq!(hashes,std::collections::BTreeSet::from(["0".repeat(64).as_str()]));
            }
            _=>unreachable!(),
        }
        println!("PASS {case}");
    }
    let five = [
        "Types.lean",
        "Funs.lean",
        "Shared.lean",
        "RawTypes.txt",
        "RawFuns.txt",
    ];
    if !h.external {
        let provenance = decode_json(
            include_bytes!("../fixtures/actual-capture-provenance.json"),
            JsonProfile::Intuitif,
        )
        .unwrap();
        for name in five {
            assert_eq!(
                sha256(baseline[name].as_bytes()),
                provenance["outputs"][name].as_str().unwrap(),
                "actual pinned {name} parity"
            );
        }
    }
    let golden = std::env::var("MINERVA_INTUITIF_PREPARE_GOLDEN").is_ok_and(|v| v == "1");
    if golden {
        for name in five {
            assert_eq!(
                baseline[name].as_bytes(),
                std::fs::read(h.repo.join("proofs/MinervaExtract/Intuitif").join(name)).unwrap(),
                "{name} byte parity"
            );
        }
    }
    if let Some(path) = std::env::var_os("INTUITIF_PREPARATION_TEST_RECEIPT") {
        let mut golden_status =
            json!({"requested":golden,"status":if golden {"pass"}else{"not-requested"}});
        let hashes = five
            .iter()
            .map(|name| (name.to_string(), json!(sha256(baseline[*name].as_bytes()))))
            .collect::<serde_json::Map<_, _>>();
        if golden {
            golden_status["referenceKind"] = json!("current-on-disk");
            golden_status["referenceDirectory"] =
                json!(h.repo.join("proofs/MinervaExtract/Intuitif"));
            golden_status["referenceSha256"] = json!(hashes);
        }
        let mut report = json!({"schema":1,"scope":format!("Current{}-root source preparation and exact legacy37-case mapping; native Rust implementation",h.contract["roots"].as_array().unwrap().len()),"cases":cases.iter().map(|name|json!({"legacyName":format!("CaptureBoundary.{name}"),"nodeName":name,"result":"pass"})).collect::<Vec<_>>(),"golden":golden_status,"inventorySchema":inventory["schema"],"roots":h.contract["roots"].as_array().unwrap().len(),"qualifiedDiscriminants":h.contract["qualifiedDiscriminants"].as_array().unwrap().len()});
        if golden {
            report["goldenArtifactSha256"] = json!(hashes);
        }
        let mut bytes = encode_json(&report, JsonFormat::InsertionPretty, MAX_BYTES).unwrap();
        bytes.push(b'\n');
        std::fs::write(path, bytes).unwrap();
    }
    println!(
        "TOTAL 37 preparation PASS; golden {}",
        if golden { "pass" } else { "not-requested" }
    );
}
