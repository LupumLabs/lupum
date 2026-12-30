//! Runs the script that holds every language to the same steps and frames. After a
//! deliberate change of format:
//!
//! ```sh
//! REWRITE_FRAMES=1 cargo test --all-features --test conformance
//! ```
//!
//! That writes `frames.json`, and only if every expectation in `conformance.json`
//! still holds. Expectations are edited by hand.
//!
//! The name of a scenario starts with its group, and its steps make owners of the one
//! type that `groups` gives it. A build without that type passes over the scenario.

mod collections;
#[cfg(all(unix, feature = "std"))]
mod durable;
mod frames;
mod refusals;

use std::collections::BTreeMap;
use std::fmt::Debug;
use std::io::ErrorKind;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::path::PathBuf;
use std::sync::atomic::{AtomicU32, Ordering};
use std::{env, fs};

use collections::{map, register, set};
use refusals::Refusal;
use rhapsode::text::{Change, Claim, DocumentId, Snapshot, TextLimits};
use rhapsode::{Header, MultiValueRegister, ObservedMap, ObservedSet, Text, Writer, peek};
use serde_json::{Value, json};

const SCRIPT: &str = include_str!("../fixtures/conformance.json");
const FRAMES: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixtures/frames.json");

type Frames = BTreeMap<String, Vec<u8>>;
/// The frames of every scenario, as `frames.json` holds them.
type Hex = BTreeMap<String, BTreeMap<String, String>>;
/// The value that a step showed, or null, and the frame that it made, if any.
type Shown = (Value, Option<Vec<u8>>);
type Seen = Result<Shown, Refusal>;
/// A snapshot, a claim and what else a replica has. Only a closed writer shows nothing.
type Held = [Option<Shown>; 3];

enum Replica {
    Text(Box<Text>, TextLimits),
    #[cfg(all(unix, feature = "std"))]
    Durable(durable::Owner, TextLimits),
    Register(MultiValueRegister<Vec<u8>>),
    Set(ObservedSet<Vec<u8>>),
    Map(ObservedMap<Vec<u8>, Vec<u8>>),
}

/// What one scenario has made so far.
struct Stage<'a> {
    #[cfg_attr(not(all(unix, feature = "std")), expect(dead_code))]
    defaults: &'a Value,
    /// What earlier scenarios made.
    lent: &'a Hex,
    directory: PathBuf,
    replicas: BTreeMap<&'a str, Replica>,
    frames: Frames,
}

/// A step did not show what it states. Anything else that goes wrong panics, so that
/// no planted mistake can hide it.
struct Mismatch(String);

fn agree<T: PartialEq + Debug>(shown: T, stated: T) -> Result<(), Mismatch> {
    if shown == stated {
        return Ok(());
    }
    Err(Mismatch(format!("{shown:?}, not {stated:?}")))
}

fn plain(value: impl Into<Value>) -> Seen {
    Ok((value.into(), None))
}

fn framed(value: impl Into<Value>, frame: Vec<u8>) -> Seen {
    Ok((value.into(), Some(frame)))
}

/// JavaScript reads integers above 2^53 - 1 inexactly, so those are hexadecimal.
fn wide(number: impl Into<u128>) -> Value {
    match number.into() {
        exact @ 0..0x20_0000_0000_0000 => json!(exact as u64),
        number => json!(format!("{number:#x}")),
    }
}

fn small<T: TryFrom<u128, Error: Debug>>(value: &Value) -> T {
    let number = match value.as_str().and_then(|digits| digits.strip_prefix("0x")) {
        Some(digits) => u128::from_str_radix(digits, 16).unwrap(),
        None => value.as_u64().unwrap().into(),
    };
    T::try_from(number).unwrap()
}

fn string(value: &Value) -> &str {
    value.as_str().unwrap()
}

impl<'a> Stage<'a> {
    fn new(defaults: &'a Value, lent: &'a Hex) -> Self {
        static NEXT: AtomicU32 = AtomicU32::new(0);
        let next = NEXT.fetch_add(1, Ordering::Relaxed);
        let directory = format!("rhapsode-conformance-{}-{next}", std::process::id());
        let directory = std::env::temp_dir().join(directory);
        fs::create_dir(&directory).unwrap();
        Self {
            defaults,
            lent,
            directory,
            replicas: BTreeMap::new(),
            frames: Frames::new(),
        }
    }

    /// Runs a step, which must show what it states: no more, no less.
    fn check(&mut self, step: &'a Value) -> Result<(), Mismatch> {
        for key in step.as_object().unwrap().keys() {
            let known = ["on", "do", "args", "with", "is", "frame", "refused"];
            if !known.contains(&key.as_str()) {
                return Err(Mismatch(format!("unknown key {key}")));
            }
        }
        let before = (!step["refused"].is_null()).then(|| self.state());
        let (is, frame, refused) = match self.step(step) {
            Ok((is, frame)) => (is, frame, Value::Null),
            Err(Refusal(refused)) => (Value::Null, None, refused),
        };
        agree((&is, &refused), (&step["is"], &step["refused"]))?;
        agree(frame.is_some(), step["frame"].is_string())?;
        if let Some(frame) = frame {
            // A name used twice says that the bytes are the same.
            let name = string(&step["frame"]).to_owned();
            let first = self.frames.entry(name).or_insert_with(|| frame.clone());
            agree(&frame, first)?;
        }
        if before.is_some_and(|before| before != self.state()) {
            return Err(Mismatch("a refusal changed something".to_owned()));
        }
        Ok(())
    }

    /// What a refusal must leave alone, here and on disk.
    fn state(&mut self) -> (Vec<Held>, BTreeMap<PathBuf, Vec<u8>>) {
        let replicas = self.replicas.values_mut().map(Replica::state).collect();
        let stores = fs::read_dir(&self.directory).unwrap();
        let stores = stores.map(|store| store.unwrap().path().join("checkpoint"));
        let stores = stores.filter_map(|path| match fs::read(&path) {
            Err(error) if error.kind() == ErrorKind::NotFound => None,
            bytes => Some((path, bytes.unwrap())),
        });
        (replicas, stores.collect())
    }

    fn step(&mut self, step: &'a Value) -> Seen {
        let (method, with) = (string(&step["do"]), &step["with"]);
        check_options(with);
        let args = step["args"].as_array().map_or(&[][..], Vec::as_slice);
        let made = match (method, args) {
            ("new", [kind, id, station]) => match string(kind) {
                "Text" => {
                    let (writer, limits) =
                        (Writer::assume_exclusive(small(station)), retained(with));
                    let text = Text::new(DocumentId(small(id)), writer, limits);
                    Replica::Text(Box::new(text), limits)
                }
                "MultiValueRegister" => Replica::Register(register::new(id, small(station), with)),
                "ObservedSet" => Replica::Set(set::new(id, small(station), with)),
                "ObservedMap" => Replica::Map(map::new(id, small(station), with)),
                kind => panic!("unknown type {kind}"),
            },
            ("restore", [kind, frame, station]) => {
                let (frame, station) = (&self.frames[string(frame)], small(station));
                match string(kind) {
                    "Text" => {
                        let limits = retained(with);
                        let snapshot = Snapshot::from_bytes(frame, limits)?;
                        let writer = Writer::assume_exclusive(station);
                        Replica::Text(Box::new(Text::restore(snapshot, writer, limits)?), limits)
                    }
                    "MultiValueRegister" => {
                        Replica::Register(register::restore(frame, station, with)?)
                    }
                    "ObservedSet" => Replica::Set(set::restore(frame, station, with)?),
                    "ObservedMap" => Replica::Map(map::restore(frame, station, with)?),
                    kind => panic!("unknown type {kind}"),
                }
            }
            #[cfg(all(unix, feature = "std"))]
            ("create" | "open", [store, station]) => {
                self.start(method, store, small(station), with)?
            }
            // Both must show their history. Two like refusals would prove nothing.
            ("same", [one, other]) => {
                let mut show = |name, method| {
                    let replica = self.replicas.get_mut(string(name)).unwrap();
                    replica.step(method, &[], &Value::Null, &Frames::new())
                };
                let snapshots = show(one, "snapshot")? == show(other, "snapshot")?;
                return plain(snapshots & (show(one, "claim")? == show(other, "claim")?));
            }
            ("borrow", [scenario, frame]) => {
                return framed((), bytes(&self.lent[string(scenario)][string(frame)]));
            }
            ("peek", [frame]) => {
                let Header {
                    family,
                    kind,
                    scope,
                } = peek(&self.frames[string(frame)])?;
                return plain(json!([
                    family.name(),
                    kind.name(),
                    collections::shown(scope)
                ]));
            }
            ("forge", [frame, flaw]) => {
                return framed((), frames::forge(&self.frames[string(frame)], string(flaw)));
            }
            #[cfg(all(unix, feature = "std"))]
            ("files" | "store", [store, frame @ ..]) => return self.disk(method, store, frame),
            _ => {
                let replica = self.replicas.get_mut(string(&step["on"])).unwrap();
                return replica.step(method, args, with, &self.frames);
            }
        };
        self.replicas.insert(string(&step["on"]), made);
        plain(())
    }
}

impl Drop for Stage<'_> {
    fn drop(&mut self) {
        // Writers close before their directory goes.
        self.replicas.clear();
        let _ = fs::remove_dir_all(&self.directory);
    }
}

impl Replica {
    fn step(&mut self, method: &str, args: &[Value], with: &Value, frames: &Frames) -> Seen {
        match self {
            Self::Text(owner, limits) => text(owner, *limits, method, args, frames),
            #[cfg(all(unix, feature = "std"))]
            Self::Durable(owner, limits) => durable::step(owner, *limits, method, args, frames),
            Self::Register(owner) => register::step(owner, method, args, with, frames),
            Self::Set(owner) => set::step(owner, method, args, with, frames),
            Self::Map(owner) => map::step(owner, method, args, with, frames),
        }
    }

    fn state(&mut self) -> Held {
        let own = match self {
            Self::Text(..) => "text",
            #[cfg(all(unix, feature = "std"))]
            Self::Durable(..) => "view_version",
            Self::Register(_) | Self::Set(_) | Self::Map(_) => "limits",
        };
        ["snapshot", "claim", own].map(|method| {
            match self.step(method, &[], &Value::Null, &Frames::new()) {
                Err(refusal) if refusal == Refusal::code("Closed") => None,
                Err(Refusal(refusal)) => panic!("{method}: {refusal}"),
                Ok(shown) => Some(shown),
            }
        })
    }
}

fn retained(with: &Value) -> TextLimits {
    let limits = TextLimits::default();
    with.get("max_retained")
        .map_or(limits, |max| limits.with_max_retained(small(max)))
}

fn text(
    owner: &mut Text,
    limits: TextLimits,
    method: &str,
    args: &[Value],
    frames: &Frames,
) -> Seen {
    let change = match (method, args) {
        ("document", []) => return plain(wide(owner.document().0)),
        ("station", []) => return plain(owner.station()),
        ("max_retained", []) => return plain(owner.limits().max_retained()),
        ("length", []) => return plain(owner.len()),
        ("text", []) => return plain(owner.text()),
        ("snapshot", []) => return framed((), owner.snapshot().to_bytes()?),
        ("claim", []) => return framed((), owner.claim().to_bytes()?),
        ("receive", [Value::String(frame)]) => {
            return plain(owner.receive(&Change::from_bytes(&frames[frame], limits)?)?);
        }
        ("changes_since", [Value::String(claim)]) => {
            owner.changes_since(&Claim::from_bytes(&frames[claim], limits)?)?
        }
        ("insert", [at, Value::String(text)]) => owner.insert(small(at), text)?,
        ("delete", [start, end]) => owner.delete(small(start)..small(end))?,
        ("replace", [start, end, Value::String(text)]) => {
            owner.replace(small(start)..small(end), text)?
        }
        _ => panic!("unknown step"),
    };
    framed((), change.to_bytes()?)
}

/// A misspelled option would leave its default in force.
fn check_options(with: &Value) {
    const OPTIONS: &str = "document max_retained quotas operation_limit base max_checkpoint_bytes \
        limits max_live max_stations max_runs max_keys max_versions";
    for (name, value) in with.as_object().into_iter().flatten() {
        assert!(
            OPTIONS.split(' ').any(|known| known == name),
            "unknown option {name}"
        );
        check_options(value);
    }
}

/// The type of the owner or store that a step makes, if any.
fn makes(step: &Value) -> Option<&str> {
    match string(&step["do"]) {
        "new" | "restore" => Some(string(&step["args"][0])),
        "create" | "open" | "files" | "store" => Some("DurableText"),
        _ => None,
    }
}

/// Whether this build has the type.
fn has(kind: &str) -> bool {
    match kind {
        "Text" | "MultiValueRegister" | "ObservedSet" | "ObservedMap" => true,
        "DurableText" => cfg!(all(unix, feature = "std")),
        _ => panic!("unknown type {kind}"),
    }
}

/// Checks the scenarios that this build can run. Returns the frames of all, in
/// hexadecimal, and how many scenarios ran and were passed over.
fn run(stored: &Hex) -> (Hex, [usize; 2]) {
    let script: Value = serde_json::from_str(SCRIPT).unwrap();
    let (mut ran, mut passed_over, mut made) = (Vec::new(), Vec::new(), Hex::new());
    for (list, wrong) in [("scenarios", 0), ("mistakes", 1)] {
        for scenario in script[list].as_array().unwrap() {
            let name = string(&scenario["scenario"]);
            let steps = scenario["steps"].as_array().unwrap();
            let kind = string(&script["groups"][group(name)]);
            for step in steps {
                assert!(
                    makes(step).is_none_or(|made| made == kind),
                    "{name}: {step}"
                );
            }
            if !has(kind) {
                passed_over.push((group(name), "scenario"));
                passed_over.extend(steps.iter().map(|step| (group(name), string(&step["do"]))));
                // Another scenario may borrow them.
                made.insert(name.to_owned(), stored[name].clone());
                continue;
            }
            let mut stage = Stage::new(&script["defaults"], &made);
            ran.push((group(name), "scenario"));
            for (index, step) in steps.iter().enumerate() {
                ran.push((group(name), string(&step["do"])));
                let checked = catch_unwind(AssertUnwindSafe(|| stage.check(step)));
                match checked.unwrap_or_else(|_| panic!("{name}: {step}")) {
                    Err(Mismatch(shown)) if index + wrong < steps.len() => {
                        panic!("{name}: {step}: {shown}")
                    }
                    Ok(()) if index + wrong == steps.len() => {
                        panic!("{name}: {step}: not noticed")
                    }
                    _ => {}
                }
            }
            let frames = std::mem::take(&mut stage.frames).into_iter();
            let frames = frames.map(|(name, frame)| (name, hex(&frame))).collect();
            drop(stage);
            assert!(made.insert(name.to_owned(), frames).is_none(), "{name}");
        }
    }
    // Counted in the text, so that no loop above can pass over a step.
    let mut written = [Vec::new(), Vec::new()];
    for scenario in SCRIPT.split("\"scenario\": \"").skip(1) {
        let group = group(scenario);
        let steps = scenario.split("\"do\": \"").skip(1);
        let steps = steps.map(|step| (group, step.split('"').next().unwrap()));
        let absent = usize::from(!has(string(&script["groups"][group])));
        written[absent].extend([(group, "scenario")].into_iter().chain(steps));
    }
    let mut tallies = [ran, passed_over];
    tallies
        .iter_mut()
        .chain(&mut written)
        .for_each(|tally| tally.sort_unstable());
    assert_eq!(tallies, written);
    let scenarios =
        |tally: &Vec<(_, _)>| tally.iter().filter(|(_, step)| *step == "scenario").count();
    (made, tallies.each_ref().map(scenarios))
}

fn group(name: &str) -> &str {
    name.split(':').next().unwrap()
}

fn hex(frame: &[u8]) -> String {
    frame.iter().map(|byte| format!("{byte:02x}")).collect()
}

fn bytes(hex: &str) -> Vec<u8> {
    let digits = (0..hex.len()).step_by(2);
    digits
        .map(|at| u8::from_str_radix(&hex[at..at + 2], 16).unwrap())
        .collect()
}

/// `REWRITE_FRAMES=1` publishes what the script made, once it has passed every other check.
#[test]
fn every_scenario_shows_what_it_states() {
    let stored: Hex = serde_json::from_str(&fs::read_to_string(FRAMES).unwrap()).unwrap();
    let (made, [ran, passed_over]) = run(&stored);
    // Written out, so that a wrong gate cannot pass quietly.
    let durable = usize::from(cfg!(all(unix, feature = "std")));
    assert_eq!(ran, 56 + 18 * durable);
    assert_eq!(passed_over, 74 - ran);
    the_documented_order_follows_from(&made);
    if env::var("REWRITE_FRAMES").as_deref() == Ok("1") {
        assert_eq!(passed_over, 0, "every frame, or none: use --all-features");
        fs::write(FRAMES, serde_json::to_string_pretty(&made).unwrap() + "\n").unwrap();
        return;
    }
    for (name, frames) in &made {
        assert_eq!(Some(frames), stored.get(name), "{name}");
    }
    assert_eq!(made.len(), stored.len());
}

/// The reader shares no code with the codec, so the order that the README promises
/// does not rest on the implementation that is under test.
fn the_documented_order_follows_from(made: &Hex) {
    let text = |scenario: &str, names: &[&str]| {
        let sent = names.iter().map(|&name| bytes(&made[scenario][name]));
        let sent: Vec<Vec<u8>> = sent.collect();
        frames::text(sent.iter().map(Vec::as_slice))
    };
    let readme = |names| text("text: the order in the README", names);
    assert_eq!(readme(&["typed", "ada", "bea"]), "café ☕!");
    assert_eq!(readme(&["typed", "bea", "ada", "lost"]), "afé ☕!");
    assert_eq!(readme(&["history"]), "afé ☕!");
    // Bea typed before a character here, and Ada replaced the one after it.
    let backwards = |names| {
        text(
            "text: what is typed backwards at one place stays together",
            names,
        )
    };
    assert_eq!(backwards(&["c", "z", "b", "y", "a", "x"]), "xyzabc");
    let both = |names| text("text: every kind of frame", names);
    assert_eq!(both(&["insert", "replace", "concurrent"]), "☕ ae\u{301}");
    assert_eq!(both(&["history"]), "☕ ae\u{301}");
    assert_eq!(both(&["snapshot"]), "☕ ae\u{301}");
}
