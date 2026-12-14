//! Separate-crate ownership controls, using only the pinned compiler and std.

use super::{Error, NEXT_TEMP, io_error, read_text};
use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::path::{Path, PathBuf};
use std::process::{Child, Command, ExitStatus, Stdio};
use std::sync::atomic::Ordering;
use std::time::{Duration, Instant};

const NIGHTLY: &str = "nightly-2026-06-01";
const OUTPUT_LIMIT: u64 = 4 * 1024 * 1024;

pub(super) struct Scratch {
    pub(super) path: PathBuf,
}

impl Scratch {
    pub(super) fn new() -> Result<Self, Error> {
        for _ in 0..100 {
            let path = std::env::temp_dir().join(format!(
                "minerva-dependent-writer-{}-{}",
                std::process::id(),
                NEXT_TEMP.fetch_add(1, Ordering::Relaxed)
            ));
            match fs::create_dir(&path) {
                Ok(()) => return Ok(Self { path }),
                Err(cause) if cause.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(cause) => return Err(io_error("create scratch directory", &path, cause)),
            }
        }
        Err(Error::Infrastructure(
            "could not allocate a unique control directory".into(),
        ))
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.path);
    }
}

struct Running(Child);
impl Drop for Running {
    fn drop(&mut self) {
        // rustup run executes the pinned rustc; always reap it before scratch cleanup.
        let _ = self.0.kill();
        let _ = self.0.wait();
    }
}

struct Output {
    status: ExitStatus,
    stdout: String,
    stderr: String,
    command: String,
}
impl Output {
    fn details(&self) -> String {
        format!(
            "command: {}\nexit: {}\n{}{}",
            self.command, self.status, self.stdout, self.stderr
        )
    }
}

fn invoke(command: &mut Command, scratch: &Path, seconds: u64) -> Result<Output, Error> {
    let display = format!("{command:?}");
    let stdout_path = scratch.join("command.stdout");
    let stderr_path = scratch.join("command.stderr");
    let stdout = File::create(&stdout_path)
        .map_err(|cause| io_error("create process output", &stdout_path, cause))?;
    let stderr = File::create(&stderr_path)
        .map_err(|cause| io_error("create process output", &stderr_path, cause))?;
    let mut running = Running(
        command
            .current_dir(scratch)
            .stdin(Stdio::null())
            .stdout(stdout)
            .stderr(stderr)
            .spawn()
            .map_err(|cause| Error::Infrastructure(format!("{display}: {cause}")))?,
    );
    let started = Instant::now();
    let status = loop {
        for path in [&stdout_path, &stderr_path] {
            if fs::metadata(path)
                .map_err(|cause| io_error("stat process output", path, cause))?
                .len()
                > OUTPUT_LIMIT
            {
                return Err(Error::Infrastructure(format!(
                    "{display}: output exceeded {OUTPUT_LIMIT} bytes"
                )));
            }
        }
        if let Some(status) = running
            .0
            .try_wait()
            .map_err(|cause| Error::Infrastructure(format!("{display}: {cause}")))?
        {
            break status;
        }
        if started.elapsed() >= Duration::from_secs(seconds) {
            return Err(Error::Infrastructure(format!(
                "{display}: exceeded {seconds}s timeout"
            )));
        }
        std::thread::sleep(Duration::from_millis(10));
    };
    for path in [&stdout_path, &stderr_path] {
        if fs::metadata(path)
            .map_err(|cause| io_error("stat process output", path, cause))?
            .len()
            > OUTPUT_LIMIT
        {
            return Err(Error::Infrastructure(format!(
                "{display}: output exceeded {OUTPUT_LIMIT} bytes"
            )));
        }
    }
    Ok(Output {
        status,
        stdout: read_text(&stdout_path)?,
        stderr: read_text(&stderr_path)?,
        command: display,
    })
}

fn compiler() -> Command {
    let mut command = Command::new("rustup");
    command.args(["run", NIGHTLY, "rustc"]);
    command
}

fn compile_client(
    name: &str,
    source: &str,
    library: &Path,
    scratch: &Path,
) -> Result<(Output, PathBuf), Error> {
    let client = scratch.join(format!("{name}.rs"));
    fs::write(&client, source)
        .map_err(|cause| io_error("write external client", &client, cause))?;
    let binary = scratch.join(name);
    let mut command = compiler();
    command
        .args([
            "--edition=2024",
            "-Dwarnings",
            "--error-format=json",
            "--crate-name",
            name,
            "--extern",
        ])
        .arg(format!("dependent_writer={}", library.display()))
        .arg(&client)
        .arg("-o")
        .arg(&binary);
    let output = invoke(&mut command, scratch, 120)?;
    if !matches!(output.status.code(), Some(0 | 1)) {
        return Err(Error::Infrastructure(format!(
            "rustc client invocation failed:\n{}",
            output.details()
        )));
    }
    Ok((output, binary))
}

// A bounded JSON reader validates complete rustc diagnostic records. In
// particular, searching for an expected code would conceal unrelated errors.
#[derive(Debug)]
enum Json {
    Null,
    Scalar,
    String(String),
    Array(Vec<Json>),
    Object(BTreeMap<String, Json>),
}

struct JsonReader<'a> {
    source: &'a str,
    offset: usize,
}

impl<'a> JsonReader<'a> {
    fn whitespace(&mut self) {
        while self
            .source
            .as_bytes()
            .get(self.offset)
            .is_some_and(|c| matches!(c, b' ' | b'\t' | b'\n' | b'\r'))
        {
            self.offset += 1;
        }
    }
    fn consume(&mut self, token: &str) -> bool {
        if self.source[self.offset..].starts_with(token) {
            self.offset += token.len();
            true
        } else {
            false
        }
    }
    fn string(&mut self) -> Result<String, &'static str> {
        if !self.consume("\"") {
            return Err("expected JSON string");
        }
        let mut result = String::new();
        loop {
            let c = self.source[self.offset..]
                .chars()
                .next()
                .ok_or("unterminated JSON string")?;
            self.offset += c.len_utf8();
            match c {
                '"' => return Ok(result),
                '\\' => {
                    let escape = self
                        .source
                        .as_bytes()
                        .get(self.offset)
                        .copied()
                        .ok_or("unterminated JSON escape")?;
                    self.offset += 1;
                    match escape {
                        b'"' => result.push('"'),
                        b'\\' => result.push('\\'),
                        b'/' => result.push('/'),
                        b'b' => result.push('\u{8}'),
                        b'f' => result.push('\u{c}'),
                        b'n' => result.push('\n'),
                        b'r' => result.push('\r'),
                        b't' => result.push('\t'),
                        b'u' => {
                            let first = self.hex4()?;
                            let scalar = if (0xd800..=0xdbff).contains(&first) {
                                if !self.consume("\\u") {
                                    return Err("missing low surrogate");
                                }
                                let low = self.hex4()?;
                                if !(0xdc00..=0xdfff).contains(&low) {
                                    return Err("invalid low surrogate");
                                }
                                0x10000 + ((first - 0xd800) << 10) + low - 0xdc00
                            } else {
                                first
                            };
                            result.push(char::from_u32(scalar).ok_or("invalid Unicode escape")?);
                        }
                        _ => return Err("invalid JSON escape"),
                    }
                }
                c if c < '\u{20}' => return Err("unescaped JSON control character"),
                c => result.push(c),
            }
        }
    }
    fn hex4(&mut self) -> Result<u32, &'static str> {
        let bytes = self
            .source
            .as_bytes()
            .get(self.offset..self.offset + 4)
            .ok_or("truncated Unicode escape")?;
        if !bytes.iter().all(u8::is_ascii_hexdigit) {
            return Err("invalid Unicode escape");
        }
        self.offset += 4;
        u32::from_str_radix(
            std::str::from_utf8(bytes).map_err(|_| "invalid Unicode escape")?,
            16,
        )
        .map_err(|_| "invalid Unicode escape")
    }
    fn value(&mut self, depth: usize) -> Result<Json, &'static str> {
        if depth > 64 {
            return Err("JSON nesting exceeds 64");
        }
        self.whitespace();
        if self.source[self.offset..].starts_with('"') {
            return self.string().map(Json::String);
        }
        if self.consume("null") {
            return Ok(Json::Null);
        }
        if self.consume("true") || self.consume("false") {
            return Ok(Json::Scalar);
        }
        if self.consume("[") {
            let mut values = Vec::new();
            self.whitespace();
            if self.consume("]") {
                return Ok(Json::Array(values));
            }
            loop {
                values.push(self.value(depth + 1)?);
                self.whitespace();
                if self.consume("]") {
                    return Ok(Json::Array(values));
                }
                if !self.consume(",") {
                    return Err("expected JSON array delimiter");
                }
            }
        }
        if self.consume("{") {
            let mut values = BTreeMap::new();
            self.whitespace();
            if self.consume("}") {
                return Ok(Json::Object(values));
            }
            loop {
                self.whitespace();
                let key = self.string()?;
                self.whitespace();
                if !self.consume(":") {
                    return Err("expected JSON object colon");
                }
                if values.insert(key, self.value(depth + 1)?).is_some() {
                    return Err("duplicate JSON key");
                }
                self.whitespace();
                if self.consume("}") {
                    return Ok(Json::Object(values));
                }
                if !self.consume(",") {
                    return Err("expected JSON object delimiter");
                }
            }
        }
        let start = self.offset;
        self.consume("-");
        if !self.consume("0") {
            let digit_start = self.offset;
            while self
                .source
                .as_bytes()
                .get(self.offset)
                .is_some_and(u8::is_ascii_digit)
            {
                self.offset += 1;
            }
            if digit_start == self.offset {
                return Err("expected JSON value");
            }
        }
        if self.consume(".") {
            let digits = self.offset;
            while self
                .source
                .as_bytes()
                .get(self.offset)
                .is_some_and(u8::is_ascii_digit)
            {
                self.offset += 1;
            }
            if self.offset == digits {
                return Err("missing JSON fractional digits");
            }
        }
        if self.consume("e") || self.consume("E") {
            if !self.consume("+") {
                self.consume("-");
            }
            let digits = self.offset;
            while self
                .source
                .as_bytes()
                .get(self.offset)
                .is_some_and(u8::is_ascii_digit)
            {
                self.offset += 1;
            }
            if self.offset == digits {
                return Err("missing JSON exponent digits");
            }
        }
        if self.offset == start {
            return Err("expected JSON value");
        }
        Ok(Json::Scalar)
    }
}

impl Json {
    fn field(&self, name: &str) -> Result<&Json, &'static str> {
        if let Self::Object(fields) = self {
            fields.get(name).ok_or("missing diagnostic field")
        } else {
            Err("expected JSON object")
        }
    }
    fn string(&self) -> Result<&str, &'static str> {
        if let Self::String(value) = self {
            Ok(value)
        } else {
            Err("expected string field")
        }
    }
}

fn parse_json(source: &str) -> Result<Json, &'static str> {
    let mut reader = JsonReader { source, offset: 0 };
    let value = reader.value(0)?;
    reader.whitespace();
    if reader.offset != source.len() {
        return Err("trailing JSON bytes");
    }
    Ok(value)
}

fn abort_summary(message: &str) -> bool {
    message
        .strip_prefix("aborting due to ")
        .and_then(|s| {
            s.strip_suffix(" previous errors")
                .or_else(|| s.strip_suffix(" previous error"))
        })
        .is_some_and(|digits| {
            digits
                .as_bytes()
                .first()
                .is_some_and(|c| (b'1'..=b'9').contains(c))
                && digits.bytes().all(|c| c.is_ascii_digit())
        })
}

fn error_codes(stderr: &str) -> Result<BTreeSet<Option<String>>, &'static str> {
    let mut codes = BTreeSet::new();
    for line in stderr.lines() {
        let message = parse_json(line)?;
        if message.field("$message_type")?.string()? != "diagnostic" {
            continue;
        }
        if message.field("level")?.string()? != "error" {
            continue;
        }
        let code = match message.field("code")? {
            Json::Null => None,
            value => Some(value.field("code")?.string()?.to_owned()),
        };
        let Json::Array(spans) = message.field("spans")? else {
            return Err("expected diagnostic spans array");
        };
        if code.is_none() && spans.is_empty() && abort_summary(message.field("message")?.string()?)
        {
            continue;
        }
        codes.insert(code);
    }
    Ok(codes)
}

pub(super) fn check(root: &Path) -> Result<(), Error> {
    let scratch = Scratch::new()?;
    let version = invoke(
        compiler().args(["--version", "--verbose"]),
        &scratch.path,
        120,
    )?;
    if !version.status.success() {
        return Err(Error::Infrastructure(format!(
            "pinned rustc unavailable:\n{}",
            version.details()
        )));
    }
    println!("{}", version.stdout.trim_end());
    let library = scratch.path.join("libdependent_writer.rlib");
    let built = invoke(
        compiler()
            .args([
                "--edition=2024",
                "-Dwarnings",
                "--error-format=json",
                "--crate-type=rlib",
                "--crate-name=dependent_writer",
            ])
            .arg(root.join("proofs/MinervaExtract/DependentPayload/writer.rs"))
            .arg("-o")
            .arg(&library),
        &scratch.path,
        120,
    )?;
    if !built.status.success() || !library.is_file() {
        return Err(Error::Infrastructure(format!(
            "actual writer library did not build:\n{}",
            built.details()
        )));
    }
    println!("PASS library: actual DependentPayload/writer.rs");
    for (name, source, coverage) in [
        (
            "positive_client",
            POSITIVE_CLIENT,
            "full packet, value, work, sibling frame",
        ),
        (
            "retiring_positive_client",
            RETIRING_POSITIVE_CLIENT,
            "actual parent, equal-valued distinct resources, refusal without writing",
        ),
    ] {
        let (compiled, binary) = compile_client(name, source, &library, &scratch.path)?;
        if !compiled.status.success() {
            return Err(Error::Control(format!(
                "{name} did not compile:\n{}",
                compiled.details()
            )));
        }
        let executed = invoke(&mut Command::new(binary), &scratch.path, 10)?;
        if !executed.status.success() {
            return Err(Error::Control(format!(
                "{name} failed at runtime:\n{}",
                executed.details()
            )));
        }
        println!("PASS {name}: compiled and ran; {coverage}");
    }
    for (name, expected, source) in NEGATIVE_CASES {
        let source = if name == "fabricate_packet" {
            source.to_owned()
        } else {
            format!("{SETUP}{source}")
        };
        reject_client(name, expected, &source, &library, &scratch.path)?;
    }
    for (name, expected, source) in RETIRING_NEGATIVE_CASES {
        reject_client(
            name,
            expected,
            &format!("{RETIRING_SETUP}{source}"),
            &library,
            &scratch.path,
        )?;
    }
    println!("PASS 10 external ownership controls");
    Ok(())
}

fn reject_client(
    name: &str,
    expected: &str,
    source: &str,
    library: &Path,
    scratch: &Path,
) -> Result<(), Error> {
    let (output, _) = compile_client(name, source, library, scratch)?;
    let codes = error_codes(&output.stderr).map_err(|error| {
        Error::Infrastructure(format!(
            "rustc did not return supported JSON diagnostics: {error}\n{}",
            output.details()
        ))
    })?;
    let expected_codes = BTreeSet::from([Some(expected.to_owned())]);
    if output.status.code() != Some(1) || codes != expected_codes {
        return Err(Error::Control(format!(
            "{name}: expected only {expected}, observed {codes:?}:\n{}",
            output.details()
        )));
    }
    println!("PASS {name}: {expected}");
    Ok(())
}

// These are the same external source clients as the former Python controls.
const SETUP: &str = r##"
use dependent_writer::{collection::Input, produce};

fn main() {
    let mut remaining = 2;
    let mut store = 91;
    let produced = produce(Input::Zero, 1, 0, &mut remaining, &mut store).unwrap();
"##;
const POSITIVE_CLIENT: &str = r##"
use dependent_writer::{
    Packet, ReleaseOutcome, WriteOutcome,
    collection::{Input, Payload, Trit},
    continuation::Advanced,
    produce, value,
};

struct Frame {
    store: u32,
    sibling: u32,
}

fn check_packet(packet: &Packet) {
    assert_eq!(packet.index(), 1);
    let completion = packet.completion();
    assert_eq!(completion.collection().input(), Input::One);
    assert_eq!(completion.collection().values(), [
        Payload::One(false), Payload::One(true), Payload::Two(Trit::Zero),
        Payload::Two(Trit::One), Payload::Two(Trit::Two),
    ]);
    assert_eq!(completion.selected(), Payload::One(true));
    assert_eq!(completion.advanced(), Advanced::One(Trit::Two));
    assert_eq!(value(completion), 2);
}

fn main() {
    let mut frame = Frame { store: 91, sibling: 67 };
    let mut remaining = 8;
    let produced = produce(Input::One, 5, 1, &mut remaining, &mut frame.store).unwrap();
    check_packet(produced.packet());
    assert_eq!(remaining, 2);
    frame.sibling = 77;
    let written = match produced.write() {
        WriteOutcome::Written(owner) => owner,
        WriteOutcome::ReleasedEarly(_) => panic!("write released early"),
        WriteOutcome::Uncertain(_) => panic!("write became uncertain"),
    };
    check_packet(written.packet());
    assert_eq!(frame.sibling, 77);
    frame.sibling = 79;
    let packet = match written.release() {
        ReleaseOutcome::Released(packet) => packet,
        ReleaseOutcome::Retryable(_) => panic!("release remained retryable"),
        ReleaseOutcome::Uncertain(_) => panic!("release became uncertain"),
    };
    check_packet(&packet);
    assert_eq!(frame.store, 2);
    assert_eq!(frame.sibling, 79);
    assert_eq!(remaining, 2);
}
"##;
const NEGATIVE_CASES: [(&str, &str, &str); 6] = [
    (
        "release_before_write",
        "E0599",
        r##"
    let _ = produced.release();
}
"##,
    ),
    (
        "reuse_produced",
        "E0382",
        r##"
    let _ = produced.write();
    let _ = produced.write();
}
"##,
    ),
    (
        "reuse_written",
        "E0382",
        r##"
    let written = match produced.write() {
        dependent_writer::WriteOutcome::Written(owner) => owner,
        _ => panic!("expected written phase"),
    };
    let _ = written.release();
    let _ = written.release();
}
"##,
    ),
    (
        "conflicting_store_write",
        "E0506",
        r##"
    store = 7;
    let _ = produced.write();
    assert_eq!(store, 7);
}
"##,
    ),
    (
        "clone_produced",
        "E0599",
        r##"
    let _ = produced.clone();
}
"##,
    ),
    (
        "fabricate_packet",
        "E0451",
        r##"
use dependent_writer::{Packet, collection::Input, continuation};

fn main() {
    let mut remaining = 2;
    let completion = continuation::run(Input::Zero, 1, 0, &mut remaining).unwrap();
    let _ = Packet { index: 0, completion };
}
"##,
    ),
];

const RETIRING_POSITIVE_CLIENT: &str = r##"
use dependent_writer::{
    Borrowed, WriteOutcome,
    collection::{Input, Payload, Refusal, Trit},
    continuation::{Advanced, Error},
    with_runtime, write_from_retiring,
};

fn main() {
    let mut left_store = 91;
    let mut right_store = 91;
    let mut remaining = 8;
    with_runtime(|left_runtime| {
        let (_, mut left) = left_runtime
            .with_group(17, |_: &mut u32, _| {}, Borrowed::new(&mut left_store, ()), |_| ())
            .unwrap_or_else(|_| panic!("fresh left runtime refused"));
        with_runtime(|right_runtime| {
            let (_, mut right) = right_runtime
                .with_group(23, |_: &mut u32, _| {}, Borrowed::new(&mut right_store, ()), |_| ())
                .unwrap_or_else(|_| panic!("fresh right runtime refused"));
            let written = match write_from_retiring(Input::One, 5, 1, &mut remaining, &mut left)
                .unwrap()
            {
                WriteOutcome::Written(written) => written,
                _ => panic!("expected actual written child"),
            };
            let packet = written.packet();
            assert_eq!(packet.index(), 1);
            assert_eq!(packet.completion().collection().input(), Input::One);
            assert_eq!(packet.completion().collection().values(), [
                Payload::One(false), Payload::One(true), Payload::Two(Trit::Zero),
                Payload::Two(Trit::One), Payload::Two(Trit::Two),
            ]);
            assert_eq!(packet.completion().selected(), Payload::One(true));
            assert_eq!(packet.completion().advanced(), Advanced::One(Trit::Two));
            assert_eq!(remaining, 2);
            assert_eq!(*right.resource_mut(), 91);
            assert_eq!(right.state(), &23);
            drop(written);
            assert_eq!(*left.resource_mut(), 2);
            assert_eq!(left.state(), &17);
            match write_from_retiring(Input::Two, 4, usize::MAX, &mut remaining, &mut right) {
                Err(Error::Collection(Refusal::Capacity)) => (),
                _ => panic!("expected exact capacity refusal before selection"),
            }
            assert_eq!(*right.resource_mut(), 91);
            assert_eq!(remaining, 2);
            assert!(left_runtime.with_group((), |_: &mut (), _| {}, (), |_| ()).is_err());
            assert!(right_runtime.with_group((), |_: &mut (), _| {}, (), |_| ()).is_err());
        });
    });
    assert_eq!((left_store, right_store, remaining), (2, 91, 2));
}
"##;

const RETIRING_SETUP: &str = r##"
use dependent_writer::{Borrowed, collection::Input, with_runtime, write_from_retiring};

fn main() {
    let mut store = 91;
    let mut remaining = 2;
    with_runtime(|runtime| {
        let (_, mut parent) = runtime
            .with_group((), |_: &mut (), _| {}, Borrowed::new(&mut store, ()), |_| ())
            .unwrap_or_else(|_| panic!("fresh runtime refused"));
        let outcome = write_from_retiring(Input::Zero, 1, 0, &mut remaining, &mut parent).unwrap();
"##;

const RETIRING_NEGATIVE_CASES: [(&str, &str, &str); 2] = [
    (
        "retiring_parent_reborrow",
        "E0499",
        r##"
        let _ = parent.resource_mut();
        drop(outcome);
    });
}
"##,
    ),
    (
        "retiring_parent_move",
        "E0505",
        r##"
        drop(parent);
        drop(outcome);
    });
}
"##,
    ),
];

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn diagnostic_codes_require_complete_well_formed_json() {
        let expected = r#"{"$message_type":"diagnostic","level":"error","message":"moved λ","code":{"code":"E0382","explanation":null},"spans":[{"line_start":1}]}"#;
        let abort = r#"{"$message_type":"diagnostic","level":"error","message":"aborting due to 1 previous error","code":null,"spans":[]}"#;
        assert_eq!(
            error_codes(&format!("{expected}\n{abort}\n")).unwrap(),
            BTreeSet::from([Some("E0382".into())])
        );
        let other = expected.replace("E0382", "E0599");
        assert_eq!(
            error_codes(&format!("{expected}\n{other}\n"))
                .unwrap()
                .len(),
            2
        );
        let uncoded = abort.replace(
            "aborting due to 1 previous error",
            "unsupported error without code",
        );
        assert_eq!(
            error_codes(&format!("{expected}\n{uncoded}\n"))
                .unwrap()
                .len(),
            2
        );
        let located_abort = abort.replace("\"spans\":[]", "\"spans\":[{}]");
        assert_eq!(error_codes(&located_abort).unwrap(), BTreeSet::from([None]));
        for malformed in [
            "not JSON",
            "{}",
            "{",
            "[]",
            "null",
            "{\"x\":1,\"x\":2}",
            "{\"x\":01}",
            "{\"x\":1.}",
            "{\"x\":1e}",
            "{\"x\":\"\\uD800\"}",
        ] {
            assert!(error_codes(malformed).is_err(), "accepted {malformed}");
        }
        assert!(parse_json(&format!("{}null{}", "[".repeat(66), "]".repeat(66))).is_err());
        assert_eq!(
            parse_json(r#""\uD83D\uDE00""#).unwrap().string().unwrap(),
            "😀"
        );
        assert!(abort_summary("aborting due to 12 previous errors"));
        for message in [
            "aborting due to 0 previous errors",
            "aborting due to 01 previous errors",
            "aborting due to 1 previous error extra",
        ] {
            assert!(!abort_summary(message));
        }
    }
}
