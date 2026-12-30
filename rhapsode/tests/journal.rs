//! Commits that extend a durable head instead of replacing it.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::io;
use std::num::NonZeroU32;
use std::rc::Rc;

use proptest::prelude::*;
use rhapsode::durable::{CommitStatus, DurableError, DurableText, Manifest, OperationId, Store};
use rhapsode::text::{Change, DocumentId, TextLimits};
use rhapsode::{Family, FrameError, Kind, Text, Writer};

const DOCUMENT: DocumentId = DocumentId(1);
const STATION: u32 = 1;
const PEER: u32 = 2;

#[derive(Default)]
struct Slot {
    head: Option<Vec<u8>>,
    replacements: u32,
    // How much of the next append arrives before its writer stops.
    cut: Option<usize>,
}

/// A store that appends, shared by its handles.
#[derive(Clone, Default)]
struct Appending(Rc<RefCell<Slot>>);

/// The same store, if it could not append.
#[derive(Clone, Default)]
struct Replacing(Appending);

impl Appending {
    fn head(&self) -> Vec<u8> {
        self.0.borrow().head.clone().unwrap()
    }

    fn holding(head: &[u8]) -> Self {
        let store = Self::default();
        store.0.borrow_mut().head = Some(head.to_vec());
        store
    }
}

impl Store for Appending {
    type Error = io::Error;

    fn load(&mut self) -> io::Result<Option<Vec<u8>>> {
        Ok(self.0.borrow().head.clone())
    }

    fn commit(&mut self, expected: Option<&[u8]>, next: &[u8]) -> io::Result<CommitStatus> {
        let mut slot = self.0.borrow_mut();
        if slot.head.as_deref() != expected {
            return Ok(CommitStatus::Changed);
        }
        slot.head = Some(next.to_vec());
        slot.replacements += 1;
        Ok(CommitStatus::Committed)
    }

    fn append(&mut self, expected: &[u8], tail: &[u8]) -> io::Result<bool> {
        let mut slot = self.0.borrow_mut();
        let cut = slot.cut.take();
        let Some(head) = slot.head.as_mut().filter(|head| *head == expected) else {
            return Ok(false);
        };
        head.extend_from_slice(&tail[..cut.unwrap_or(tail.len())]);
        match cut {
            Some(_) => Err(io::Error::other("the writer stopped")),
            None => Ok(true),
        }
    }
}

impl Store for Replacing {
    type Error = io::Error;

    fn load(&mut self) -> io::Result<Option<Vec<u8>>> {
        self.0.load()
    }

    fn commit(&mut self, expected: Option<&[u8]>, next: &[u8]) -> io::Result<CommitStatus> {
        self.0.commit(expected, next)
    }

    fn append(&mut self, _: &[u8], _: &[u8]) -> io::Result<bool> {
        Ok(false)
    }
}

fn id(number: u32) -> OperationId {
    OperationId::new(NonZeroU32::new(number).unwrap())
}

fn manifest() -> Manifest {
    let quotas = [(STATION, 400), (PEER, 400)].into();
    Manifest::empty(
        DOCUMENT,
        quotas,
        TextLimits::MAX.with_max_retained(800),
        200,
    )
    .unwrap()
}

fn open<S: Store>(manifest: &Manifest, store: S) -> Result<DurableText<S>, DurableError<S::Error>> {
    DurableText::open(manifest.clone(), Writer::assume_exclusive(STATION), store)
        .map_err(DurableError::from)
}

/// What is wrong with the stored bytes, if anything.
fn refusal<T>(result: Result<T, DurableError<io::Error>>) -> Option<FrameError> {
    match result.err()? {
        DurableError::Codec(error) => Some(error),
        error => panic!("{error:?}"),
    }
}

fn create<S: Store>(manifest: &Manifest, store: S) -> DurableText<S> {
    DurableText::create(manifest.clone(), Writer::assume_exclusive(STATION), store).unwrap()
}

fn peer() -> Text {
    Text::new(
        DOCUMENT,
        Writer::assume_exclusive(PEER),
        TextLimits::MAX.with_max_retained(800),
    )
}

/// One commit of each kind, with the head before every one of them.
fn history(authority: &Manifest) -> (Appending, Vec<usize>) {
    let store = Appending::default();
    let mut writer = create(authority, store.clone());
    let mut lens = vec![store.head().len()];
    let mut peer = peer();
    let mut note = |store: &Appending| lens.push(store.head().len());
    writer
        .insert(id(1), writer.view_version(), 0, "a🦉c")
        .unwrap();
    note(&store);
    writer.receive(&peer.insert(0, "xy").unwrap()).unwrap();
    note(&store);
    writer
        .replace(id(2), writer.view_version(), 1..3, "é")
        .unwrap();
    note(&store);
    peer.delete(0..1).unwrap();
    writer.receive(&peer.snapshot().into()).unwrap();
    note(&store);
    writer.delete(id(3), writer.view_version(), 0..0).unwrap();
    note(&store);
    writer.delete(id(4), writer.view_version(), 0..2).unwrap();
    note(&store);
    assert_eq!(store.0.borrow().replacements, 1);
    (store, lens)
}

#[cfg(all(feature = "std", unix))]
fn directory(name: &str) -> io::Result<std::path::PathBuf> {
    use std::os::unix::fs::DirBuilderExt;

    let dir = std::env::temp_dir().join(format!("rhapsode-{name}-{}", std::process::id()));
    std::fs::DirBuilder::new().mode(0o700).create(&dir)?;
    Ok(dir)
}

/// A checkpoint that carries a base, decisions and history, and two records behind it.
fn folded() -> (Manifest, Vec<u8>, usize) {
    let limits = TextLimits::MAX.with_max_retained(40);
    let mut seed = Text::new(DOCUMENT, Writer::assume_exclusive(PEER), limits);
    seed.insert(0, "☕!").unwrap();
    let quotas = [(STATION, 20), (PEER, 0)].into();
    let authority = Manifest::new(seed.snapshot().clone(), quotas, limits, 9).unwrap();
    let store = Appending::default();
    let mut writer = create(&authority, store.clone());
    let mut edit = |number, range: std::ops::Range<usize>, text| {
        if number == 3 {
            writer.reload().unwrap();
        }
        let view = writer.view_version();
        writer.replace(id(number), view, range, text).unwrap();
        store.head().len()
    };
    edit(1, 0..1, "ab");
    edit(2, 1..2, "é");
    let len = edit(3, 0..0, "x");
    edit(4, 1..3, "🦉");
    edit(5, 0..0, "");
    assert_eq!(store.0.borrow().replacements, 2);
    let head = store.head();
    (authority, head, len)
}

#[test]
fn records_keep_their_bytes() {
    // Each checksum covers the one before it, so the last one covers them all.
    let head = history(&manifest()).0.head();
    assert_eq!(head.last_chunk(), Some(&[0x17, 0xd7, 0x02, 0x7e]));
}

#[test]
fn a_cut_append_leaves_the_state_before_it() {
    let authority = manifest();
    let (store, lens) = history(&authority);
    let head = store.head();
    for (index, bounds) in lens.windows(2).enumerate() {
        let before = open(&authority, Appending::holding(&head[..bounds[0]])).unwrap();
        for cut in bounds[0]..bounds[1] {
            let store = Appending::holding(&head[..cut]);
            let mut writer = open(&authority, store.clone()).unwrap();
            assert_eq!(writer.view_version().revision, index as u64);
            assert_eq!(writer.snapshot(), before.snapshot());
            assert_eq!(writer.next_operation(), before.next_operation());
            // Reading leaves the head alone. The next edit replaces all of it.
            assert_eq!(store.head(), head[..cut]);
            let next = writer.next_operation().unwrap();
            writer.insert(next, writer.view_version(), 0, "z").unwrap();
            assert_eq!(store.0.borrow().replacements, 1);
            assert_eq!(open(&authority, store).unwrap().text(), writer.text());
        }
    }
}

/// A crash leaves part of an append in the file, or part of a replacement beside
/// it, or the whole of either that no one was told of.
#[cfg(all(feature = "std", unix))]
#[test]
fn an_interrupted_commit_to_a_file_happened_whole_or_not_at_all() -> io::Result<()> {
    use rhapsode::durable::FileStore;
    use std::fs;

    let dir = directory("crashes")?;
    let (path, staged) = (dir.join("checkpoint"), dir.join(".checkpoint.tmp"));
    let authority = manifest();
    let opened = || open(&authority, FileStore::open(&dir, 1 << 20).unwrap()).unwrap();
    let mut writer = create(&authority, FileStore::open(&dir, 1 << 20)?);
    let view = writer.view_version();
    writer.insert(id(1), view, 0, "a🦉").unwrap();
    let before = fs::read(&path)?;
    let view = writer.view_version();
    // The same edit, once behind the file and once in place of it.
    let mut replacing = opened();
    let receipt = writer.replace(id(2), view, 1..2, "é").unwrap();
    let appended = fs::read(&path)?;
    fs::write(&path, &before)?;
    replacing.replace(id(2), view, 1..2, "é").unwrap();
    let replaced = fs::read(&path)?;
    assert!(appended.starts_with(&before) && !replaced.starts_with(&before));

    // Syncs are slow, so cuts at every other byte are left to the store in memory.
    for (file, beside) in [
        (&appended[..before.len() + 1], None),
        (&appended[..appended.len() - 1], None),
        (&appended[..], None),
        (&before[..], Some(&replaced[..replaced.len() / 2])),
        (&before[..], Some(&replaced[..])),
        (&replaced[..], None),
    ] {
        fs::write(&path, file)?;
        if let Some(beside) = beside {
            fs::write(&staged, beside)?;
        }
        let whole = file == appended || file == replaced;
        let mut writer = opened();
        assert_eq!(writer.text(), if whole { "aé" } else { "a🦉" });
        assert_eq!(writer.next_operation(), Some(id(2 + u32::from(whole))));
        assert_eq!(fs::read(&path)?, file);
        // Whoever saw no answer asks again, and the edit is made once.
        assert_eq!(writer.replace(id(2), view, 1..2, "é").unwrap(), receipt);
        assert_eq!(writer.text(), "aé");
        assert_eq!(fs::read(&path)?, if whole { file } else { &replaced });
        assert!(!staged.exists());
    }
    fs::remove_dir_all(dir)
}

#[test]
fn a_record_holds_only_what_was_new() {
    let authority = manifest();
    let (exact, padded) = (Appending::default(), Appending::default());
    let mut one = create(&authority, exact.clone());
    let mut other = create(&authority, padded.clone());
    let mut peer = peer();
    let nothing = peer.claim();
    // A long removed run takes a few bytes to name and much more to check.
    peer.insert(0, &"x".repeat(300)).unwrap();
    peer.delete(1..299).unwrap();
    for writer in [&mut one, &mut other] {
        writer.receive(&peer.snapshot().into()).unwrap();
    }
    for round in 0..20 {
        let edit = if round % 4 == 3 {
            peer.delete(1..2).unwrap()
        } else {
            peer.insert(1, "y").unwrap()
        };
        one.receive(&edit).unwrap();
        let answer = peer.changes_since(&nothing).unwrap();
        other.receive(&answer).unwrap();
    }
    assert_eq!(exact.head(), padded.head());
    assert_eq!(padded.0.borrow().replacements, 1);
    assert_eq!(
        open(&authority, padded).unwrap().snapshot(),
        peer.snapshot()
    );
}

#[test]
fn an_unknown_append_resolves_to_the_edit_or_an_unspent_id() {
    let authority = manifest();
    let start = || {
        let store = Appending::default();
        let mut writer = create(&authority, store.clone());
        writer
            .insert(id(1), writer.view_version(), 0, "ab")
            .unwrap();
        (store, writer)
    };
    let (store, mut writer) = start();
    let (view, len) = (writer.view_version(), store.head().len());
    writer.replace(id(2), view, 0..1, "🦉").unwrap();
    let record = store.head().len() - len;

    for cut in 0..=record {
        let (store, mut writer) = start();
        store.0.borrow_mut().cut = Some(cut);
        assert!(matches!(
            writer.replace(id(2), view, 0..1, "🦉"),
            Err(DurableError::OutcomeUnknown(_))
        ));
        assert_eq!(store.head().len(), len + cut);
        assert_eq!(writer.text(), "ab");
        assert!(matches!(
            writer.replace(id(2), view, 0..1, "🦉"),
            Err(DurableError::Inactive)
        ));
        writer.reload().unwrap();
        let decided = writer.receipt(id(2), view, &(0..1), "🦉").unwrap();
        assert_eq!(decided.is_some(), cut == record);
        assert_eq!(writer.text(), if cut == record { "🦉b" } else { "ab" });
        let receipt = writer.replace(id(2), view, 0..1, "🦉").unwrap();
        assert_eq!(receipt.first_dot().unwrap().counter(), 3);
        assert_eq!(open(&authority, store).unwrap().text(), "🦉b");
    }
}

#[test]
fn damage_is_told_from_another_format_wherever_it_falls() {
    let authority = manifest();
    let (store, lens) = history(&authority);
    let head = store.head();
    let (folded, checkpoint, len) = folded();
    for (authority, head, len) in [(&authority, &head, lens[0]), (&folded, &checkpoint, len)] {
        let refusal = |head: &[u8]| refusal(open(authority, Appending::holding(head)));
        assert_eq!(refusal(head), None);
        for bit in 0..8 * head.len() {
            let mut damaged = head.clone();
            damaged[bit / 8] ^= 1 << (bit % 8);
            let error = match bit / 8 {
                0..4 => FrameError::InvalidFormat,
                4 => FrameError::UnknownVersion(damaged[4]),
                _ => FrameError::ChecksumMismatch,
            };
            assert_eq!(refusal(&damaged), Some(error), "{bit}");
        }
        for cut in 0..len {
            let error = match cut {
                0..4 => FrameError::InvalidFormat,
                _ => FrameError::ChecksumMismatch,
            };
            assert_eq!(refusal(&head[..cut]), Some(error), "{cut}");
        }
    }
    let damaged = |head: &[u8]| {
        let refusal = refusal(open(&authority, Appending::holding(head)));
        refusal == Some(FrameError::ChecksumMismatch)
    };
    // A file system can lengthen a file before it stores the bytes.
    let last = lens[lens.len() - 2];
    for from in last..head.len() {
        let mut unwritten = head.clone();
        unwritten[from..].fill(0);
        assert!(unwritten == head || damaged(&unwritten), "{from}");
    }
    // Whole records that are lost, repeated or moved break the seal.
    let record = |index: usize| &head[lens[index]..lens[index + 1]];
    for order in [&[1][..], &[0, 0], &[1, 0], &[0, 2], &[0, 1, 2, 3, 5]] {
        let mut moved = head[..lens[0]].to_vec();
        order
            .iter()
            .for_each(|&index| moved.extend_from_slice(record(index)));
        assert!(damaged(&moved), "{order:?}");
    }
    // A checkpoint can be longer than any change, so one that says that it is a change
    // is refused for its length, before its checksum.
    let mut long = head[..lens[0]].to_vec();
    long.resize(TextLimits::MAX.max_bytes() + 1, 0);
    let body = u32::try_from(long.len() - (7 + 16 + 4) - 4).unwrap();
    long[23..27].copy_from_slice(&body.to_be_bytes());
    assert!(damaged(&long));
    long[6] = 1;
    let refused = refusal(open(&authority, Appending::holding(&long)));
    assert_eq!(refused, Some(FrameError::InvalidFormat));
}

#[test]
fn a_record_fits_only_the_history_it_was_written_after() {
    let authority = manifest();
    // A checkpoint and two records, and where the first of them starts and ends.
    let history = |received: &str, first: &str, deleted: usize| {
        let store = Appending::default();
        drop(create(&authority, store.clone()));
        let mut writer = open(&authority, store.clone()).unwrap();
        let change = peer().insert(0, received).unwrap();
        writer.receive(&change).unwrap();
        let start = store.head().len();
        let view = writer.view_version();
        writer.insert(id(1), view, 0, first).unwrap();
        let record = start..store.head().len();
        let view = writer.view_version();
        writer.delete(id(2), view, 0..deleted).unwrap();
        assert_eq!(store.0.borrow().replacements, 2);
        (store.head(), record)
    };
    let refuse_splice = |(one, record): (Vec<u8>, std::ops::Range<usize>), other: &[u8]| {
        let spliced = [&one[..record.end], &other[record.end..]].concat();
        assert_eq!(refusal(open(&authority, Appending::holding(&one))), None);
        let refused = refusal(open(&authority, Appending::holding(&spliced)));
        assert_eq!(refused, Some(FrameError::ChecksumMismatch));
    };
    // Another record comes before it.
    refuse_splice(history("x", "a", 1), &history("x", "b", 2).0);

    // The same record comes before it, behind another checkpoint. If both checksums
    // of a record shared a polynomial, these two checkpoints would look like one.
    let mut seen = BTreeMap::new();
    let (one, other) = (0..)
        .find_map(|number| {
            let received = format!("{number:05}");
            let (head, record) = history(&received, "a", 1);
            let [a, b, c, d] = *head[record.start + 4..].first_chunk().unwrap();
            let other = seen.insert([a ^ d, b ^ c], received.clone())?;
            Some(((head, record), history(&other, "a", 2)))
        })
        .unwrap();
    let body = |head: &[u8]| head[one.1.start + 8..one.1.end - 4].to_vec();
    assert_eq!(body(&one.0), body(&other.0));
    refuse_splice(one, &other.0);
}

fn sealed(payload: &[u8]) -> Vec<u8> {
    let crc = payload.iter().fold(u32::MAX, |crc, &byte| {
        (0..8).fold(crc ^ u32::from(byte), |crc, _| {
            (crc >> 1) ^ (0xedb8_8320 * (crc & 1))
        })
    });
    [payload, &(!crc).to_be_bytes()].concat()
}

/// Puts these bytes in the place of a checkpoint that two writers have open.
fn refuses<S: Store<Error = io::Error>, T: PartialEq + std::fmt::Debug>(
    store: impl Fn() -> S,
    put: impl Fn(&[u8]),
    stored: impl Fn() -> T,
    head: &[u8],
    error: &FrameError,
) {
    let authority = manifest();
    put(&history(&authority).0.head());
    let mut reloads = open(&authority, store()).unwrap();
    let mut unaware = open(&authority, store()).unwrap();
    let next = unaware.next_operation().unwrap();
    // It may append from now on.
    unaware.delete(next, unaware.view_version(), 0..0).unwrap();
    put(head);

    let before = stored();
    assert_eq!(refusal(open(&authority, store())).as_ref(), Some(error));
    let writer = Writer::assume_exclusive(STATION);
    let created = DurableText::create(authority.clone(), writer, store()).unwrap_err();
    assert!(matches!(created.cause(), DurableError::AlreadyInitialized));
    assert_eq!(refusal(reloads.reload()).as_ref(), Some(error));
    assert!(matches!(
        reloads.insert(next, reloads.view_version(), 0, "z"),
        Err(DurableError::Inactive)
    ));
    let next = unaware.next_operation().unwrap();
    assert!(matches!(
        unaware.insert(next, unaware.view_version(), 0, "z"),
        Err(DurableError::Stale)
    ));
    assert_eq!(stored(), before);
}

/// Heads of another version, family or kind, with and without a journal.
fn other_formats() -> Vec<(Vec<u8>, FrameError)> {
    let (store, lens) = history(&manifest());
    let (head, len) = (store.head(), lens[0]);
    let family = Family::Text;
    let mut heads = Vec::new();
    for (at, code, error) in [
        (4, 3, FrameError::UnknownVersion(3)),
        (5, 6, FrameError::UnknownFamily(6)),
        (6, 6, FrameError::UnknownKind { family, kind: 6 }),
    ] {
        let mut other = head.clone();
        other[at] = code;
        let alone = sealed(&other[..len - 4]);
        let followed = [&alone, &head[len..]].concat();
        // Only a version is told without a checksum. Nothing says where a frame of
        // another family or kind ends if more follows it.
        let version = at == 4;
        let unsure = if version {
            error.clone()
        } else {
            FrameError::ChecksumMismatch
        };
        heads.push((alone, error));
        heads.push((followed, unsure.clone()));
        heads.push((other, unsure));
    }
    let snapshot = peer().snapshot().to_bytes().unwrap();
    let kind = Kind::Snapshot;
    heads.push((snapshot, FrameError::Unexpected { family, kind }));
    heads
}

#[test]
fn another_format_is_refused_and_left_as_it_is() {
    // A claim longer than any is refused for that, before its checksum is read.
    let mut claim = peer().claim().to_bytes().unwrap();
    claim.resize(TextLimits::MAX.max_claim_bytes() + 1, 0);
    let mut formats = other_formats();
    formats.push((claim, FrameError::InvalidFormat));
    for (head, error) in &formats {
        let store = Appending::default();
        refuses(
            || store.clone(),
            |head| store.0.borrow_mut().head = Some(head.to_vec()),
            || (store.head(), store.0.borrow().replacements),
            head,
            error,
        );
    }
}

#[cfg(all(feature = "std", unix))]
#[test]
fn a_file_of_another_format_is_refused_and_left_as_it_is() -> io::Result<()> {
    use rhapsode::durable::FileStore;
    use std::fs;
    use std::os::unix::fs::MetadataExt;

    let dir = directory("formats")?;
    let path = dir.join("checkpoint");
    for (head, error) in &other_formats() {
        refuses(
            || FileStore::open(&dir, 1 << 20).unwrap(),
            |head| fs::write(&path, head).unwrap(),
            || (fs::metadata(&path).unwrap().ino(), fs::read(&path).unwrap()),
            head,
            error,
        );
    }
    fs::remove_dir_all(dir)
}

#[test]
fn a_full_journal_folds_into_the_commit_that_overflows_it() {
    let quotas = [(STATION, 5_000)].into();
    let authority = Manifest::empty(
        DOCUMENT,
        quotas,
        TextLimits::MAX.with_max_retained(5_000),
        5_000,
    )
    .unwrap();
    let store = Appending::default();
    let mut writer = create(&authority, store.clone());
    let mut longest = 0;
    let mut whole = store.head().len();
    for number in 1..=2_000 {
        let replaced = store.0.borrow().replacements;
        writer
            .insert(id(number), writer.view_version(), 0, "x")
            .unwrap();
        let len = store.head().len();
        if store.0.borrow().replacements > replaced {
            whole = len;
        }
        longest = longest.max(len - whole);
    }
    assert!((60_000..=65_536).contains(&longest), "{longest}");
    assert_eq!(
        open(&authority, store).unwrap().snapshot(),
        writer.snapshot()
    );
}

#[cfg(all(feature = "std", unix))]
#[test]
fn a_second_handle_that_only_reads_changes_nothing() -> io::Result<()> {
    use rhapsode::durable::FileStore;
    use std::fs;
    use std::os::unix::fs::MetadataExt;

    let dir = directory("journal")?;
    let file = || -> io::Result<_> {
        let path = dir.join("checkpoint");
        Ok((fs::metadata(&path)?.ino(), fs::read(path)?))
    };
    let authority = manifest();
    let mut writer = create(&authority, FileStore::open(&dir, 1 << 20)?);
    let published = file()?;
    writer
        .insert(id(1), writer.view_version(), 0, "ab")
        .unwrap();
    let extended = file()?;
    assert_eq!(extended.0, published.0);
    assert!(extended.1.len() > published.1.len() && extended.1.starts_with(&published.1));

    let mut second = open(&authority, FileStore::open(&dir, 1 << 20)?).unwrap();
    second.reload().unwrap();
    assert_eq!(second.text(), "ab");
    assert_eq!(file()?, extended);
    writer.insert(id(2), writer.view_version(), 2, "c").unwrap();
    let extended = file()?;
    assert_eq!(extended.0, published.0);

    // Whoever commits next leaves the other behind.
    let view = second.view_version();
    assert!(matches!(
        second.insert(id(2), view, 0, "d"),
        Err(DurableError::Stale)
    ));
    second.reload().unwrap();
    assert_eq!(file()?, extended);
    second.insert(id(3), second.view_version(), 3, "d").unwrap();
    let replaced = file()?;
    assert_ne!(replaced.0, published.0);
    let view = writer.view_version();
    assert!(matches!(
        writer.insert(id(3), view, 0, "e"),
        Err(DurableError::Stale)
    ));
    writer.reload().unwrap();
    assert_eq!(writer.text(), "abcd");
    assert_eq!(file()?, replaced);
    fs::remove_dir_all(dir)
}

#[test]
fn a_handle_extends_only_a_checkpoint_that_it_wrote() {
    let authority = manifest();
    let store = Appending::default();
    let mut writer = create(&authority, store.clone());
    let mut number = 0;
    let mut commit = |writer: &mut DurableText<_>, replaces: bool| {
        number += 1;
        let before = store.0.borrow().replacements;
        writer
            .insert(id(number), writer.view_version(), 0, "x")
            .unwrap();
        assert_eq!(store.0.borrow().replacements - before, u32::from(replaces));
    };
    commit(&mut writer, false);
    commit(&mut writer, false);
    // Even an unchanged head may hold another handle's journal by now.
    writer.reload().unwrap();
    commit(&mut writer, true);
    commit(&mut writer, false);
    let mut reopened = open(&authority, store.clone()).unwrap();
    commit(&mut reopened, true);
    // With or without a journal to fold.
    let mut reopened = open(&authority, store.clone()).unwrap();
    commit(&mut reopened, true);
    commit(&mut reopened, false);
}

#[test]
fn a_reload_refuses_another_state_of_its_own_revision() {
    let authority = manifest();
    let mut peer = Text::new(
        DOCUMENT,
        Writer::assume_exclusive(PEER),
        TextLimits::MAX.with_max_retained(800),
    );
    let changes = ["x", "y"].map(|text| peer.insert(0, text).unwrap());
    let empty = Appending::default();
    drop(create(&authority, empty.clone()));
    // Each state is two revisions past the same checkpoint.
    let after = |edit: &dyn Fn(&mut DurableText<Appending>)| {
        let store = Appending::holding(&empty.head());
        let mut writer = open(&authority, store.clone()).unwrap();
        edit(&mut writer);
        assert_eq!(writer.view_version().revision, 2);
        (store, writer)
    };
    let nothing = |writer: &mut DurableText<Appending>, number| {
        writer
            .delete(id(number), writer.view_version(), 0..0)
            .unwrap();
    };
    let (store, mut writer) = after(&|writer| {
        for change in &changes {
            writer.receive(change).unwrap();
        }
    });
    let own = store.head();
    let decided = after(&|writer| {
        writer.receive(&peer.snapshot().into()).unwrap();
        nothing(writer, 1);
    });
    assert_eq!(decided.1.snapshot(), writer.snapshot());
    let elsewhere = after(&|writer| {
        nothing(writer, 1);
        nothing(writer, 2);
    });
    for (other, _) in [&decided, &elsewhere] {
        store.0.borrow_mut().head = Some(other.head());
        assert!(matches!(
            writer.reload(),
            Err(DurableError::CheckpointBehind)
        ));
        assert_eq!(writer.text(), "yx");
    }
    store.0.borrow_mut().head = Some(own);
    writer.reload().unwrap();
}

#[derive(Clone, Debug)]
enum Step {
    Edit(prop::sample::Index, prop::sample::Index, String),
    PeerEdit(prop::sample::Index, prop::sample::Index, String),
    Receive(Source),
    Reopen,
}

#[derive(Clone, Copy, Debug)]
enum Source {
    Snapshot,
    Edits,
    // An answer to a peer that holds nothing, so mostly known history.
    Everything,
}

fn step() -> impl Strategy<Value = Step> {
    let edit = || {
        (
            any::<prop::sample::Index>(),
            any::<prop::sample::Index>(),
            "[a-c☕🦉]{0,6}",
        )
    };
    prop_oneof![
        5 => edit().prop_map(|(a, b, text)| Step::Edit(a, b, text)),
        3 => edit().prop_map(|(a, b, text)| Step::PeerEdit(a, b, text)),
        1 => Just(Step::Receive(Source::Snapshot)),
        2 => Just(Step::Receive(Source::Edits)),
        1 => Just(Step::Receive(Source::Everything)),
        1 => Just(Step::Reopen),
    ]
}

fn range(len: usize, a: &prop::sample::Index, b: &prop::sample::Index) -> std::ops::Range<usize> {
    let (a, b) = (a.index(len + 1), b.index(len + 1));
    a.min(b)..a.max(b).min(a.min(b) + 4)
}

proptest! {
    // The first commit after an open leaves, byte for byte, the checkpoint that
    // whole commits leave.
    #[test]
    fn appended_and_replaced_heads_hold_one_state(steps in prop::collection::vec(step(), 1..60)) {
        let authority = manifest();
        let (journal, whole) = (Appending::default(), Replacing::default());
        let mut appending = create(&authority, journal.clone());
        let mut replacing = create(&authority, whole.clone());
        let mut peer = peer();
        let nothing = peer.claim();
        let mut pending: Vec<Change> = Vec::new();
        for step in steps {
            match step {
                Step::Edit(a, b, text) => {
                    let view = appending.view_version();
                    let next = appending.next_operation().unwrap();
                    let range = range(appending.snapshot().sequence().order_len(), &a, &b);
                    let one = appending.replace(next, view, range.clone(), &text).unwrap();
                    let other = replacing.replace(next, view, range, &text).unwrap();
                    prop_assert_eq!(one, other);
                }
                Step::PeerEdit(a, b, text) => {
                    let range = range(peer.len(), &a, &b);
                    pending.push(peer.replace(range, &text).unwrap());
                }
                Step::Receive(Source::Snapshot) => {
                    let learned = appending.receive(&peer.snapshot().into()).unwrap();
                    prop_assert_eq!(learned, replacing.receive(&peer.snapshot().into()).unwrap());
                    pending.clear();
                    peer.receive(&appending.snapshot().into()).unwrap();
                }
                Step::Receive(source) => {
                    if let Source::Everything = source {
                        pending = vec![peer.changes_since(&nothing).unwrap()];
                    }
                    for change in pending.drain(..) {
                        let learned = appending.receive(&change).unwrap();
                        prop_assert_eq!(learned, replacing.receive(&change).unwrap());
                    }
                }
                Step::Reopen => appending = open(&authority, journal.clone()).unwrap(),
            }
            prop_assert_eq!(appending.view_version(), replacing.view_version());
            prop_assert_eq!(appending.snapshot(), replacing.snapshot());
        }
        let mut reopened = open(&authority, journal.clone()).unwrap();
        prop_assert_eq!(reopened.snapshot(), replacing.snapshot());
        let (view, next) = (reopened.view_version(), reopened.next_operation().unwrap());
        reopened.insert(next, view, 0, "z").unwrap();
        replacing.insert(next, view, 0, "z").unwrap();
        prop_assert_eq!(journal.head(), whole.0.head());
    }
}
