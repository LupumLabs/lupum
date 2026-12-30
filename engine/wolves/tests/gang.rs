//! What a program outside the crate can do with the words of `gang`: take any of them apart and build it again,
//! as a form in which they travel would have to, and run a gang on them.
#![cfg(feature = "alloc")]

use core::fmt::Debug;
use core::mem::discriminant;
use core::num::NonZeroU64;
use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use wolves::gang::{
    AgentId, Answer, AskId, Author, Barrier, Change, Command, Contents, Done, Entry, GangEpoch,
    Gap, Incarnation, Key, NoteEnd, Outcome, Prompt, Refusal, Revision, Silence, TaskEnd, TaskId,
    TaskTitle, TextError, Unheard, Units, WriteEnd,
};
use wolves::lineage::{Lineage, Parcel, SourceName, Sources, Trail};
use wolves::scope::{
    LeaseTable, MAX_LEASE_SCOPES, PathScope, ScopeError, ScopePath, ScopeSet, WriteLease,
};
use wolves::{DataClassification, Integrity};

#[path = "gang/calls.rs"]
mod calls;

fn at<T: From<NonZeroU64>>(number: u64) -> T {
    NonZeroU64::new(number).unwrap().into()
}

fn agent(name: &str) -> AgentId {
    AgentId::new(name).unwrap()
}

fn start(epoch: u64, name: &str, generation: u64) -> Incarnation {
    Incarnation::new(at(epoch), agent(name), at(generation))
}

fn task(epoch: u64, number: u64) -> TaskId {
    TaskId::new(at(epoch), at(number))
}

fn barrier(epoch: u64, number: u64) -> Barrier {
    Barrier::new(at(epoch), at(number))
}

fn revision(epoch: u64, count: u64) -> Revision {
    Revision::new(at(epoch), count)
}

/// The operator of one life of the gang.
fn operator(epoch: u64) -> Author {
    Author::Operator { epoch: at(epoch) }
}

fn id(by: &Author, key: u64) -> AskId {
    let (by, key) = (by.clone(), Key::new(key));
    AskId { by, key }
}

fn file(raw: &str) -> ScopePath {
    ScopePath::new(raw).unwrap()
}

fn places(raw: &[&str]) -> ScopeSet {
    ScopeSet::new(raw.iter().map(|raw| PathScope::parse(raw).unwrap())).unwrap()
}

fn enqueue(title: &str) -> Command {
    let title = Parcel::new(Lineage::PRISTINE, TaskTitle::new(title).unwrap());
    Command::Enqueue { title }
}

/// A bare number names a task of the first history.
trait Named {
    fn named(self) -> TaskId;
}

impl Named for u64 {
    fn named(self) -> TaskId {
        task(1, self)
    }
}

impl Named for TaskId {
    fn named(self) -> TaskId {
        self
    }
}

fn claim(run: &Incarnation, task: impl Named, scopes: &[&str]) -> Command {
    let (run, task, scopes) = (run.clone(), task.named(), places(scopes));
    Command::Claim { run, task, scopes }
}

/// Builds an equal value from the parts of this one, down to numbers and text.
trait Rebuild {
    fn rebuild(&self) -> Self;
}

macro_rules! rebuild {
    ($($name:ty: $from:ident => $built:expr;)+) => {$(
        impl Rebuild for $name {
            fn rebuild(&self) -> Self {
                let $from = self;
                $built
            }
        }
    )+};
}

rebuild! {
    usize: from => *from;
    &'static str: from => from;
    TaskId: from => Self::new(from.epoch().rebuild(), from.number());
    GangEpoch: from => at(from.number().get());
    Key: from => Self::new(from.get());
    Units: from => Self::new(from.get());
    AgentId: from => Self::new(from.as_str()).unwrap();
    TaskTitle: from => Self::new(from.as_str()).unwrap();
    Prompt: from => Self::new(from.as_str()).unwrap();
    Answer: from => Self::new(from.as_str()).unwrap();
    Contents: from => Self::new(from).unwrap();
    Barrier: from => Self::new(from.epoch().rebuild(), from.number());
    Revision: from => Self::new(from.epoch().rebuild(), from.count());
    Incarnation: from => Self::new(from.epoch().rebuild(), from.agent().rebuild(), from.generation());
    ScopePath: from => file(from.as_str());
    PathScope: from => Self::parse(from.as_str()).unwrap();
    ScopeSet: from => Self::new(from.as_slice().iter().map(Rebuild::rebuild)).unwrap();
    AskId: from => Self { by: from.by.rebuild(), key: from.key.rebuild() };
    Entry: from => Self::new(from.at.rebuild(), from.change.rebuild());
    Gap: _from => Self::new();
}

impl<T: Rebuild> Rebuild for Option<T> {
    fn rebuild(&self) -> Self {
        self.as_ref().map(T::rebuild)
    }
}

impl<T: Rebuild, E: Rebuild> Rebuild for Result<T, E> {
    fn rebuild(&self) -> Self {
        self.as_ref().map(T::rebuild).map_err(E::rebuild)
    }
}

impl<T: Rebuild, U: Rebuild> Rebuild for (T, U) {
    fn rebuild(&self) -> Self {
        (self.0.rebuild(), self.1.rebuild())
    }
}

impl<T: Rebuild + Clone> Rebuild for Parcel<T> {
    fn rebuild(&self) -> Self {
        let lineage = self.lineage();
        let sources = lineage.sources().names().map_or(Sources::ALL, |names| {
            let names = names
                .iter()
                .map(|name| SourceName::new(name.as_str()).unwrap());
            Sources::new(names).unwrap()
        });
        let lineage = Lineage::new(lineage.confidentiality(), lineage.integrity(), sources);
        let value = self.clone().open(&mut Trail::new(Lineage::TOP));
        Self::new(lineage, value.rebuild())
    }
}

impl Rebuild for Author {
    fn rebuild(&self) -> Self {
        match self {
            Self::Operator { epoch } => Self::Operator {
                epoch: epoch.rebuild(),
            },
            Self::Agent(run) => Self::Agent(run.rebuild()),
            other => unreachable!("{other}"),
        }
    }
}

/// Rebuilds a word variant by variant. A variant without parts has empty braces.
macro_rules! rebuild_words {
    ($($word:ident { $($variant:ident { $($part:ident),* })+ })+) => {$(
        impl Rebuild for $word {
            #[allow(unreachable_patterns)]
            fn rebuild(&self) -> Self {
                match self {
                    $(Self::$variant { $($part),* } => {
                        Self::$variant { $($part: $part.rebuild()),* }
                    })+
                    other => panic!("not rebuilt: {other:?}"),
                }
            }
        }
    )+};
}

rebuild_words! {
    TextError { Blank {} TooLong { len, max } NotOneLine {} HiddenCharacter {} NotUtf8 {} NotAName { like } }
    WriteEnd { Landed {} Untouched {} Unknown { barrier } }
    TaskEnd { Completed {} Failed {} Cancelled {} }
    Silence { NotSent {} Failed {} Unusable {} Late {} }
    NoteEnd { Given {} Unknown {} }
    Command {
        Enqueue { title }
        Claim { run, task, scopes }
        Write { task, place, seen, contents }
        Finish { task, how }
        Clear { barrier }
        Say { to, task, prompt, most }
        Note { to, task, text }
        Dismiss { run }
    }
    Done {
        Enqueued { task }
        Claimed {}
        UnderWay {}
        Finished {}
        Cleared {}
        Dismissed {}
    }
    Refusal {
        Ended { run }
        OtherHistory { asked, now }
        NotLeased { task }
        Held { task }
        Quarantined { barrier }
        Busy {}
        Changed {}
        NotYours {}
        Unknown {}
        NotNow { task }
        Finished { task }
        Full {}
        Spent {}
        Unsupported {}
    }
    Unheard {
        Ended { run }
        OtherHistory { asked, now }
        Unknown { run }
        NotYours {}
        KeyReused { key }
        KeySpent { key, highest }
        Unused { key }
    }
    Change {
        Joined { run }
        Left { run }
        Silent { run }
        Asked { ask, command, outcome }
        Answered { ask, said }
        Unanswered { ask, why }
        Written { ask, how }
        Noted { ask, how }
        Found { place }
    }
}

/// Equality for what has none, because a text in it may be closed. This opens every text, and no trail is kept.
trait Same {
    fn same(&self, other: &Self) -> bool;
}

impl<T: Clone + PartialEq> Same for Parcel<T> {
    fn same(&self, other: &Self) -> bool {
        let open = |closed: &Self| closed.clone().open(&mut Trail::new(Lineage::TOP));
        self.lineage() == other.lineage() && open(self) == open(other)
    }
}

impl Same for Command {
    fn same(&self, other: &Self) -> bool {
        use Command::{Claim, Clear, Dismiss, Enqueue, Finish, Note, Say, Write};
        match (self, other) {
            (Enqueue { title }, Enqueue { title: t }) => title.same(t),
            (
                Claim { run, task, scopes },
                Claim {
                    run: r,
                    task: t,
                    scopes: s,
                },
            ) => (run, task, scopes) == (r, t, s),
            (
                Write {
                    task,
                    place,
                    seen,
                    contents,
                },
                Write {
                    task: t,
                    place: p,
                    seen: s,
                    contents: c,
                },
            ) => (task, place, seen) == (t, p, s) && contents.same(c),
            (Finish { task, how }, Finish { task: t, how: h }) => (task, how) == (t, h),
            (Clear { barrier }, Clear { barrier: b }) => barrier == b,
            (
                Say {
                    to,
                    task,
                    prompt,
                    most,
                },
                Say {
                    to: o,
                    task: t,
                    prompt: p,
                    most: m,
                },
            ) => (to, task, most) == (o, t, m) && prompt.same(p),
            (
                Note { to, task, text },
                Note {
                    to: o,
                    task: t,
                    text: x,
                },
            ) => (to, task) == (o, t) && text.same(x),
            (Dismiss { run }, Dismiss { run: r }) => run == r,
            _ => false,
        }
    }
}

impl Same for Change {
    fn same(&self, other: &Self) -> bool {
        use Change::{Answered, Asked, Found, Joined, Left, Noted, Silent, Unanswered, Written};
        match (self, other) {
            (Joined { run }, Joined { run: r })
            | (Left { run }, Left { run: r })
            | (Silent { run }, Silent { run: r }) => run == r,
            (
                Asked {
                    ask,
                    command,
                    outcome,
                },
                Asked {
                    ask: a,
                    command: c,
                    outcome: o,
                },
            ) => (ask, outcome) == (a, o) && command.same(c),
            (Answered { ask, said }, Answered { ask: a, said: s }) => ask == a && said.same(s),
            (Unanswered { ask, why }, Unanswered { ask: a, why: w }) => ask == a && why.same(w),
            (Written { ask, how }, Written { ask: a, how: h }) => (ask, how) == (a, h),
            (Noted { ask, how }, Noted { ask: a, how: h }) => (ask, how) == (a, h),
            (Found { place }, Found { place: p }) => place == p,
            _ => false,
        }
    }
}

impl Same for Entry {
    fn same(&self, other: &Self) -> bool {
        self.at == other.at && self.change.same(&other.change)
    }
}

/// Barriers that differ from the first in one part each.
fn barriers() -> [Barrier; 3] {
    [barrier(1, 1), barrier(2, 1), barrier(1, 2)]
}

/// Starts that differ from the first in one part each.
fn runs() -> [Incarnation; 4] {
    [
        start(1, "ada", 1),
        start(2, "ada", 1),
        start(1, "bea", 1),
        start(1, "ada", 2),
    ]
}

/// The same for asks.
fn asks() -> [AskId; 4] {
    let ada = Author::Agent(start(1, "ada", 1));
    [
        id(&operator(1), 1),
        id(&operator(2), 1),
        id(&ada, 1),
        id(&operator(1), 2),
    ]
}

/// The same for lineages, each on two values.
fn parcels<T: Clone>(values: [T; 2]) -> Vec<Parcel<T>> {
    use DataClassification::{Internal, Public};
    use Integrity::{Trusted, Untrusted};
    let web = Sources::from(SourceName::new("web").unwrap());
    let lineages = [
        Lineage::PRISTINE,
        Lineage::new(Internal, Trusted, Sources::EMPTY),
        Lineage::new(Public, Untrusted, Sources::EMPTY),
        Lineage::new(Public, Trusted, web),
        Lineage::new(Public, Trusted, Sources::ALL),
    ];
    let closed = lineages.iter().flat_map(|lineage| {
        let values = values.clone();
        values.map(|value| Parcel::new(lineage.clone(), value))
    });
    closed.collect()
}

/// They differ in one part of the name each.
fn tasks() -> [TaskId; 3] {
    [task(1, 1), task(1, 2), task(2, 1)]
}

/// All different, and every part of every variant differs between some two that are the same otherwise.
fn commands() -> Vec<Command> {
    let titles = parcels(["one", "two"].map(|text| TaskTitle::new(text).unwrap()));
    let mut all: Vec<_> = titles
        .into_iter()
        .map(|title| Command::Enqueue { title })
        .collect();
    for prompt in parcels(["one", "two"].map(|text| Prompt::new(text).unwrap())) {
        let say = |to, task, most| {
            let (prompt, most) = (prompt.clone(), Units::new(most));
            Command::Say {
                to,
                task,
                prompt,
                most,
            }
        };
        all.extend(runs().map(|to| say(to, None, 0)));
        let ada = || start(1, "ada", 1);
        all.push(say(ada(), None, 1));
        all.extend(tasks().map(|task| say(ada(), Some(task), 0)));
        let note = |to, task| {
            let text = prompt.clone();
            Command::Note { to, task, text }
        };
        all.extend(runs().map(|to| note(to, None)));
        all.extend(tasks().map(|task| note(ada(), Some(task))));
    }
    for contents in parcels(["one", "two"].map(|text| Contents::new(text).unwrap())) {
        let write = |task, place, seen| {
            let (place, contents) = (file(place), contents.clone());
            Command::Write {
                task,
                place,
                seen,
                contents,
            }
        };
        let revisions = [revision(1, 0), revision(2, 0), revision(1, 1)];
        all.extend(revisions.map(|seen| write(task(1, 1), "src", Some(seen))));
        all.push(write(task(1, 1), "docs", None));
        all.extend(tasks().map(|task| write(task, "src", None)));
    }
    for task in tasks() {
        for scopes in [&[][..], &["src"], &["docs"]] {
            all.extend(runs().map(|run| claim(&run, task, scopes)));
        }
        let ends = [TaskEnd::Completed, TaskEnd::Failed, TaskEnd::Cancelled];
        all.extend(ends.map(|how| Command::Finish { task, how }));
    }
    all.extend(barriers().map(|barrier| Command::Clear { barrier }));
    all.extend(runs().map(|run| Command::Dismiss { run }));
    all
}

fn dones() -> Vec<Done> {
    let mut all = vec![
        Done::Claimed,
        Done::UnderWay,
        Done::Finished,
        Done::Cleared,
        Done::Dismissed,
    ];
    all.extend(tasks().map(|task| Done::Enqueued { task }));
    all
}

fn refusals() -> Vec<Refusal> {
    let mut all = vec![
        Refusal::Busy,
        Refusal::Changed,
        Refusal::NotYours,
        Refusal::Unknown,
        Refusal::Full,
        Refusal::Spent,
        Refusal::Unsupported,
    ];
    all.extend(runs().map(|run| Refusal::Ended { run }));
    all.extend([(1, 2), (1, 3), (3, 2)].map(|(asked, now)| {
        let (asked, now) = (at(asked), at(now));
        Refusal::OtherHistory { asked, now }
    }));
    all.extend(barriers().map(|barrier| Refusal::Quarantined { barrier }));
    for task in tasks() {
        all.extend([
            Refusal::NotNow { task },
            Refusal::Finished { task },
            Refusal::NotLeased { task },
            Refusal::Held { task },
        ]);
    }
    all
}

fn unheards() -> Vec<Unheard> {
    let mut all = vec![Unheard::NotYours];
    for run in runs() {
        let same = run.clone();
        all.extend([Unheard::Ended { run }, Unheard::Unknown { run: same }]);
    }
    for (one, other) in [(1, 2), (1, 3), (3, 2)] {
        let (asked, now) = (at(one), at(other));
        let (key, highest) = (Key::new(one), Key::new(other));
        all.extend([
            Unheard::OtherHistory { asked, now },
            Unheard::KeySpent { key, highest },
        ]);
    }
    for key in [1, 2].map(Key::new) {
        all.extend([Unheard::KeyReused { key }, Unheard::Unused { key }]);
    }
    all
}

fn text_errors() -> Vec<TextError> {
    let mut all = vec![
        TextError::Blank,
        TextError::NotOneLine,
        TextError::HiddenCharacter,
        TextError::NotUtf8,
    ];
    all.extend([(2, 1), (3, 1), (3, 2)].map(|(len, max)| TextError::TooLong { len, max }));
    all.extend(["T1", "E1"].map(|like| TextError::NotAName { like }));
    all
}

fn changes() -> Vec<Change> {
    let mut all = Vec::new();
    for run in runs() {
        let run = || run.clone();
        all.extend([
            Change::Joined { run: run() },
            Change::Left { run: run() },
            Change::Silent { run: run() },
        ]);
    }
    // What a `Say` ends with.
    for ask in asks() {
        let [nothing, little] = [0, 1].map(|cost| Some(Units::new(cost)));
        let [one, two] = ["one", "two"].map(|text| Answer::new(text).unwrap());
        let said = [(one.clone(), nothing), (one.clone(), little)];
        let answers = parcels([(one, None), (two, None)]).into_iter();
        let answers = answers.chain(said.map(|said| Parcel::new(Lineage::PRISTINE, said)));
        all.extend(answers.map(|said| {
            let ask = ask.clone();
            Change::Answered { ask, said }
        }));
        let whys = [
            (Silence::Failed, None),
            (Silence::Late, None),
            (Silence::NotSent, nothing),
            (Silence::NotSent, little),
        ];
        let silences = parcels([Silence::NotSent, Silence::Unusable].map(|why| (why, None)));
        let silences = silences.into_iter();
        let silences = silences.chain(whys.map(|why| Parcel::new(Lineage::PRISTINE, why)));
        all.extend(silences.map(|why| {
            let ask = ask.clone();
            Change::Unanswered { ask, why }
        }));
    }
    for ask in asks() {
        for command in [enqueue("one"), enqueue("two")] {
            for outcome in [Ok(Done::UnderWay), Ok(Done::Cleared), Err(Refusal::Busy)] {
                let (ask, command) = (ask.clone(), command.clone());
                all.push(Change::Asked {
                    ask,
                    command,
                    outcome,
                });
            }
        }
    }
    all.extend(["src", "docs"].map(|place| Change::Found { place: file(place) }));
    let unknown = barriers().map(|barrier| WriteEnd::Unknown { barrier });
    for how in [WriteEnd::Landed, WriteEnd::Untouched]
        .into_iter()
        .chain(unknown)
    {
        all.extend(asks().map(|ask| Change::Written { ask, how }));
    }
    for how in [NoteEnd::Given, NoteEnd::Unknown] {
        all.extend(asks().map(|ask| Change::Noted { ask, how }));
    }
    all
}

/// Holds if each of `all`, which are all different, is the same as what is built from its parts and as nothing else.
fn each_is_itself_only<T: Rebuild + Debug>(all: &[T], same: fn(&T, &T) -> bool) {
    let again: Vec<T> = all.iter().map(T::rebuild).collect();
    for (one, word) in all.iter().enumerate() {
        for (other, rebuilt) in again.iter().enumerate() {
            assert_eq!(same(word, rebuilt), one == other, "{word:?} {rebuilt:?}");
        }
    }
}

#[test]
fn g7_every_word_can_be_taken_apart_and_built_again() {
    each_is_itself_only(&commands(), Command::same);
    each_is_itself_only(&dones(), Done::eq);
    each_is_itself_only(&refusals(), Refusal::eq);
    each_is_itself_only(&unheards(), Unheard::eq);
    each_is_itself_only(&changes(), Change::same);
    each_is_itself_only(&asks(), AskId::eq);
    each_is_itself_only(&text_errors(), TextError::eq);
    let entry = |count, run| Entry::new(revision(1, count), Change::Joined { run });
    let [one, other, ..] = runs();
    let entries = [entry(1, one.clone()), entry(2, one), entry(1, other)];
    each_is_itself_only(&entries, Entry::same);
    each_is_itself_only(&[Gap::new()], Gap::eq);
}

#[derive(Clone, Debug, PartialEq)]
enum Task {
    Free,
    /// By whom, and where they may write.
    Taken(Incarnation, ScopeSet),
    Over,
}

impl Task {
    fn holder(&self) -> Option<&Incarnation> {
        match self {
            Self::Taken(holder, _) => Some(holder),
            Self::Free | Self::Over => None,
        }
    }

    /// Why nothing that needs it in another state is done.
    fn refuses(&self, task: TaskId) -> Refusal {
        match self {
            Self::Over => Refusal::Finished { task },
            Self::Free | Self::Taken(..) => Refusal::NotNow { task },
        }
    }
}

/// A word that is kept, and that two engines can be compared by.
#[derive(Clone, Debug)]
struct Kept<T>(T);

impl<T: Same> PartialEq for Kept<T> {
    fn eq(&self, other: &Self) -> bool {
        self.0.same(&other.0)
    }
}

/// A `Say` whose end was not told yet.
#[derive(Clone, Debug, PartialEq)]
struct OpenSay {
    ask: AskId,
    to: Incarnation,
    task: Option<TaskId>,
    /// What is held for it.
    most: Units,
}

/// A `Note` whose end was not told yet.
#[derive(Clone, Debug, PartialEq)]
struct OpenNote {
    ask: AskId,
    to: Incarnation,
    /// The entry that has it.
    at: Revision,
    /// Whether that start got this entry, because it watched.
    is_given: bool,
}

/// A `Write` whose end was not told yet.
#[derive(Clone, Debug)]
struct OpenWrite {
    ask: AskId,
    place: ScopePath,
    /// What the file has to be for it to land.
    stamp: Option<u64>,
    contents: Parcel<Contents>,
}

impl PartialEq for OpenWrite {
    fn eq(&self, other: &Self) -> bool {
        let known = (&self.ask, &self.place, self.stamp);
        known == (&other.ask, &other.place, other.stamp) && self.contents.same(&other.contents)
    }
}

/// All spellings of a path that differ only in letter case are one file, as they are on many disks and for a lease.
fn one_name(place: &ScopePath) -> String {
    place.as_str().to_ascii_lowercase()
}

/// The files, by that name. Others can change them too, and nobody tells the engine.
#[derive(Clone, Debug, Default, PartialEq)]
struct Store {
    /// How many changes there were in all. Each file has the number of its last one, as a disk has a time.
    changes: u64,
    files: BTreeMap<String, (u64, Vec<u8>)>,
}

impl Store {
    /// Which change made the file what it is, or `None` if it is not there.
    fn stamp(&self, place: &ScopePath) -> Option<u64> {
        self.read(place).map(|(stamp, _)| *stamp)
    }

    fn read(&self, place: &ScopePath) -> Option<&(u64, Vec<u8>)> {
        self.files.get(&one_name(place))
    }

    /// Changes the file, or removes it. Returns the number of that change, for a file that is there now.
    fn put(&mut self, place: &ScopePath, bytes: Option<&[u8]>) -> Option<u64> {
        let name = one_name(place);
        if bytes.is_some() || self.files.contains_key(&name) {
            self.changes += 1;
        }
        match bytes {
            Some(bytes) => self.files.insert(name, (self.changes, bytes.to_vec())),
            None => self.files.remove(&name),
        };
        bytes.map(|_| self.changes)
    }
}

/// What the engine has seen of the files, reckoned from the store and not from its entries. The checks go by this.
#[derive(Clone, Debug, Default, PartialEq)]
struct Witness {
    /// How each was when the engine last looked, and the revision that stands for that. Without those that it has
    /// forgotten.
    files: BTreeMap<String, (Option<u64>, Revision)>,
    /// Every revision that stood for one of those.
    forgotten: BTreeSet<Revision>,
    /// Which `Landed` has to be the last for each, and which `Found`.
    landed: BTreeMap<String, Revision>,
    found: BTreeMap<String, Revision>,
    /// Which entries with a note the start got that they are for.
    given: BTreeSet<Revision>,
}

impl Witness {
    /// The engine sees the file while the history stands at `now`. Returns where it stands then.
    fn look(&mut self, place: &ScopePath, stamp: Option<u64>, now: Revision) -> Revision {
        let name = one_name(place);
        let known = self.files.get(&name).copied();
        let has_to_tell = match known {
            Some((last, _)) => last != stamp,
            // It may have told this revision for another state.
            None => self.forgotten.contains(&now),
        };
        if has_to_tell {
            let at = Revision::new(now.epoch(), now.count() + 1);
            self.found.insert(name.clone(), at);
            self.files.insert(name, (stamp, at));
            return at;
        }
        self.files
            .insert(name, (stamp, known.map_or(now, |(_, at)| at)));
        now
    }

    fn follow(&mut self, before: &Toy, message: &Message) {
        let now = before.revision();
        match message {
            Read(place) => {
                let place = file(place);
                self.look(&place, before.store.stamp(&place), now);
            }
            Carry(ask, part, is_heard) => {
                let mut writes = before.writes.iter();
                let Some(write) = writes.find(|write| write.ask == *ask) else {
                    return;
                };
                let stamp = before.store.stamp(&write.place);
                let now = self.look(&write.place, stamp, now);
                if stamp == write.stamp && (part, is_heard) == (&Part::All, &true) {
                    let (name, stamp) = (one_name(&write.place), before.store.changes + 1);
                    let at = Revision::new(now.epoch(), now.count() + 1);
                    self.landed.insert(name.clone(), at);
                    self.files.insert(name, (Some(stamp), at));
                }
            }
            Forget => {
                for (name, (stamp, at)) in core::mem::take(&mut self.files) {
                    let mut writes = before.writes.iter();
                    if writes.any(|write| one_name(&write.place) == name) {
                        self.files.insert(name, (stamp, at));
                    } else {
                        self.forgotten.insert(at);
                    }
                }
            }
            _ => {}
        }
    }
}

/// How much of a write the store does.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Part {
    All,
    Half,
    Nothing,
}

/// What a client finds out about a command that went unheard.
#[derive(Clone, Debug, PartialEq)]
enum Found {
    Came(Outcome),
    NothingWasDone,
    NothingTells,
}

/// As little of an engine as it takes to act out the words, and the store that it writes to.
#[derive(Clone, Debug, Default, PartialEq)]
struct Toy {
    /// How often it has started over.
    restarts: u64,
    live: BTreeMap<AgentId, Incarnation>,
    /// The last join under each name. It has a key as well, from a sequence of the name.
    joins: BTreeMap<AgentId, (Key, Incarnation)>,
    /// The last command of each author, and what came of it. There is no room for another.
    outcomes: HashMap<Author, (Key, Kept<Command>, Outcome)>,
    // The number of each of these is its place. None is ever removed.
    tasks: Vec<Task>,
    /// What each shuts, until it is cleared.
    barriers: Vec<Option<PathScope>>,
    /// Which command each task is from.
    origins: Vec<(AskId, Kept<Command>)>,
    says: Vec<OpenSay>,
    writes: Vec<OpenWrite>,
    notes: Vec<OpenNote>,
    /// The state of each file that it knows: the stamp in the store, and the revision that stands for it.
    known: BTreeMap<String, (Option<u64>, Revision)>,
    /// The highest revision that stood for a file that it has forgotten.
    last_forgotten: Option<Revision>,
    store: Store,
    /// The lineage of all that may have come into each file, because a file has none. It outlasts a history.
    lineages: BTreeMap<String, Lineage>,
    /// The lineage of all that each agent has read, been told, and answered. It outlasts a history too.
    had_read: BTreeMap<AgentId, Lineage>,
    /// How much it may spend in all, if there is a limit, and how much it has spent.
    budget: Option<u64>,
    spent: u128,
    /// How many entries it keeps, if not all.
    room: Option<usize>,
    /// How many of the first entries nobody gets any more. They are still in `history`, for the checks.
    forgotten: usize,
    history: Vec<Kept<Entry>>,
    /// Not the engine's, as the store is not.
    witness: Witness,
}

/// How many writes can be under way at once, and how many notes.
const MOST_WRITES: usize = 2;
const MOST_NOTES: usize = 2;

/// Adds the next one and returns its number.
fn add<T>(all: &mut Vec<T>, one: T) -> NonZeroU64 {
    all.push(one);
    at(all.len() as u64)
}

/// Where the one with that number is, or `None` if no machine like this one can have so many.
fn index(number: u64) -> Option<usize> {
    usize::try_from(number).ok()?.checked_sub(1)
}

fn nth<T>(all: &mut [T], number: u64) -> Result<&mut T, Refusal> {
    index(number)
        .and_then(|at| all.get_mut(at))
        .ok_or(Refusal::Unknown)
}

/// The lineage of the text in it, if it has one.
fn lineage_of_text(command: &Command) -> Option<&Lineage> {
    match command {
        Command::Enqueue { title } => Some(title.lineage()),
        Command::Say { prompt, .. } => Some(prompt.lineage()),
        Command::Note { text, .. } => Some(text.lineage()),
        Command::Write { contents, .. } => Some(contents.lineage()),
        _ => None,
    }
}

/// Whether the start and the task can be had. If neither can, it says the one that is gone for good.
fn both(one: Result<(), Refusal>, other: Result<(), Refusal>) -> Result<(), Refusal> {
    match (&one, &other) {
        (Err(why), Err(for_good)) if for_good.is_over() && !why.is_over() => other,
        _ => one.and(other),
    }
}

/// Says of a start or a history that a command names what was said of one that asks.
fn named(why: Unheard) -> Refusal {
    match why {
        Unheard::Ended { run } => Refusal::Ended { run },
        Unheard::OtherHistory { asked, now } => Refusal::OtherHistory { asked, now },
        _ => Refusal::Unknown,
    }
}

impl Toy {
    fn now(&self) -> GangEpoch {
        at(self.restarts + 1)
    }

    /// Starts over, in this life of the gang. Nothing is left of what it knew, also not which writes are under way. So
    /// it begins with a barrier over every place.
    fn start_over(&mut self, epoch: GangEpoch) {
        if epoch > self.now() {
            *self = Self {
                restarts: epoch.number().get() - 1,
                barriers: vec![Some(PathScope::Root)],
                // What was held may have been spent.
                spent: self.spent_or_held(),
                store: core::mem::take(&mut self.store),
                lineages: core::mem::take(&mut self.lineages),
                had_read: core::mem::take(&mut self.had_read),
                // These two were given to it.
                budget: self.budget,
                room: self.room,
                ..Self::default()
            };
        }
    }

    fn is_now(&self, asked: GangEpoch) -> Result<(), Unheard> {
        let now = self.now();
        if asked == now {
            Ok(())
        } else {
            Err(Unheard::OtherHistory { asked, now })
        }
    }

    /// Looks the task up, if it is one of this history.
    fn task(&mut self, task: TaskId) -> Result<&mut Task, Refusal> {
        self.is_now(task.epoch()).map_err(named)?;
        nth(&mut self.tasks, task.number().get())
    }

    fn is_there(&self, run: &Incarnation) -> Result<(), Unheard> {
        self.is_now(run.epoch())?;
        let last = self.joins.get(run.agent()).map(|(_, last)| last);
        let run = run.clone();
        if self.live.get(run.agent()) == Some(&run) {
            Ok(())
        } else if last.is_some_and(|last| run <= *last) {
            Err(Unheard::Ended { run })
        } else {
            Err(Unheard::Unknown { run })
        }
    }

    /// Where the history stands.
    fn revision(&self) -> Revision {
        Revision::new(self.now(), self.history.len() as u64)
    }

    /// Wider than `Units`, so that no sum of those comes round to a small one.
    fn spent_or_held(&self) -> u128 {
        let held = self.says.iter().map(|say| u128::from(say.most.get()));
        self.spent + held.sum::<u128>()
    }

    /// Returns where the history stands then.
    fn enter(&mut self, change: Change) -> Revision {
        let at = Revision::new(self.now(), self.revision().count() + 1);
        self.history.push(Kept(Entry::new(at, change)));
        let room = self.room.unwrap_or(usize::MAX);
        self.forgotten = self.forgotten.max(self.history.len().saturating_sub(room));
        // When a start is over, so is what was noted for it.
        if let Some(over) = (self.notes.iter()).position(|note| self.is_there(&note.to).is_err()) {
            self.ends_note(over, NoteEnd::Unknown);
        }
        at
    }

    fn ends_note(&mut self, number: usize, how: NoteEnd) {
        let OpenNote { ask, .. } = self.notes.remove(number);
        self.enter(Change::Noted { ask, how });
    }

    /// Whoever is over gets nothing. Returns the first entry after that point, if there is one.
    fn watch(&mut self, by: Option<&Author>, from: Revision) -> Watched {
        match by {
            Some(Author::Agent(run)) => self.is_there(run)?,
            Some(by) => self.is_now(by.epoch())?,
            None => {}
        }
        let is_theirs = |note: &OpenNote| by == Some(&Author::Agent(note.to.clone()));
        // It got these, and goes on from there. A point that lies ahead is nowhere.
        if from.epoch() == self.now() && from <= self.revision() {
            let has = |note: &OpenNote| is_theirs(note) && note.is_given && note.at <= from;
            while let Some(number) = self.notes.iter().position(has) {
                self.ends_note(number, NoteEnd::Given);
            }
        }
        let next = self.after(from).map(|entries| entries.first());
        let next = next.map(|entry| entry.map(|Kept(entry)| entry.at));
        for note in &mut self.notes {
            note.is_given |= is_theirs(note) && next == Ok(Some(note.at));
        }
        Ok(next)
    }

    /// The entries after that point.
    fn after(&self, from: Revision) -> Result<&[Kept<Entry>], Gap> {
        let at = usize::try_from(from.count()).map_err(|_| Gap::new())?;
        let is_kept = from.epoch() == self.now() && at >= self.forgotten;
        let entries = self.history.get(at..);
        entries.filter(|_| is_kept).ok_or(Gap::new())
    }

    /// What a client finds out about a command that went unheard. It stood at `from` before it first asked, and opens
    /// what it compares.
    fn look_for(&self, from: Revision, ask: &AskId, command: &Command) -> Found {
        // Another program of the operator may have used the key for something else.
        let is_it = |a: &AskId, other: &Command| a == ask && other.same(command);
        if let Ok(entries) = self.after(from) {
            let outcome = entries.iter().find_map(|entry| match &entry.0.change {
                Change::Asked {
                    ask,
                    command,
                    outcome,
                } => is_it(ask, command).then_some(outcome),
                _ => None,
            });
            return outcome.map_or(Found::NothingWasDone, |outcome| {
                Found::Came(outcome.clone())
            });
        }
        // The present state shows no task that is over, so if it has none from this ask, that tells nothing.
        let mut shown = (1..).zip(self.tasks.iter().zip(&self.origins));
        let task = shown
            .find(|(_, (task, (ask, Kept(command))))| **task != Task::Over && is_it(ask, command));
        task.map_or(Found::NothingTells, |(number, _)| {
            Found::Came(Ok(Done::Enqueued {
                task: TaskId::new(self.now(), at(number)),
            }))
        })
    }

    fn join(&mut self, epoch: GangEpoch, name: &AgentId, key: Key) -> Result<Incarnation, Unheard> {
        self.is_now(epoch)?;
        let generation = match self.joins.get(name) {
            Some((last, run)) if key == *last => return Ok(run.clone()),
            Some(&(highest, _)) if key < highest => return Err(Unheard::KeySpent { key, highest }),
            Some((_, run)) => run.generation().get() + 1,
            None => 1,
        };
        let run = Incarnation::new(epoch, name.clone(), at(generation));
        if let Some(old) = self.live.get(name).cloned() {
            self.end(&old);
        }
        self.live.insert(name.clone(), run.clone());
        self.joins.insert(name.clone(), (key, run.clone()));
        self.enter(Change::Joined { run: run.clone() });
        Ok(run)
    }

    fn leave(&mut self, run: &Incarnation) -> Result<(), Unheard> {
        self.is_there(run)?;
        self.end(run);
        self.enter(Change::Left { run: run.clone() });
        Ok(())
    }

    /// Ends a start that was silent for too long. Returns whether it was still there.
    fn give_up(&mut self, run: &Incarnation) -> bool {
        let is_there = self.is_there(run).is_ok();
        if is_there {
            self.end(run);
            self.enter(Change::Silent { run: run.clone() });
        }
        is_there
    }

    /// Takes back all that the start holds. What it wrote goes on, and what was said to it can still cost something, so
    /// both stay open.
    fn end(&mut self, run: &Incarnation) {
        for task in &mut self.tasks {
            if task.holder() == Some(run) {
                *task = Task::Free;
            }
        }
        self.live.remove(run.agent());
    }

    fn ask(&mut self, ask: &AskId, command: &Command) -> Result<Outcome, Unheard> {
        let AskId { by, key } = ask.clone();
        let is_heard = match &by {
            Author::Operator { epoch } => self.is_now(*epoch),
            Author::Agent(run) => self.is_there(run),
            other => unreachable!("{other}"),
        };
        // What it still knows of this key comes first, also if whoever asks is over by now.
        match self.outcomes.get(&by) {
            Some((last, first, outcome)) if key == *last => {
                // This looks into the texts, and only the author of both hears what came of it.
                return if first.0.same(command) {
                    Ok(outcome.clone())
                } else {
                    Err(Unheard::KeyReused { key })
                };
            }
            Some(&(highest, ..)) if key < highest => {
                is_heard?;
                return Err(Unheard::KeySpent { key, highest });
            }
            _ => is_heard?,
        }
        // What somebody says descends from what they had read.
        if let (Author::Agent(run), Some(lineage)) = (&by, lineage_of_text(command)) {
            self.reads(run.agent(), lineage);
        }
        let outcome = self.decide(ask, command);
        let kept = (key, Kept(command.clone()), outcome.clone());
        self.outcomes.insert(by, kept);
        self.enter(Change::Asked {
            ask: ask.clone(),
            command: command.clone(),
            outcome: outcome.clone(),
        });
        Ok(outcome)
    }

    /// What an agent has read, its later answers descend from.
    fn reads(&mut self, agent: &AgentId, lineage: &Lineage) {
        let all = self.had_read.entry(agent.clone());
        let all = all.or_insert(Lineage::PRISTINE);
        *all = all.join(lineage);
    }

    /// Hears what a `Say` came to and what it cost. Returns whether its end was still to be told.
    fn hear(&mut self, from: &Incarnation, ask: &AskId, said: &Said) -> bool {
        let is_it = |say: &OpenSay| (&say.ask, &say.to) == (ask, from);
        let Some(place) = self.says.iter().position(is_it) else {
            return false;
        };
        let say = self.says.remove(place);
        self.reads(from.agent(), said.lineage());
        let said = said.clone().raised(&self.had_read[from.agent()]);
        // The engine may look at the cost, because it has to count it, and at whether there is an answer, because every
        // watcher is to see that.
        let mut trail = Trail::new(Lineage::PRISTINE);
        let spent = said.clone().map(|(_, spent)| spent).open(&mut trail);
        self.spent += u128::from(spent.unwrap_or(say.most).get());
        let has_task = |task: TaskId| {
            let state = index(task.number().get()).and_then(|at| self.tasks.get(at));
            state.and_then(Task::holder) == Some(from)
        };
        let is_late = self.is_there(from).is_err() || !say.task.is_none_or(has_task);
        let came = said.zip(Parcel::new(Lineage::PRISTINE, is_late));
        let came = came.map(|((said, spent), is_late)| {
            let came = said.and_then(|said| match Answer::try_from(said) {
                Err(_) => Err(Silence::Unusable),
                Ok(_) if is_late => Err(Silence::Late),
                Ok(answer) => Ok(answer),
            });
            (came, spent)
        });
        let is_there = came.clone().map(|(came, _)| came.is_ok());
        let ask = say.ask;
        self.enter(if is_there.open(&mut trail) {
            let said = came.map(|(came, spent)| (came.unwrap(), spent));
            Change::Answered { ask, said }
        } else {
            let why = came.map(|(came, spent)| (came.unwrap_err(), spent));
            Change::Unanswered { ask, why }
        });
        true
    }

    /// Goes to the store with a write. That does `part` of it, and the engine hears so or hears nothing. Returns
    /// whether the end was still to be told.
    fn carry(&mut self, ask: &AskId, part: Part, is_heard: bool) -> bool {
        let Some(at) = self.writes.iter().position(|write| write.ask == *ask) else {
            return false;
        };
        let OpenWrite {
            ask,
            place,
            stamp,
            contents,
        } = self.writes.remove(at);
        // It tells of a change that it finds here, also when the file is again as the write wants it, by being gone.
        self.look(&place);
        let how = if self.store.stamp(&place) != stamp {
            WriteEnd::Untouched
        } else {
            let bytes = contents.open(&mut Trail::new(Lineage::TOP)).into_bytes();
            let stamp = match part {
                Part::All => self.store.put(&place, Some(&bytes)),
                Part::Half => self.store.put(&place, Some(&bytes[..bytes.len() / 2])),
                Part::Nothing => None,
            };
            match part {
                Part::All if is_heard => {
                    // The write itself tells which state it made. A look at the store could find a later one.
                    let at = self.enter(Change::Written {
                        ask,
                        how: WriteEnd::Landed,
                    });
                    self.known.insert(one_name(&place), (stamp, at));
                    return true;
                }
                Part::Nothing if is_heard => WriteEnd::Untouched,
                _ => {
                    let number = add(&mut self.barriers, Some(place.clone().into()));
                    let barrier = Barrier::new(self.now(), number);
                    WriteEnd::Unknown { barrier }
                }
            }
        };
        self.enter(Change::Written { ask, how });
        true
    }

    /// Looks at a file, and tells if it does not know the state that it is in. Returns the revision that stands for it.
    fn look(&mut self, place: &ScopePath) -> Option<Revision> {
        let stamp = self.store.stamp(place);
        let at = match self.known.get(&one_name(place)) {
            Some((last, at)) if *last == stamp => *at,
            // It may have known the file once, but in no state that this revision stood for.
            None if self.last_forgotten < Some(self.revision()) => self.revision(),
            _ => self.enter(Change::Found {
                place: place.clone(),
            }),
        };
        self.known.insert(one_name(place), (stamp, at));
        stamp.map(|_| at)
    }

    /// Reads a file for somebody who may write over it later.
    fn read(&mut self, place: &ScopePath) -> Option<(Revision, Vec<u8>)> {
        let at = self.look(place)?;
        self.store.read(place).map(|(_, bytes)| (at, bytes.clone()))
    }

    /// It keeps only so many. This drops all but those in which a write is under way, for it has to tell if one of
    /// them turns out to be another.
    fn forget_files(&mut self) {
        let busy: BTreeSet<_> = self.writes.iter().map(|w| one_name(&w.place)).collect();
        let known = core::mem::take(&mut self.known).into_iter();
        let (kept, forgotten): (_, BTreeMap<_, _>) =
            known.partition(|(name, _)| busy.contains(name));
        self.known = kept;
        let forgotten = forgotten.into_values().map(|(_, at)| at);
        self.last_forgotten = forgotten.max().max(self.last_forgotten);
    }

    fn decide(&mut self, ask: &AskId, command: &Command) -> Outcome {
        let is = |run: &Incarnation| match &ask.by {
            Author::Operator { .. } => Ok(()),
            Author::Agent(asks) if asks == run => Ok(()),
            _ => Err(Refusal::NotYours),
        };
        match command {
            Command::Enqueue { .. } => {
                let number = add(&mut self.tasks, Task::Free);
                let task = TaskId::new(self.now(), number);
                self.origins.push((ask.clone(), Kept(command.clone())));
                Ok(Done::Enqueued { task })
            }
            Command::Claim { run, task, scopes } => {
                is(run)?;
                let (task, is_there) = (*task, self.is_there(run).map_err(named));
                let is_free = self.task(task).and_then(|state| match state {
                    Task::Free => Ok(()),
                    _ => Err(state.refuses(task)),
                });
                both(is_there, is_free)?;
                for (number, other) in (1..).zip(&self.tasks) {
                    if matches!(other, Task::Taken(_, leased) if leased.overlaps(scopes)) {
                        let task = TaskId::new(self.now(), at(number));
                        return Err(Refusal::Held { task });
                    }
                }
                // Whoever took it could not write there.
                self.is_open(scopes.as_slice())?;
                *self.task(task)? = Task::Taken(run.clone(), scopes.clone());
                Ok(Done::Claimed)
            }
            Command::Write {
                task,
                place,
                seen,
                contents,
            } => {
                let task = *task;
                let state = self.task(task)?;
                let Task::Taken(holder, leased) = state else {
                    return Err(state.refuses(task));
                };
                // Not the operator either. By the time that it comes, another may hold the task.
                if ask.by != Author::Agent(holder.clone()) {
                    return Err(Refusal::NotYours);
                }
                if !leased.covers(place) {
                    return Err(Refusal::NotLeased { task });
                }
                let scope = PathScope::from(place.clone());
                self.is_open(core::slice::from_ref(&scope))?;
                let mut writes = self.writes.iter();
                if writes.any(|write| scope.overlaps(&write.place.clone().into())) {
                    return Err(Refusal::Busy);
                }
                // It goes by what it knows. How it is by now shows when it goes to the store.
                let stamp = match (self.known.get(&one_name(place)), seen) {
                    (Some((Some(stamp), at)), Some(seen)) if at == seen => Some(*stamp),
                    (Some((None, _)) | None, None) => None,
                    _ => return Err(Refusal::Changed),
                };
                if self.writes.len() == MOST_WRITES {
                    return Err(Refusal::Full);
                }
                // From now on it may have landed, whether or not the engine ever hears so.
                let lineage = self.lineages.entry(one_name(place));
                let lineage = lineage.or_insert(Lineage::PRISTINE);
                *lineage = lineage.join(contents.lineage());
                let (ask, place, contents) = (ask.clone(), place.clone(), contents.clone());
                self.writes.push(OpenWrite {
                    ask,
                    place,
                    stamp,
                    contents,
                });
                Ok(Done::UnderWay)
            }
            Command::Finish { task, how } => {
                let state = self.task(*task)?;
                match (&*state, &ask.by) {
                    (Task::Taken(holder, _), _) => is(holder)?,
                    // It may have been added by mistake. Nobody can have completed it.
                    (Task::Free, Author::Operator { .. }) if *how != TaskEnd::Completed => {}
                    _ => return Err(state.refuses(*task)),
                }
                *state = Task::Over;
                Ok(Done::Finished)
            }
            Command::Say {
                to,
                task,
                prompt,
                most,
            } => {
                self.can_hear(to, *task)?;
                let all = self.spent_or_held() + u128::from(most.get());
                if self.budget.is_some_and(|budget| all > budget.into()) {
                    return Err(Refusal::Spent);
                }
                self.reads(to.agent(), prompt.lineage());
                self.says.push(OpenSay {
                    ask: ask.clone(),
                    to: to.clone(),
                    task: *task,
                    most: *most,
                });
                Ok(Done::UnderWay)
            }
            _ if matches!(ask.by, Author::Agent(_)) => Err(Refusal::NotYours),
            Command::Clear { barrier } => {
                self.is_now(barrier.epoch()).map_err(named)?;
                let shut = nth(&mut self.barriers, barrier.number().get())?;
                shut.take().ok_or(Refusal::Unknown)?;
                Ok(Done::Cleared)
            }
            Command::Dismiss { run } => {
                self.is_there(run).map_err(named)?;
                self.end(run);
                Ok(Done::Dismissed)
            }
            Command::Note { to, task, text } => {
                self.can_hear(to, *task)?;
                if self.notes.len() == MOST_NOTES {
                    return Err(Refusal::Full);
                }
                self.reads(to.agent(), text.lineage());
                let (ask, to, is_given) = (ask.clone(), to.clone(), false);
                // This is entered next.
                let at = Revision::new(self.now(), self.revision().count() + 1);
                self.notes.push(OpenNote {
                    ask,
                    to,
                    at,
                    is_given,
                });
                Ok(Done::UnderWay)
            }
            _ => Err(Refusal::Unsupported),
        }
    }

    /// Whether that start is there and holds the task that something is said for.
    fn can_hear(&mut self, to: &Incarnation, task: Option<TaskId>) -> Result<(), Refusal> {
        let is_there = self.is_there(to).map_err(named);
        let is_theirs = task.map_or(Ok(()), |task| {
            let state = self.task(task)?;
            let is_theirs = state.holder() == Some(to);
            is_theirs.then_some(()).ok_or_else(|| state.refuses(task))
        });
        both(is_there, is_theirs)
    }

    /// Refuses what a barrier shuts, if only in part.
    fn is_open(&self, scopes: &[PathScope]) -> Result<(), Refusal> {
        for (number, shut) in (1..).zip(&self.barriers) {
            let mut behind = shut
                .iter()
                .flat_map(|shut| scopes.iter().map(|it| shut.overlaps(it)));
            if behind.any(|is_behind| is_behind) {
                let barrier = Barrier::new(self.now(), at(number));
                return Err(Refusal::Quarantined { barrier });
            }
        }
        Ok(())
    }

    /// Whether that barrier is in force and shuts the file.
    fn is_shut_by(&self, barrier: Barrier, place: &ScopePath) -> bool {
        let shut = index(barrier.number().get()).and_then(|at| self.barriers.get(at)?.as_ref());
        barrier.epoch() == self.now()
            && shut.is_some_and(|shut| shut.overlaps(&place.clone().into()))
    }

    /// Which start holds each task, and where it may write.
    fn held(&self) -> Vec<Held> {
        let tasks = (1..).zip(&self.tasks);
        let held = tasks.filter_map(|(number, task)| match task {
            Task::Taken(holder, leased) => {
                let task = TaskId::new(self.now(), at(number));
                Some((task, holder.clone(), leased.clone()))
            }
            Task::Free | Task::Over => None,
        });
        held.collect()
    }

    /// The same, as whoever has all entries can say it, and the last `Landed` and the last `Found` for each file.
    fn by_entries(&self) -> (Vec<Held>, [BTreeMap<String, Revision>; 2]) {
        let (mut held, mut writes) = (Vec::<Held>::new(), HashMap::new());
        let [mut landed, mut found] = [BTreeMap::new(), BTreeMap::new()];
        for Kept(Entry { at, change, .. }) in &self.history {
            match change {
                Change::Joined { run } => held.retain(|(_, of, _)| of.agent() != run.agent()),
                Change::Left { run } | Change::Silent { run } => {
                    held.retain(|(_, of, _)| of != run)
                }
                Change::Asked {
                    ask,
                    command,
                    outcome: Ok(_),
                } => match command {
                    Command::Claim { run, task, scopes } => {
                        held.push((*task, run.clone(), scopes.clone()));
                    }
                    Command::Finish { task, .. } => held.retain(|(of, ..)| of != task),
                    Command::Dismiss { run } => held.retain(|(_, of, _)| of != run),
                    Command::Write { place, .. } => {
                        writes.insert(ask, place);
                    }
                    _ => {}
                },
                Change::Written {
                    ask,
                    how: WriteEnd::Landed,
                } => {
                    landed.insert(one_name(writes[ask]), *at);
                }
                Change::Found { place } => {
                    found.insert(one_name(place), *at);
                }
                _ => {}
            }
        }
        held.sort_by_key(|&(task, ..)| task);
        (held, [landed, found])
    }

    /// What holds at every moment, whatever got lost.
    fn check(&self) {
        let held = self.held();
        for (at, (_, holder, leased)) in held.iter().enumerate() {
            assert_eq!(self.is_there(holder), Ok(()));
            let mut others = held[..at].iter();
            assert!(!others.any(|(.., other)| other.overlaps(leased)));
        }
        // G14.
        for (at, write) in self.writes.iter().enumerate() {
            let place = PathScope::from(write.place.clone());
            let shut = self.barriers.iter().flatten();
            let others = self.writes[..at]
                .iter()
                .map(|other| other.place.clone().into());
            assert!(
                !shut
                    .cloned()
                    .chain(others)
                    .any(|other| other.overlaps(&place))
            );
        }
        // G27: nothing is noted for whoever is over.
        assert!((self.notes.iter()).all(|note| self.is_there(&note.to).is_ok()));
        // G21, and what a read tells.
        let Witness { landed, found, .. } = self.witness.clone();
        assert_eq!(self.by_entries(), (held, [landed, found]));
        assert_eq!(self.known, self.witness.files);
        // G27.
        let is_seen = |note: &OpenNote| note.is_given == self.witness.given.contains(&note.at);
        assert!(self.notes.iter().all(is_seen));
        // G19: what is under way is open or has one end, and nothing else has. G6: no start holds a task twice.
        let mut claims = BTreeSet::new();
        let says = self.says.iter().map(|say| (&say.ask, Kind::Say));
        let writes = self.writes.iter().map(|write| (&write.ask, Kind::Write));
        let notes = self.notes.iter().map(|note| (&note.ask, Kind::Note));
        let mut open: Vec<_> = says.chain(writes).chain(notes).collect();
        for Kept(Entry { change, .. }) in self.history.iter().rev() {
            match change {
                Change::Answered { ask, .. } | Change::Unanswered { ask, .. } => {
                    open.push((ask, Kind::Say));
                }
                Change::Written { ask, .. } => open.push((ask, Kind::Write)),
                Change::Noted { ask, .. } => open.push((ask, Kind::Note)),
                Change::Asked {
                    ask,
                    command,
                    outcome,
                } => {
                    let kind = match command {
                        Command::Write { .. } => Kind::Write,
                        Command::Note { .. } => Kind::Note,
                        _ => Kind::Say,
                    };
                    let ends = open.len();
                    open.retain(|end| *end != (ask, kind));
                    let is_under_way = *outcome == Ok(Done::UnderWay);
                    assert_eq!(ends - open.len(), usize::from(is_under_way), "{ask}");
                    if let (Command::Claim { run, task, .. }, Ok(_)) = (command, outcome) {
                        assert!(claims.insert((task, run)), "{run} {task}");
                    }
                }
                _ => {}
            }
        }
        assert_eq!(open, []);
    }

    /// What is in force, without the record of who asked for what, and without revisions, which count that too.
    fn state(&self) -> Self {
        let mut state = self.clone();
        state.outcomes.clear();
        state.history.clear();
        state.forgotten = 0;
        state.known.clear();
        state.witness = Witness::default();
        state
    }

    /// All of it, with the same texts everywhere.
    fn without_texts(&self) -> Self {
        let mut toy = self.clone();
        let outcomes = toy.outcomes.values_mut().map(|(_, command, _)| command);
        let origins = toy.origins.iter_mut().map(|(_, command)| command);
        for Kept(command) in outcomes.chain(origins) {
            *command = SHORT.instead(command);
        }
        for Kept(entry) in &mut toy.history {
            match &mut entry.change {
                Change::Asked { command, .. } => *command = SHORT.instead(command),
                Change::Answered { said, .. } => {
                    *said = said
                        .clone()
                        .map(|(_, spent)| (Answer::new("").unwrap(), spent));
                }
                _ => {}
            }
        }
        for write in &mut toy.writes {
            write.contents = write.contents.clone().map(|_| (SHORT.contents)());
        }
        for (_, bytes) in toy.store.files.values_mut() {
            bytes.clear();
        }
        toy
    }

    /// How many entries one gets from each place on, or that there is a gap.
    fn counts_after_each(&self) -> Vec<Result<usize, Gap>> {
        let places = 0..=self.revision().count() + 1;
        let after = |count| self.after(Revision::new(self.now(), count));
        places.map(|count| after(count).map(<[_]>::len)).collect()
    }

    fn take(&mut self, message: &Message) -> Reply {
        match message {
            StartOver(epoch) => {
                self.start_over(at(*epoch));
                Reply::Nothing
            }
            Join(epoch, name, key) => {
                Reply::Joined(self.join(at(*epoch), &agent(name), Key::new(*key)))
            }
            Leave(run) => Reply::Left(self.leave(run)),
            GiveUp(run) => Reply::Heard(self.give_up(run)),
            Ask(ask, command) => Reply::Asked(self.ask(ask, command)),
            Bring(from, ask, said) => Reply::Heard(self.hear(from, ask, said)),
            Carry(ask, part, is_heard) => Reply::Heard(self.carry(ask, *part, *is_heard)),
            Read(place) => Reply::Read(self.read(&file(place))),
            Watch(by, from) => Reply::Watched(self.watch(by.as_ref(), *from)),
            Forget => {
                self.forget_files();
                Reply::Nothing
            }
            Put(place, bytes) => {
                let _ = self.store.put(&file(place), bytes.as_deref());
                Reply::Nothing
            }
        }
    }

    /// Delivers it and sees to what holds for every message.
    fn deliver(&mut self, message: &Message) -> Reply {
        let before = self.clone();
        let reply = self.take(message);
        self.witness.follow(&before, message);
        // G27: only a start that watches gets what is noted for it.
        let mut watches = None;
        if let (Watch(Some(Author::Agent(run)), from), Reply::Watched(Ok(next))) = (message, &reply)
        {
            watches = Some((run, *from));
            let is_for_them = |at: &Revision| match &self.history[at.count() as usize - 1].0.change
            {
                Change::Asked {
                    command: Command::Note { to, .. },
                    outcome: Ok(_),
                    ..
                } => to == run,
                _ => false,
            };
            let given = next.iter().flatten().copied().filter(is_for_them);
            self.witness.given.extend(given);
        }
        self.sees_to_notes(&before, watches);
        // G20: what goes unheard does nothing, and exactly one entry has the outcome.
        if reply.unheard().is_some() {
            assert_eq!(*self, before, "{message:?}");
        }
        if let (Ask(id, asked), Reply::Asked(Ok(came))) = (message, &reply) {
            let has_it = |Kept(entry): &&Kept<Entry>| match &entry.change {
                Change::Asked {
                    ask,
                    command,
                    outcome,
                } if ask == id => {
                    assert!(outcome == came && command.same(asked), "{id}");
                    true
                }
                _ => false,
            };
            assert_eq!(self.history.iter().filter(has_it).count(), 1, "{id}");
        }
        let is_new = self.history.len() > before.history.len();
        match (message, &reply) {
            // G6: it is under way only for the start that holds the task.
            (Ask(ask, Command::Write { task, place, .. }), Reply::Asked(Ok(Ok(_)))) if is_new => {
                let mut held = before.held().into_iter();
                assert!(
                    held.any(|(of, run, leased)| of == *task
                        && ask.by == Author::Agent(run)
                        && leased.covers(place)),
                    "{message:?}"
                );
            }
            // G14: whoever is turned away learns what to clear.
            (
                Ask(_, Command::Write { place, .. }),
                Reply::Asked(Ok(Err(Refusal::Quarantined { barrier }))),
            ) if is_new => assert!(self.is_shut_by(*barrier, place), "{barrier} {place}"),
            // G14: and so does whoever hears how it ended.
            (Carry(id, ..), Reply::Heard(true)) => {
                let mut writes = before.writes.iter();
                let write = writes.find(|write| write.ask == *id).unwrap();
                match &self.history.last().unwrap().0.change {
                    Change::Written { ask, how } if ask == id => {
                        if let WriteEnd::Unknown { barrier } = how {
                            assert!(self.is_shut_by(*barrier, &write.place), "{barrier} {id}");
                        }
                    }
                    other => panic!("{other:?}"),
                }
            }
            // G19: all that the end tells has one lineage.
            (Bring(from, id, said), Reply::Heard(true)) => {
                let mut entries = self.history.iter();
                let prompt = entries.find_map(|Kept(entry)| match &entry.change {
                    Change::Asked {
                        ask,
                        command: Command::Say { prompt, .. },
                        ..
                    } if ask == id => Some(prompt.lineage()),
                    _ => None,
                });
                let is = match &entries.last().unwrap().0.change {
                    Change::Answered { said, .. } => said.lineage(),
                    Change::Unanswered { why, .. } => why.lineage(),
                    other => panic!("{other:?}"),
                };
                let lineage = prompt.unwrap().join(said.lineage());
                let lineage = lineage.join(&before.had_read[from.agent()]);
                assert_eq!(is, &lineage, "{id}");
            }
            _ => {}
        }
        self.check();
        reply
    }

    /// G27, reckoned from what each start got and not from what the engine has kept in mind. Each note that has ended
    /// just now was given to the start that watches now, which got the entry before and is past it. Or that start is
    /// over. And none stays open for which that is so.
    fn sees_to_notes(&self, before: &Self, watches: Option<(&Incarnation, Revision)>) {
        let is_given = |note: &OpenNote| {
            let is_past = |(run, from): (&Incarnation, Revision)| {
                let is_here = from.epoch() == before.now() && from <= before.revision();
                *run == note.to && is_here && note.at <= from
            };
            watches.is_some_and(is_past) && before.witness.given.contains(&note.at)
        };
        for note in before.notes.iter().filter(|note| is_given(note)) {
            assert!(
                self.notes.iter().all(|open| open.ask != note.ask),
                "{}",
                note.ask
            );
        }
        for Kept(entry) in self.history.iter().skip(before.history.len()) {
            let Change::Noted { ask, how } = &entry.change else {
                continue;
            };
            let mut notes = before.notes.iter();
            let note = notes.find(|note| note.ask == *ask).unwrap();
            assert_eq!(is_given(note), *how == NoteEnd::Given, "{ask}");
            let is_over = self.is_there(&note.to).is_err();
            assert_eq!(is_over, *how == NoteEnd::Unknown, "{ask}");
        }
    }
}

/// What has an end of its own.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Kind {
    Say,
    Write,
    Note,
}

/// Where the next entry stands, if there is one by now.
type Watched = Result<Result<Option<Revision>, Gap>, Unheard>;

/// Who holds a task, and where they may write.
type Held = (TaskId, Incarnation, ScopeSet);

/// An answer, or why there is none, and what it cost, with the lineage of all that the agent has read.
type Said = Parcel<(Result<String, Silence>, Option<Units>)>;

#[derive(Clone, Debug)]
enum Message {
    /// The engine starts over, in this life of the gang.
    StartOver(u64),
    /// The calls of the service have no word here. This one names the history too.
    Join(u64, &'static str, u64),
    Leave(Incarnation),
    /// Nothing was heard of that start for too long.
    GiveUp(Incarnation),
    Ask(AskId, Command),
    /// What came of the `Say` with that name, to that start.
    Bring(Incarnation, AskId, Said),
    /// The engine goes to the store with that write. The store does a part of it, and the engine hears so or does not.
    Carry(AskId, Part, bool),
    /// This is a call of the service too.
    Read(&'static str),
    /// And this, by one of the gang or by nobody. It does not wait, and gives the next entry if there is one.
    Watch(Option<Author>, Revision),
    /// The engine forgets all files that it can.
    Forget,
    /// Somebody changes or removes a file without asking the engine.
    Put(&'static str, Option<Vec<u8>>),
}

use Message::{Ask, Bring, Carry, Forget, GiveUp, Join, Leave, Put, Read, StartOver, Watch};

impl Message {
    /// Whether this one, which got `reply`, makes it too late for `other`.
    fn overtakes(&self, reply: &Reply, other: &Self) -> bool {
        let is_later = match (self, other) {
            (StartOver(now), Join(epoch, ..)) => now > epoch,
            (StartOver(now), Ask(ask, _) | Carry(ask, ..)) => *now > ask.by.epoch().number().get(),
            (StartOver(now), Watch(Some(by), _)) => *now > by.epoch().number().get(),
            (StartOver(now), Leave(run) | GiveUp(run) | Bring(run, ..)) => {
                *now > run.epoch().number().get()
            }
            (Join(now, name, key), Join(epoch, late, spent)) => {
                now == epoch && name == late && key > spent
            }
            (Ask(ask, _), Ask(late, _)) => ask.by == late.by && ask.key > late.key,
            _ => false,
        };
        let is_from_who_is_over = match other {
            Leave(run) | GiveUp(run) | Watch(Some(Author::Agent(run)), _) => self.ends(reply, run),
            Ask(ask, _) => matches!(&ask.by, Author::Agent(run) if self.ends(reply, run)),
            _ => false,
        };
        // What went unheard uses no key.
        is_from_who_is_over || is_later && reply.unheard().is_none()
    }

    /// Whether this one, which got `reply`, ends that start.
    fn ends(&self, reply: &Reply, of: &Incarnation) -> bool {
        match (self, reply) {
            (Join(..), Reply::Joined(Ok(next))) => next.agent() == of.agent() && next > of,
            (Leave(run), Reply::Left(Ok(()))) | (GiveUp(run), Reply::Heard(true)) => run == of,
            (Ask(_, Command::Dismiss { run }), Reply::Asked(Ok(Ok(_)))) => run == of,
            _ => false,
        }
    }

    /// Whether it was taken up, so that a copy is one too many. To do some of these again is another act.
    fn is_done(&self, reply: &Reply) -> bool {
        let is_act = matches!(self, Read(_) | Watch(..) | Forget | Put(..));
        !is_act && reply.unheard().is_none() && *reply != Reply::Heard(false)
    }
}

#[derive(Clone, Debug, PartialEq)]
enum Reply {
    Nothing,
    Joined(Result<Incarnation, Unheard>),
    Left(Result<(), Unheard>),
    Asked(Result<Outcome, Unheard>),
    /// Whether anything came of it.
    Heard(bool),
    Read(Option<(Revision, Vec<u8>)>),
    Watched(Watched),
}

impl Reply {
    /// Why it went unheard, if it did.
    fn unheard(&self) -> Option<&Unheard> {
        match self {
            Self::Joined(Err(why))
            | Self::Left(Err(why))
            | Self::Asked(Err(why))
            | Self::Watched(Err(why)) => Some(why),
            _ => None,
        }
    }

    /// Whether a copy may get this instead of what the first one got.
    fn is_too_late(&self) -> bool {
        let is_too_late = |why: &Unheard| why.is_over() || matches!(why, Unheard::KeySpent { .. });
        *self == Self::Heard(false) || self.unheard().is_some_and(is_too_late)
    }

    fn without_text(mut self) -> Self {
        if let Self::Read(Some((_, bytes))) = &mut self {
            bytes.clear();
        }
        self
    }
}

/// Other texts to put in the place of those that are there, each with the same lineage.
struct Texts {
    title: fn() -> TaskTitle,
    prompt: fn() -> Prompt,
    answer: fn() -> String,
    contents: fn() -> Contents,
}

const SHORT: Texts = Texts {
    title: || TaskTitle::new("x").unwrap(),
    prompt: || Prompt::new("x").unwrap(),
    answer: String::new,
    contents: || Contents::new("").unwrap(),
};

const LONG: Texts = Texts {
    title: || TaskTitle::new("x".repeat(TaskTitle::MAX_BYTES)).unwrap(),
    prompt: || Prompt::new("x".repeat(Prompt::MAX_BYTES)).unwrap(),
    answer: || "x".repeat(Answer::MAX_BYTES),
    contents: || Contents::new(vec![0; Contents::MAX_BYTES]).unwrap(),
};

impl Texts {
    fn instead(&self, command: &Command) -> Command {
        let mut command = command.clone();
        match &mut command {
            Command::Enqueue { title } => {
                *title = Parcel::new(title.lineage().clone(), (self.title)());
            }
            Command::Say { prompt, .. } => {
                *prompt = Parcel::new(prompt.lineage().clone(), (self.prompt)());
            }
            Command::Note { text, .. } => {
                *text = Parcel::new(text.lineage().clone(), (self.prompt)());
            }
            Command::Write { contents, .. } => {
                *contents = Parcel::new(contents.lineage().clone(), (self.contents)());
            }
            _ => {}
        }
        command
    }

    fn within(&self, message: &Message) -> Message {
        match message.clone() {
            Ask(ask, command) => Ask(ask, self.instead(&command)),
            Bring(from, ask, said) => {
                // What is too long is no answer, and that stays so.
                let answer = Parcel::new(Lineage::PRISTINE, (self.answer)());
                let said = said.zip(answer).map(|((said, spent), other)| match said {
                    Ok(text) if text.len() <= Answer::MAX_BYTES => (Ok(other), spent),
                    said => (said, spent),
                });
                Bring(from, ask, said)
            }
            Put(place, Some(_)) => Put(place, Some((self.contents)().into_bytes())),
            other => other,
        }
    }
}

type Script = [(Message, Reply)];

/// How far a course of events has come, with every message that was taken up so far, and its reply.
#[derive(Clone)]
struct Course<'a> {
    toy: Toy,
    done: Vec<(&'a Message, Reply)>,
}

impl<'a> Course<'a> {
    /// Delivers the message, and then a copy of each that was taken up.
    fn go_on(&mut self, message: &'a Message) -> Reply {
        let reply = self.toy.deliver(message);
        if message.is_done(&reply) {
            self.done.push((message, reply.clone()));
        }
        // G11. A copy leaves all as it is. So with any number of them, at any moment, the rest is what it is without.
        let before = self.toy.clone();
        for (message, first) in &self.done {
            let again = self.toy.deliver(message);
            assert!(again == *first || again.is_too_late(), "{again:?}");
            assert_eq!(self.toy, before, "{message:?}");
        }
        reply
    }
}

/// Plays the messages one by one. Then plays them again in every way in which one of them is lost or late, and with
/// other texts in them.
fn act(script: &Script) -> Toy {
    act_in(&Toy::default(), script)
}

fn act_in(first: &Toy, script: &Script) -> Toy {
    let begin = || Course {
        toy: first.clone(),
        done: Vec::new(),
    };
    let mut course = begin();
    let mut courses = vec![course.clone()];
    for (message, expected) in script {
        assert_eq!(course.go_on(message), *expected, "{message:?}");
        courses.push(course.clone());
    }

    // G18: the texts are others, with the same lineages.
    let shows = |toy: &Toy| (toy.without_texts(), toy.counts_after_each());
    let shown: Vec<_> = courses[1..]
        .iter()
        .map(|course| shows(&course.toy))
        .collect();
    for texts in [SHORT, LONG] {
        let messages = script.iter().map(|(message, _)| texts.within(message));
        let messages: Vec<_> = messages.collect();
        let mut course = begin();
        for ((message, (first, reply)), shown) in messages.iter().zip(script).zip(&shown) {
            let came = course.go_on(message).without_text();
            assert_eq!(came, reply.clone().without_text(), "{first:?}");
            assert!(shows(&course.toy) == *shown, "{first:?}");
        }
    }

    // A message got lost and was given up, and may arrive after all, after any of the next ones.
    for (at, (message, _)) in script.iter().enumerate() {
        let mut lost = courses[at].clone();
        let (mut is_overtaken, mut is_for_nobody) = (false, false);
        for next in at + 1..script.len() {
            let other = &script[next].0;
            let reply = lost.go_on(other);
            let mut late = lost.clone();
            late.go_on(message);

            // G6, G12, and G15. If it changes nothing, the rest is what it is without.
            is_overtaken |= other.overtakes(&reply, message);
            if is_overtaken {
                assert_eq!(late.toy, lost.toy, "{message:?}");
                continue;
            }
            // G6.
            if let Ask(_, Command::Claim { run, .. }) = message {
                is_for_nobody |= other.ends(&reply, run);
                if is_for_nobody {
                    assert_eq!(late.toy.state(), lost.toy.state(), "{message:?}");
                }
            }
            for (message, _) in &script[next + 1..] {
                late.go_on(message);
            }
        }
    }
    course.toy
}

fn ask(by: &Incarnation, key: u64, command: Command) -> Message {
    Ask(id(&Author::Agent(by.clone()), key), command)
}

fn order(key: u64, command: Command) -> Message {
    Ask(id(&operator(1), key), command)
}

fn done(done: Done) -> Reply {
    Reply::Asked(Ok(Ok(done)))
}

fn refused(refusal: Refusal) -> Reply {
    Reply::Asked(Ok(Err(refusal)))
}

fn unheard(why: Unheard) -> Reply {
    Reply::Asked(Err(why))
}

fn spent(key: u64, highest: u64) -> Unheard {
    let (key, highest) = (Key::new(key), Key::new(highest));
    Unheard::KeySpent { key, highest }
}

fn joined(run: &Incarnation) -> Reply {
    Reply::Joined(Ok(run.clone()))
}

fn enqueued(task: impl Named) -> Reply {
    done(Done::Enqueued { task: task.named() })
}

fn claimed() -> Reply {
    done(Done::Claimed)
}

/// Somebody changes the file to this text, or removes it.
fn put(place: &'static str, text: Option<&str>) -> Message {
    Put(place, text.map(|text| text.as_bytes().to_vec()))
}

fn read(at: Revision, text: &str) -> Reply {
    Reply::Read(Some((at, text.as_bytes().to_vec())))
}

/// The lineage of what came from the web.
fn web() -> Lineage {
    let web = Sources::from(SourceName::new("web").unwrap());
    Lineage::new(DataClassification::Public, Integrity::Untrusted, web)
}

/// What comes from an agent that has read secret files. This lineage and that of the web are not one above the other.
fn from_files(said: Result<&str, Silence>, spent: Option<u64>) -> Said {
    let files = Sources::from(SourceName::new("files").unwrap());
    let lineage = Lineage::new(DataClassification::Restricted, Integrity::Trusted, files);
    Parcel::new(lineage, (said.map(str::to_owned), spent.map(Units::new)))
}

/// Says it for no task, and for up to 3 units.
fn say(to: &Incarnation, text: &str) -> Command {
    let (to, prompt) = (to.clone(), Parcel::new(web(), Prompt::new(text).unwrap()));
    let (task, most) = (None, Units::new(3));
    Command::Say {
        to,
        task,
        prompt,
        most,
    }
}

/// Writes over the state of the file that `seen` stands for.
fn write(task: impl Named, place: &str, seen: Option<Revision>, text: &str) -> Command {
    let (task, place) = (task.named(), file(place));
    let contents = Parcel::new(web(), Contents::new(text).unwrap());
    Command::Write {
        task,
        place,
        seen,
        contents,
    }
}

/// Notes it for no task.
fn remind(to: &Incarnation, text: &str) -> Command {
    let (to, task) = (to.clone(), None);
    let text = Parcel::new(web(), Prompt::new(text).unwrap());
    Command::Note { to, task, text }
}

/// That start watches from this place of its history.
fn watch(run: &Incarnation, from: u64) -> Message {
    let from = Revision::new(run.epoch(), from);
    Watch(Some(Author::Agent(run.clone())), from)
}

/// It gets the entry at that place of the first history, or there is none yet.
fn gets(at: impl Into<Option<u64>>) -> Reply {
    let at = at.into().map(|at| revision(1, at));
    Reply::Watched(Ok(Ok(at)))
}

fn finish(task: impl Named) -> Command {
    let (task, how) = (task.named(), TaskEnd::Completed);
    Command::Finish { task, how }
}

fn call_off(task: impl Named) -> Command {
    let (task, how) = (task.named(), TaskEnd::Cancelled);
    Command::Finish { task, how }
}

#[test]
fn g11_a_refusal_stands_when_its_reason_is_gone() {
    let (ada, bea) = (start(1, "ada", 1), start(1, "bea", 1));
    let first = ask(&bea, 1, claim(&bea, 2, &["src/lib.rs"]));
    let held = refused(Refusal::Held { task: task(1, 1) });
    let mut toy = act(&[
        (Join(1, "ada", 1), joined(&ada)),
        (Join(1, "bea", 1), joined(&bea)),
        (order(1, enqueue("one")), enqueued(1)),
        (order(2, enqueue("two")), enqueued(2)),
        (ask(&ada, 1, claim(&ada, 1, &["src"])), claimed()),
        (first.clone(), held.clone()),
        (Leave(ada), Reply::Left(Ok(()))),
    ]);

    // The place is free now, and the first message comes late.
    let before = toy.clone();
    assert_eq!(toy.deliver(&first), held);
    assert_eq!(toy, before);

    // To want it still takes a new key, and then the first message comes too late.
    let again = ask(&bea, 2, claim(&bea, 2, &["src/lib.rs"]));
    assert_eq!(toy.deliver(&again), claimed());
    assert_eq!(toy.deliver(&first), unheard(spent(1, 2)));
}

#[test]
fn g11_whoever_asks_again_gets_one_task_and_one_write() {
    let (ada, file) = (start(1, "ada", 1), "src/new.rs");
    let toy = act(&[
        (Join(1, "ada", 1), joined(&ada)),
        (order(1, enqueue("one")), enqueued(1)),
        (ask(&ada, 1, claim(&ada, 1, &["src"])), claimed()),
        (Read(file), Reply::Read(None)),
        (
            ask(&ada, 2, write(1, file, None, "hers")),
            done(Done::UnderWay),
        ),
        // It goes on when its task is over.
        (ask(&ada, 3, finish(1)), done(Done::Finished)),
        (
            Carry(id(&Author::Agent(ada.clone()), 2), Part::All, true),
            Reply::Heard(true),
        ),
        (Read(file), read(revision(1, 6), "hers")),
    ]);
    assert_eq!((toy.tasks.len(), toy.store.changes), (1, 1));
    let points: Vec<_> = toy.history.iter().map(|entry| entry.0.at.count()).collect();
    assert_eq!(points, [1, 2, 3, 4, 5, 6]);
}

#[test]
fn g11_a_late_join_does_not_end_the_start_that_came_after_it() {
    let (first, second) = (start(1, "ada", 1), start(1, "ada", 2));
    let mut toy = act(&[
        (Join(1, "ada", 1), joined(&first)),
        (Join(1, "ada", 2), joined(&second)),
    ]);
    let late = toy.deliver(&Join(1, "ada", 1));
    assert_eq!(late, Reply::Joined(Err(spent(1, 2))));
    assert_eq!(toy.is_there(&second), Ok(()));
    assert_eq!(toy.history.len(), 2);
}

#[test]
fn a_key_stands_for_one_command() {
    let mut toy = Toy::default();
    let mut ask = |key, command| toy.ask(&id(&operator(1), key), &command);
    let task = |number| {
        Ok(Ok(Done::Enqueued {
            task: task(1, number),
        }))
    };
    let title = TaskTitle::new("one").unwrap();
    let title = Parcel::new(Lineage::TOP, title);
    let key = Key::new(5);
    assert_eq!(ask(5, enqueue("one")), task(1));
    for other in [enqueue("two"), Command::Enqueue { title }, finish(1)] {
        assert_eq!(ask(5, other), Err(Unheard::KeyReused { key }));
    }
    assert_eq!(ask(5, enqueue("one")), task(1));
    assert_eq!(ask(6, enqueue("one")), task(2));
}

#[test]
fn g6_a_worker_that_was_dismissed_changes_nothing_any_more() {
    let (ada, next) = (start(1, "ada", 1), start(1, "ada", 2));
    let (she, new) = (Author::Agent(ada.clone()), Author::Agent(next.clone()));
    let file = "src/lib.rs";
    let over = || unheard(Unheard::Ended { run: ada.clone() });
    let at = |count| Some(revision(1, count));
    let mut toy = act(&[
        (put(file, Some("first")), Reply::Nothing),
        (Join(1, "ada", 1), joined(&ada)),
        (order(1, enqueue("one")), enqueued(1)),
        (ask(&ada, 1, claim(&ada, 1, &["src"])), claimed()),
        (Read(file), read(revision(1, 3), "first")),
        (
            ask(&ada, 2, write(1, file, at(3), "hers")),
            done(Done::UnderWay),
        ),
        (
            order(2, Command::Dismiss { run: ada.clone() }),
            done(Done::Dismissed),
        ),
        // From here on another start has her name.
        (Join(1, "ada", 2), joined(&next)),
        (ask(&ada, 3, write(1, file, at(3), "more")), over()),
        (ask(&next, 1, claim(&next, 1, &["src"])), claimed()),
        // What she asked for in time goes on, and the next one waits for it.
        (Read(file), read(revision(1, 3), "first")),
        (
            ask(&next, 2, write(1, file, at(3), "new")),
            refused(Refusal::Busy),
        ),
        (Carry(id(&she, 2), Part::All, true), Reply::Heard(true)),
        (
            ask(&next, 3, write(1, file, at(3), "new")),
            refused(Refusal::Changed),
        ),
        (Read(file), read(revision(1, 9), "hers")),
        (
            ask(&next, 4, write(1, file, at(9), "new")),
            done(Done::UnderWay),
        ),
        (Carry(id(&new, 4), Part::All, true), Reply::Heard(true)),
    ]);

    // The old worker gets nowhere, also with what is there now. The task that she names is held again, and not by her.
    for key in [1, 4, 5] {
        let late = ask(&ada, key, write(1, file, at(12), "late"));
        assert_eq!(toy.deliver(&late), over());
    }
    // Of the last thing that she had asked for in time she still hears what came of it, and nothing is done again.
    let before = toy.clone();
    let again = ask(&ada, 2, write(1, file, at(3), "hers"));
    assert_eq!(toy.deliver(&again), done(Done::UnderWay));
    let other = ask(&ada, 2, write(1, file, at(12), "late"));
    let reused = Unheard::KeyReused { key: Key::new(2) };
    assert_eq!(toy.deliver(&other), unheard(reused));
    assert_eq!(toy, before);
    assert_eq!(toy.deliver(&Read(file)), read(revision(1, 12), "new"));

    // A table that goes by the name alone lets the old worker write as soon as the next start has a lease.
    let lease = |run: &Incarnation| WriteLease::new(run.agent().clone().into(), places(&["src"]));
    let file = ScopePath::new(file).unwrap();
    let mut table = LeaseTable::new();
    table.grant(lease(&ada)).unwrap();
    assert!(table.release(ada.agent().principal()).is_some());
    assert!(!table.permits(ada.agent().principal(), &file));
    table.grant(lease(&next)).unwrap();
    assert!(table.permits(ada.agent().principal(), &file));
}

/// One file is shut, and the others are not.
#[test]
fn g14_what_may_be_half_done_stays_shut_until_the_operator_has_looked() {
    let ada = start(1, "ada", 1);
    let she = Author::Agent(ada.clone());
    let (file, other) = ("src/lib.rs", "src/new.rs");
    let shut = barrier(1, 1);
    let at = |count| Some(revision(1, count));
    act(&[
        (put(file, Some("old")), Reply::Nothing),
        (Join(1, "ada", 1), joined(&ada)),
        (order(1, enqueue("one")), enqueued(1)),
        (ask(&ada, 1, claim(&ada, 1, &["src"])), claimed()),
        (Read(file), read(revision(1, 3), "old")),
        (
            ask(&ada, 2, write(1, file, at(3), "new text")),
            done(Done::UnderWay),
        ),
        (Carry(id(&she, 2), Part::Half, false), Reply::Heard(true)),
        (
            ask(&ada, 3, write(1, file, at(3), "new text")),
            refused(Refusal::Quarantined { barrier: shut }),
        ),
        (
            ask(&ada, 4, write(1, other, None, "other")),
            done(Done::UnderWay),
        ),
        (Carry(id(&she, 4), Part::All, true), Reply::Heard(true)),
        (
            ask(&ada, 5, Command::Clear { barrier: shut }),
            refused(Refusal::NotYours),
        ),
        (Read(file), read(revision(1, 10), "new ")),
        (put(file, Some("mended")), Reply::Nothing),
        (
            order(2, Command::Clear { barrier: shut }),
            done(Done::Cleared),
        ),
        // Nobody has looked since it was mended, so this shows only when the engine goes to the store.
        (
            ask(&ada, 6, write(1, file, at(10), "new text")),
            done(Done::UnderWay),
        ),
        (Carry(id(&she, 6), Part::All, true), Reply::Heard(true)),
        (Read(file), read(revision(1, 13), "mended")),
        (
            order(3, Command::Clear { barrier: shut }),
            refused(Refusal::Unknown),
        ),
    ]);
}

/// They would begin to work on what they could not write.
#[test]
fn g14_nobody_claims_behind_a_barrier() {
    let (ada, bea) = (start(1, "ada", 1), start(1, "bea", 1));
    let she = Author::Agent(ada.clone());
    let shut = barrier(1, 1);
    let half = |scopes: &[&str], key| {
        let reply = refused(Refusal::Quarantined { barrier: shut });
        (ask(&bea, key, claim(&bea, 2, scopes)), reply)
    };
    act(&[
        (Join(1, "ada", 1), joined(&ada)),
        (Join(1, "bea", 1), joined(&bea)),
        (order(1, enqueue("one")), enqueued(1)),
        (order(2, enqueue("two")), enqueued(2)),
        (ask(&ada, 1, claim(&ada, 1, &["src"])), claimed()),
        (
            ask(&ada, 2, write(1, "src/a", None, "new text")),
            done(Done::UnderWay),
        ),
        (Carry(id(&she, 2), Part::Half, false), Reply::Heard(true)),
        // Whoever holds the place already keeps it, and that is said first.
        (
            ask(&bea, 1, claim(&bea, 2, &["src/a"])),
            refused(Refusal::Held { task: task(1, 1) }),
        ),
        (
            ask(&ada, 3, write(1, "src/b", None, "new")),
            done(Done::UnderWay),
        ),
        (Carry(id(&she, 3), Part::All, true), Reply::Heard(true)),
        (ask(&ada, 4, finish(1)), done(Done::Finished)),
        half(&["src/a"], 2),
        half(&["Docs", "SRC/A"], 3),
        half(&["src/a/b"], 4),
        half(&["/"], 5),
        // The task is still free, and only this place is shut.
        (ask(&bea, 6, claim(&bea, 2, &["src/b"])), claimed()),
        (ask(&bea, 7, finish(2)), done(Done::Finished)),
        (order(3, enqueue("three")), enqueued(3)),
        (
            order(4, Command::Clear { barrier: shut }),
            done(Done::Cleared),
        ),
        (ask(&bea, 8, claim(&bea, 3, &["src"])), claimed()),
    ]);
}

/// Two have read a file, or have seen that it is not there. From then on, every course of five steps, in which they
/// write over what they have read and anything may come between.
#[test]
fn g13_nobody_writes_over_what_they_have_not_read() {
    let mut reached = BTreeSet::new();
    for text in [None, Some("first")] {
        let mut toy = Toy::default();
        // Of all that it forgets, only the latest revision counts, and this is an earlier one.
        toy.deliver(&Read("b"));
        toy.deliver(&put("a", text));
        let mut file = OneFile {
            run: start(1, "ada", 1),
            task: 0,
            read: [None, None],
            under_way: None,
            shut: None,
            states: BTreeMap::new(),
            taken: Vec::new(),
            numbers: 0,
            toy,
        };
        file.begin();
        file.take(Step::Read(0));
        file.take(Step::Read(1));
        file.go_on(5, &mut reached);
    }
    let all = [
        "Busy",
        "Changed",
        "Found",
        "Landed",
        "Not taken",
        "Quarantined",
        "Turned away",
        "Unknown",
        "Untouched",
    ];
    assert_eq!(reached, BTreeSet::from(all));
}

#[derive(Clone, Copy, Debug)]
enum Step {
    Read(usize),
    Write(usize),
    Carry(Part, bool),
    /// Somebody else changes the file, or removes it.
    Change,
    Remove,
    Clear,
    /// The next start of the agent takes over, also what the last one has read.
    Join,
    StartOver,
    Forget,
}

const STEPS: [Step; 15] = [
    Step::Read(0),
    Step::Read(1),
    Step::Write(0),
    Step::Write(1),
    Step::Carry(Part::All, true),
    Step::Carry(Part::All, false),
    Step::Carry(Part::Half, false),
    Step::Carry(Part::Nothing, false),
    Step::Carry(Part::Nothing, true),
    Step::Change,
    Step::Remove,
    Step::Clear,
    Step::Join,
    Step::StartOver,
    Step::Forget,
];

/// What a read gave: the bytes, and what stands for the state with them.
type Seen = Option<(Revision, Vec<u8>)>;

/// One file, and two that write to it.
#[derive(Clone)]
struct OneFile {
    toy: Toy,
    run: Incarnation,
    task: u64,
    /// What each of them has read last.
    read: [Seen; 2],
    /// The write that is under way, what its writer had read, and what is to be there.
    under_way: Option<(AskId, Seen, Vec<u8>)>,
    /// What shuts the file, as the entries told, or as a new history begins.
    shut: Option<Barrier>,
    /// What each revision stands for, as the reads told.
    states: BTreeMap<Revision, Vec<u8>>,
    taken: Vec<Step>,
    /// For keys and texts. Each is used once.
    numbers: u64,
}

impl OneFile {
    fn next(&mut self) -> u64 {
        self.numbers += 1;
        self.numbers
    }

    fn bytes(&self) -> Option<Vec<u8>> {
        self.toy
            .store
            .read(&file("a"))
            .map(|(_, bytes)| bytes.clone())
    }

    fn asks(&mut self, by: Author, command: Command) -> Outcome {
        let ask = id(&by, self.next());
        match self.toy.deliver(&Ask(ask, command)) {
            Reply::Asked(Ok(outcome)) => outcome,
            other => panic!("{other:?}"),
        }
    }

    /// Asks to put a new text there, going by what that one has read last.
    fn writes(&mut self, who: usize) -> Outcome {
        let had = self.read[who].clone();
        let seen = had.as_ref().map(|(at, _)| *at);
        let text = self.next().to_string();
        let by = Author::Agent(self.run.clone());
        let ask = id(&by, self.numbers + 1);
        let outcome = self.asks(by, write(self.task(), "a", seen, &text));
        if outcome == Ok(Done::UnderWay) {
            self.under_way = Some((ask, had, text.into_bytes()));
        }
        outcome
    }

    /// Whether the start has the task, and so may write everywhere.
    fn holds(&self) -> bool {
        !self.toy.held().is_empty()
    }

    /// The one that it was given last.
    fn task(&self) -> TaskId {
        TaskId::new(self.run.epoch(), at(self.task))
    }

    /// Asks for the task, which it gets unless the file is shut.
    fn claims(&mut self) {
        let claim = claim(&self.run, self.task(), &["/"]);
        let shut = self.shut.map(|barrier| Refusal::Quarantined { barrier });
        assert_eq!(
            self.asks(Author::Agent(self.run.clone()), claim),
            shut.map_or(Ok(Done::Claimed), Err),
            "{:?}",
            self.taken
        );
    }

    /// Begins a start, and a task for it.
    fn begin(&mut self) {
        let (now, key) = (self.toy.now(), self.next());
        let Reply::Joined(Ok(run)) = self.toy.deliver(&Join(now.number().get(), "ada", key)) else {
            panic!("it is not taken up")
        };
        self.run = run;
        self.task += 1;
        self.asks(Author::Operator { epoch: now }, enqueue("one"))
            .unwrap();
        self.claims();
    }

    fn go_on(&self, steps: usize, reached: &mut BTreeSet<&'static str>) {
        if steps == 0 {
            return;
        }
        for step in STEPS {
            let mut next = self.clone();
            reached.extend(next.take(step));
            // If all is as it was, whatever can follow now can follow without this step too.
            if !next.is_as(self) {
                next.go_on(steps - 1, reached);
            }
        }
    }

    fn is_as(&self, other: &Self) -> bool {
        let all = |of: &Self| (of.task, of.numbers, of.run.clone());
        all(self) == all(other)
            && (&self.read, &self.under_way) == (&other.read, &other.under_way)
            && self.shut == other.shut
            && (&self.states, &self.toy) == (&other.states, &other.toy)
    }

    /// Returns what it shows.
    fn take(&mut self, step: Step) -> Option<&'static str> {
        self.taken.push(step);
        match step {
            Step::Read(who) => {
                let before = self.toy.revision();
                let Reply::Read(read) = self.toy.deliver(&Read("a")) else {
                    unreachable!()
                };
                assert_eq!(read.as_ref().map(|(_, bytes)| bytes), self.bytes().as_ref());
                if let Some((at, bytes)) = &read {
                    let first = self.states.entry(*at).or_insert_with(|| bytes.clone());
                    assert_eq!(first, bytes, "{at} stands for two states: {:?}", self.taken);
                }
                self.read[who] = read;
                (self.toy.revision() > before).then_some("Found")
            }
            Step::Write(who) => match self.writes(who) {
                Ok(Done::UnderWay) => None,
                Err(Refusal::Busy) => {
                    assert!(self.under_way.is_some());
                    Some("Busy")
                }
                Err(Refusal::Quarantined { barrier }) => {
                    assert_eq!(Some(barrier), self.shut, "{:?}", self.taken);
                    Some("Quarantined")
                }
                Err(Refusal::NotNow { .. }) => {
                    assert!(self.shut.is_some() && !self.holds(), "{:?}", self.taken);
                    Some("Not taken")
                }
                Err(Refusal::Changed) => {
                    // Nothing else stands in the way here, so whoever reads again gets through at once.
                    let mut again = self.clone();
                    again.take(Step::Read(who));
                    assert_eq!(again.writes(who), Ok(Done::UnderWay), "{:?}", again.taken);
                    Some("Changed")
                }
                other => panic!("{other:?}"),
            },
            Step::Carry(part, is_heard) => {
                let (ask, had, text) = self.under_way.take()?;
                let (before, stamp) = (self.bytes(), self.toy.store.changes);
                let carried = self.toy.deliver(&Carry(ask, part, is_heard));
                assert_eq!(carried, Reply::Heard(true));
                // Each text is there once, so this is the state that the writer has read.
                let is_as_read = before.as_ref() == had.as_ref().map(|(_, bytes)| bytes);
                assert!(
                    is_as_read || self.toy.store.changes == stamp,
                    "it was not read: {:?}",
                    self.taken
                );
                let Some(Kept(Entry {
                    change: Change::Written { how, .. },
                    ..
                })) = self.toy.history.last()
                else {
                    panic!("it has no end")
                };
                Some(match how {
                    WriteEnd::Landed => {
                        assert_eq!(self.bytes(), Some(text));
                        "Landed"
                    }
                    WriteEnd::Untouched => {
                        assert_eq!(self.bytes(), before);
                        // Whoever reads again hears which of the two it was.
                        let again = self.toy.clone().deliver(&Read("a"));
                        assert_eq!(again == Reply::Read(had), is_as_read, "{:?}", self.taken);
                        if is_as_read {
                            "Untouched"
                        } else {
                            "Turned away"
                        }
                    }
                    WriteEnd::Unknown { barrier } => {
                        self.shut = Some(*barrier);
                        "Unknown"
                    }
                })
            }
            Step::Change => {
                let text = self.next().to_string();
                self.toy.deliver(&put("a", Some(&text)));
                None
            }
            Step::Remove => {
                self.toy.deliver(&put("a", None));
                None
            }
            Step::Clear => {
                let barrier = self.shut.take()?;
                let epoch = self.toy.now();
                assert_eq!(
                    self.asks(Author::Operator { epoch }, Command::Clear { barrier }),
                    Ok(Done::Cleared)
                );
                assert!(self.toy.barriers.iter().all(Option::is_none));
                if !self.holds() {
                    self.claims();
                }
                None
            }
            Step::Join => {
                self.begin();
                None
            }
            Step::StartOver => {
                self.toy
                    .deliver(&StartOver(self.toy.now().number().get() + 1));
                self.shut = Some(barrier(self.toy.now().number().get(), 1));
                self.under_way = None;
                self.task = 0;
                self.begin();
                None
            }
            Step::Forget => {
                self.toy.deliver(&Forget);
                None
            }
        }
    }
}

#[test]
fn g13_no_other_revision_will_do_than_the_one_that_a_read_told() {
    let ada = start(2, "ada", 1);
    let (task, barrier) = (task(2, 1), barrier(2, 1));
    let now = |key, command| Ask(id(&operator(2), key), command);
    let mut toy = act(&[
        (StartOver(2), Reply::Nothing),
        (put("a", Some("old")), Reply::Nothing),
        (now(1, Command::Clear { barrier }), done(Done::Cleared)),
        (Join(2, "ada", 1), joined(&ada)),
        (now(2, enqueue("one")), enqueued(task)),
        (now(3, claim(&ada, task, &["/"])), claimed()),
        (Read("a"), read(revision(2, 4), "old")),
        (put("a", Some("new")), Reply::Nothing),
        (Read("a"), read(revision(2, 5), "new")),
    ]);
    let others =
        [(1, 5), (2, 0), (2, 4), (2, 6), (3, 5)].map(|(epoch, count)| Some(revision(epoch, count)));
    for (key, seen) in (1..).zip(others.into_iter().chain([None])) {
        let reply = toy.deliver(&ask(&ada, key, write(task, "a", seen, "late")));
        assert_eq!(reply, refused(Refusal::Changed), "{seen:?}");
    }
    let last = write(task, "a", Some(revision(2, 5)), "newer");
    assert_eq!(toy.deliver(&ask(&ada, 9, last)), done(Done::UnderWay));
}

/// Whoever has read one of them knows nothing of what was written under the other.
#[test]
fn g13_two_spellings_of_a_path_are_one_file() {
    let ada = start(1, "ada", 1);
    let she = Author::Agent(ada.clone());
    let (one, two) = ("README", "readme");
    let shut = barrier(1, 1);
    let (old, new) = (revision(1, 3), revision(1, 6));
    act(&[
        (put(one, Some("old")), Reply::Nothing),
        (Join(1, "ada", 1), joined(&ada)),
        (order(1, enqueue("one")), enqueued(1)),
        (ask(&ada, 1, claim(&ada, 1, &["/"])), claimed()),
        (Read(two), read(old, "old")),
        (
            ask(&ada, 2, write(1, one, Some(old), "new")),
            done(Done::UnderWay),
        ),
        (
            ask(&ada, 3, write(1, two, Some(old), "late")),
            refused(Refusal::Busy),
        ),
        (Carry(id(&she, 2), Part::All, true), Reply::Heard(true)),
        (Read(two), read(new, "new")),
        (
            ask(&ada, 4, write(1, two, Some(old), "late")),
            refused(Refusal::Changed),
        ),
        (
            ask(&ada, 5, write(1, two, Some(new), "newer")),
            done(Done::UnderWay),
        ),
        (Carry(id(&she, 5), Part::Half, false), Reply::Heard(true)),
        (
            ask(&ada, 6, write(1, one, Some(new), "late")),
            refused(Refusal::Quarantined { barrier: shut }),
        ),
    ]);
}

/// The engine does not know the file, so it finds out from the store. After that it knows.
#[test]
fn whoever_says_that_nothing_is_there_does_not_replace_a_file() {
    let ada = start(1, "ada", 1);
    let she = Author::Agent(ada.clone());
    let new = |key| ask(&ada, key, write(1, "a", None, "new"));
    let toy = act(&[
        (put("a", Some("old")), Reply::Nothing),
        (Join(1, "ada", 1), joined(&ada)),
        (order(1, enqueue("one")), enqueued(1)),
        (ask(&ada, 1, claim(&ada, 1, &["/"])), claimed()),
        (new(2), done(Done::UnderWay)),
        (Carry(id(&she, 2), Part::All, true), Reply::Heard(true)),
        (new(3), refused(Refusal::Changed)),
        (Read("a"), read(revision(1, 4), "old")),
    ]);
    let last = toy.history[4].0.change.rebuild();
    assert!(matches!(
        last,
        Change::Written {
            how: WriteEnd::Untouched,
            ..
        }
    ));
}

/// Only so many writes are under way at once, and two elsewhere are as many.
#[test]
fn g13_whoever_reads_again_can_still_find_no_room() {
    let ada = start(1, "ada", 1);
    let she = Author::Agent(ada.clone());
    let new = |key, file, seen| ask(&ada, key, write(1, file, seen, "new"));
    let (old, now) = (revision(1, 3), revision(1, 6));
    act(&[
        (put("c", Some("old")), Reply::Nothing),
        (Join(1, "ada", 1), joined(&ada)),
        (order(1, enqueue("one")), enqueued(1)),
        (ask(&ada, 1, claim(&ada, 1, &["/"])), claimed()),
        (Read("c"), read(old, "old")),
        (new(2, "a", None), done(Done::UnderWay)),
        (new(3, "b", None), done(Done::UnderWay)),
        (put("c", Some("other")), Reply::Nothing),
        (Read("c"), read(now, "other")),
        (new(4, "c", Some(old)), refused(Refusal::Changed)),
        (Read("c"), read(now, "other")),
        (new(5, "c", Some(now)), refused(Refusal::Full)),
        (Carry(id(&she, 2), Part::Nothing, true), Reply::Heard(true)),
        (new(6, "c", Some(now)), done(Done::UnderWay)),
        // The last one ends before the one that is still there from the start.
        (Carry(id(&she, 6), Part::All, true), Reply::Heard(true)),
        (Carry(id(&she, 3), Part::All, true), Reply::Heard(true)),
    ]);
}

#[test]
fn g6_a_claim_that_comes_late_gives_nothing_to_the_next_start() {
    let (ada, next) = (start(1, "ada", 1), start(1, "ada", 2));
    let claim = order(2, claim(&ada, 1, &["src"]));
    let first = [
        (Join(1, "ada", 1), joined(&ada)),
        (order(1, enqueue("one")), enqueued(1)),
    ];
    let second = (Join(1, "ada", 2), joined(&next));
    act(&[&first[..], &[(claim.clone(), claimed()), second.clone()]].concat());

    let mut toy = act(&[&first[..], &[second]].concat());
    let before = toy.state();
    assert_eq!(toy.deliver(&claim), refused(Refusal::Ended { run: ada }));
    assert_eq!(toy.state(), before);
}

#[test]
fn g6_whoever_writes_holds_the_task_that_they_name() {
    let (ada, bea) = (start(1, "ada", 1), start(1, "bea", 1));
    let other = claim(&ada, 1, &["src"]);
    let new = |task, place| write(task, place, None, "new");
    let not_yours = || refused(Refusal::NotYours);
    let not_leased = || refused(Refusal::NotLeased { task: task(1, 1) });
    act(&[
        (Join(1, "ada", 1), joined(&ada)),
        (Join(1, "bea", 1), joined(&bea)),
        (order(1, enqueue("one")), enqueued(1)),
        (order(2, enqueue("two")), enqueued(2)),
        (ask(&bea, 1, other.clone()), not_yours()),
        (order(3, other), claimed()),
        (ask(&bea, 2, new(1, "src/a")), not_yours()),
        (order(4, new(1, "src/a")), not_yours()),
        (ask(&ada, 1, new(1, "docs/a")), not_leased()),
        // One spelling is leased, and not the other.
        (ask(&ada, 2, new(1, "SRC/a")), not_leased()),
        (ask(&ada, 3, new(1, "src/a")), done(Done::UnderWay)),
        (ask(&ada, 4, finish(1)), done(Done::Finished)),
        // It does not come back, or else the first lease on it and the next one would have one name.
        (
            ask(&ada, 5, claim(&ada, 1, &["src"])),
            refused(Refusal::Finished { task: task(1, 1) }),
        ),
        (ask(&ada, 6, claim(&ada, 2, &["src"])), claimed()),
        // A tool of the first task is late. She may write there again, but not for that one.
        (
            ask(&ada, 7, new(1, "src/b")),
            refused(Refusal::Finished { task: task(1, 1) }),
        ),
        (ask(&ada, 8, new(2, "src/b")), done(Done::UnderWay)),
        (ask(&ada, 9, new(3, "src/c")), refused(Refusal::Unknown)),
    ]);
}

/// The operator asked while one held the task, and by now another does. The first was silent for too long, and has not
/// heard that it is over.
#[test]
fn g6_a_late_write_of_the_operator_does_not_go_under_the_claim_of_another() {
    let (ada, bea) = (start(1, "ada", 1), start(1, "bea", 1));
    let late = order(2, write(1, "src/a", None, "late"));
    let mut toy = act(&[
        (Join(1, "ada", 1), joined(&ada)),
        (Join(1, "bea", 1), joined(&bea)),
        (order(1, enqueue("one")), enqueued(1)),
        (ask(&ada, 1, claim(&ada, 1, &["src"])), claimed()),
        (GiveUp(ada.clone()), Reply::Heard(true)),
        (ask(&bea, 1, claim(&bea, 1, &["src"])), claimed()),
        (
            ask(&ada, 2, write(1, "src/a", None, "late")),
            unheard(Unheard::Ended { run: ada }),
        ),
    ]);
    assert_eq!(toy.deliver(&late), refused(Refusal::NotYours));
}

/// The engine stops while a write is half done, and nobody can tell the next one.
#[test]
fn g15_an_engine_that_starts_over_lets_nobody_write_before_the_operator_has_looked() {
    let (ada, next) = (start(1, "ada", 1), start(2, "ada", 1));
    let (she, new) = (Author::Agent(ada.clone()), Author::Agent(next.clone()));
    let (file, barrier) = ("src/lib.rs", barrier(2, 1));
    let [two, three] = [1, 2].map(|number| task(2, number));
    let now = |key, command| Ask(id(&operator(2), key), command);
    let at = |count| Some(revision(2, count));
    let shut = || refused(Refusal::Quarantined { barrier });
    act(&[
        (Join(1, "ada", 1), joined(&ada)),
        (order(1, enqueue("one")), enqueued(1)),
        (order(2, claim(&ada, 1, &["src"])), claimed()),
        (
            ask(&ada, 1, write(1, file, None, "text")),
            done(Done::UnderWay),
        ),
        (put(file, Some("te")), Reply::Nothing),
        (StartOver(2), Reply::Nothing),
        (Join(2, "ada", 1), joined(&next)),
        (now(1, enqueue("two")), enqueued(two)),
        (Read(file), read(revision(2, 2), "te")),
        (ask(&next, 1, claim(&next, two, &["src", "docs"])), shut()),
        // Nor where nobody has ever written, because the engine does not know that.
        (ask(&next, 2, claim(&next, two, &["docs/a"])), shut()),
        // What needs no write goes on.
        (now(2, enqueue("three")), enqueued(three)),
        (ask(&next, 3, claim(&next, three, &[])), claimed()),
        (put(file, Some("text")), Reply::Nothing),
        (now(3, Command::Clear { barrier }), done(Done::Cleared)),
        (Carry(id(&she, 1), Part::All, true), Reply::Heard(false)),
        (
            ask(&next, 4, claim(&next, two, &["src", "docs"])),
            claimed(),
        ),
        (Read(file), read(revision(2, 9), "text")),
        (
            ask(&next, 5, write(two, file, at(9), "new")),
            done(Done::UnderWay),
        ),
        (Carry(id(&new, 5), Part::All, true), Reply::Heard(true)),
    ]);
}

#[test]
fn g15_what_was_asked_of_the_last_history_does_nothing_in_this_one() {
    let (ada, next) = (start(1, "ada", 1), start(2, "ada", 1));
    let (she, new) = (Author::Agent(ada.clone()), Author::Agent(next.clone()));
    let (file, other) = ("src/lib.rs", "src/main.rs");
    let [old, all, last] = [(1, 1), (2, 1), (2, 2)].map(|(epoch, number)| barrier(epoch, number));
    let two = task(2, 1);
    let now = |key, command| Ask(id(&operator(2), key), command);
    let seen = Some(revision(2, 4));
    let said = from_files(Ok("to one"), Some(1));
    let mut toy = act(&[
        (Join(1, "ada", 1), joined(&ada)),
        (order(1, enqueue("one")), enqueued(1)),
        (order(2, claim(&ada, 1, &["src"])), claimed()),
        (
            ask(&ada, 1, write(1, file, None, "old")),
            done(Done::UnderWay),
        ),
        (Carry(id(&she, 1), Part::All, false), Reply::Heard(true)),
        (order(3, say(&ada, "one")), done(Done::UnderWay)),
        (StartOver(2), Reply::Nothing),
        (
            Bring(ada.clone(), id(&operator(1), 3), said),
            Reply::Heard(false),
        ),
        (now(1, Command::Clear { barrier: all }), done(Done::Cleared)),
        // The same numbers again, for other things.
        (Join(2, "ada", 1), joined(&next)),
        (now(2, enqueue("two")), enqueued(two)),
        (now(3, claim(&next, two, &["src"])), claimed()),
        (Read(file), read(revision(2, 4), "old")),
        (
            ask(&next, 1, write(two, file, seen, "new")),
            done(Done::UnderWay),
        ),
        (Carry(id(&new, 1), Part::All, false), Reply::Heard(true)),
        (
            ask(&next, 2, write(two, other, None, "new")),
            done(Done::UnderWay),
        ),
    ]);

    // Late, and under a key that is still to come.
    let (asked, now) = (at(1), at(2));
    let before = toy.clone();
    for command in [
        enqueue("one"),
        claim(&next, two, &["docs"]),
        write(two, "src/a", None, "late"),
        finish(two),
        Command::Clear { barrier: old },
        Command::Clear { barrier: last },
        Command::Dismiss { run: next.clone() },
    ] {
        let late = toy.deliver(&order(9, command));
        assert_eq!(late, unheard(Unheard::OtherHistory { asked, now }));
        assert_eq!(toy, before);
    }

    // Whoever speaks in this one may still name what is of the last. The task of that number is somebody else's now.
    let other = || refused(Refusal::OtherHistory { asked, now });
    let mut for_task = say(&next, "two");
    if let Command::Say { task, .. } = &mut for_task {
        *task = Some(1.named());
    }
    for (key, by, command) in [
        (5, operator(2), claim(&ada, two, &["docs"])),
        (6, operator(2), claim(&next, 1, &["docs"])),
        (7, operator(2), for_task),
        (8, operator(2), call_off(1)),
        (9, operator(2), Command::Clear { barrier: old }),
        (10, operator(2), say(&ada, "two")),
        (11, operator(2), Command::Dismiss { run: ada }),
        (3, new.clone(), claim(&next, 1, &["docs"])),
        (4, new.clone(), write(1, "src/a", None, "late")),
        (5, new, finish(1)),
    ] {
        let (before, entries) = (toy.state(), toy.history.len());
        assert_eq!(toy.deliver(&Ask(id(&by, key), command)), other(), "{key}");
        // The refusal is entered, and nothing else is done.
        assert_eq!((toy.state(), toy.history.len()), (before, entries + 1));
    }
}

/// The reply to key 1 got lost, or the command itself. Then another program of the operator used key 2, and there is
/// room for one outcome only.
#[test]
fn g16_whoever_looks_before_they_ask_under_a_new_key_ends_with_one_task() {
    let [one, two, three] = [1, 2, 3].map(|key| id(&operator(1), key));
    let first = enqueue("one");
    let there = || Found::Came(Ok(Done::Enqueued { task: task(1, 1) }));
    for (arrived, forgotten, over, found) in [
        (true, false, false, there()),
        (true, true, false, there()),
        (false, false, false, Found::NothingWasDone),
        // Nothing tells these two apart.
        (true, true, true, Found::NothingTells),
        (false, true, false, Found::NothingTells),
    ] {
        let mut toy = Toy::default();
        let before = toy.revision();
        if arrived {
            toy.ask(&one, &first).unwrap().unwrap();
        }
        toy.ask(&two, &enqueue("two")).unwrap().unwrap();
        if over {
            toy.tasks[0] = Task::Over;
        }
        if forgotten {
            toy.forgotten = toy.history.len();
        }
        // How often the first task is there.
        let times = |toy: &Toy| toy.origins.iter().filter(|(ask, _)| *ask != two).count();

        assert_eq!(toy.ask(&one, &first), Err(spent(1, 2)));
        assert_eq!(times(&toy), usize::from(arrived));

        let mut blind = toy.clone();
        blind.ask(&three, &first).unwrap().unwrap();
        assert_eq!(times(&blind), 1 + usize::from(arrived));

        assert_eq!(toy.look_for(before, &one, &first), found);
        if found != Found::NothingTells {
            if found == Found::NothingWasDone {
                toy.ask(&three, &first).unwrap().unwrap();
            }
            assert_eq!(times(&toy), 1);
        }
        // Else it stays as it is, and a person decides.
    }
}

/// They look and find nothing, and then a copy that was on its way is taken up.
#[test]
fn g16_whoever_comes_too_early_asks_again_under_the_same_key() {
    let ada = Author::Agent(start(1, "ada", 1));
    for (by, then) in [(ada, Join(1, "ada", 1)), (operator(2), StartOver(2))] {
        let (ask, command) = (id(&by, 1), enqueue("one"));
        let mut toy = Toy::default();
        let before = toy.revision();
        assert!(!toy.ask(&ask, &command).unwrap_err().is_over());
        let found = toy.look_for(before, &ask, &command);
        assert_eq!(found, Found::NothingWasDone);

        toy.deliver(&then);
        toy.ask(&ask, &command).unwrap().unwrap();
        for (key, tasks) in [(1, 1), (2, 2)] {
            let mut toy = toy.clone();
            toy.ask(&id(&by, key), &command).unwrap().unwrap();
            assert_eq!(toy.tasks.len(), tasks);
        }
    }
}

/// The same reason each time, and the first copy was carried out, was refused, or never came.
#[test]
fn g16_what_goes_unheard_does_not_say_what_came_of_it() {
    let mut toy = Toy::default();
    let before = toy.revision();
    let [ada, bea] =
        ["ada", "bea"].map(|name| toy.join(toy.now(), &agent(name), Key::new(1)).unwrap());
    let me = |key| id(&operator(1), key);
    let [hers, theirs] = [&ada, &bea].map(|run| Author::Agent(run.clone()));
    for (key, title) in [(1, "one"), (2, "two")] {
        toy.ask(&me(key), &enqueue(title)).unwrap().unwrap();
    }
    toy.ask(&me(3), &claim(&ada, 1, &["src"])).unwrap().unwrap();

    // Refused, and then the key is spent. What stood against it is gone, so a new ask gets it.
    let wants = claim(&bea, 2, &["src"]);
    let held = toy.ask(&id(&theirs, 1), &wants).unwrap();
    assert!(matches!(held, Err(Refusal::Held { .. })));
    toy.ask(&id(&theirs, 2), &enqueue("three"))
        .unwrap()
        .unwrap();
    for (key, title) in [(1, "four"), (2, "five")] {
        toy.ask(&id(&hers, key), &enqueue(title)).unwrap().unwrap();
    }
    toy.leave(&ada).unwrap();
    assert_eq!(toy.ask(&id(&theirs, 1), &wants), Err(spent(1, 2)));
    let found = toy.look_for(before, &id(&theirs, 1), &wants);
    assert_eq!(found, Found::Came(held));
    toy.ask(&id(&theirs, 3), &wants).unwrap().unwrap();

    // Carried out or never there, and then its author is over. Only the last one is kept.
    let last = toy.ask(&id(&hers, 2), &enqueue("five"));
    assert_eq!(last, Ok(Ok(Done::Enqueued { task: task(1, 5) })));
    let done = Ok(Done::Enqueued { task: task(1, 4) });
    for (key, title, found) in [
        (1, "four", Found::Came(done)),
        (3, "six", Found::NothingWasDone),
    ] {
        let (ask, command) = (id(&hers, key), enqueue(title));
        let run = ada.clone();
        assert_eq!(toy.ask(&ask, &command), Err(Unheard::Ended { run }));
        assert_eq!(toy.look_for(before, &ask, &command), found);
    }

    // It got lost. Another program of the operator had taken the same key, or bea had asked for the same under hers.
    let reused = Unheard::KeyReused { key: Key::new(3) };
    for (key, title, why) in [
        (1, "six", spent(1, 3)),
        (3, "six", reused),
        (2, "three", spent(2, 3)),
    ] {
        let lost = enqueue(title);
        assert_eq!(toy.ask(&me(key), &lost), Err(why));
        let found = toy.look_for(before, &me(key), &lost);
        assert_eq!(found, Found::NothingWasDone);
    }

    // The engine started over, and nothing is left of the first history.
    toy.start_over(at(2));
    let (asked, now) = (at(1), at(2));
    for (ask, command) in [(me(1), enqueue("one")), (me(1), enqueue("six"))] {
        assert_eq!(
            toy.ask(&ask, &command),
            Err(Unheard::OtherHistory { asked, now })
        );
        assert_eq!(toy.look_for(before, &ask, &command), Found::NothingTells);
    }
}

/// Of five files one stays as it is, and one is written. One is changed by somebody else, and one more after it was
/// forgotten. The last is forgotten as well, and read again while the history has not moved on.
#[test]
fn g21_the_entries_tell_when_a_file_was_last_written_or_found_to_be_another() {
    let ada = start(1, "ada", 1);
    let she = Author::Agent(ada.clone());
    let at = |count| revision(1, count);
    let is = |place, count| (Read(place), read(at(count), "old"));
    let toy = act(&[
        (put("same", Some("old")), Reply::Nothing),
        (put("written", Some("old")), Reply::Nothing),
        (put("changed", Some("old")), Reply::Nothing),
        (put("forgotten", Some("old")), Reply::Nothing),
        (put("last", Some("old")), Reply::Nothing),
        (Join(1, "ada", 1), joined(&ada)),
        (order(1, enqueue("one")), enqueued(1)),
        (ask(&ada, 1, claim(&ada, 1, &["/"])), claimed()),
        is("same", 3),
        is("written", 3),
        is("changed", 3),
        is("forgotten", 3),
        (
            ask(&ada, 2, write(1, "written", Some(at(3)), "new")),
            done(Done::UnderWay),
        ),
        (Carry(id(&she, 2), Part::All, true), Reply::Heard(true)),
        (put("changed", Some("new")), Reply::Nothing),
        (Read("changed"), read(at(6), "new")),
        (Read("written"), read(at(5), "new")),
        is("same", 3),
        is("last", 6),
        (Forget, Reply::Nothing),
        (put("forgotten", Some("new")), Reply::Nothing),
        // It told E1:6 for one that it forgot, and no longer knows for which state.
        is("last", 7),
        // It told nothing that could be mistaken for this one, so there is no entry.
        (Read("forgotten"), read(at(7), "new")),
    ]);
    let [landed, found] = toy.by_entries().1;
    let told = |place: &str, count| (place.to_owned(), at(count));
    assert_eq!(landed, BTreeMap::from([told("written", 5)]));
    assert_eq!(found, BTreeMap::from([told("changed", 6), told("last", 7)]));
}

/// All of it is there, or nothing, and in both cases no word of it came back. The entries are the same, so only the
/// `Landed` before it is told as one that is there.
#[test]
fn g21_what_ends_unknown_is_not_told_as_landed() {
    let ada = start(1, "ada", 1);
    let she = Author::Agent(ada.clone());
    let at = |count| revision(1, count);
    let [there, not_there] = [Part::All, Part::Nothing].map(|part| {
        act(&[
            (Join(1, "ada", 1), joined(&ada)),
            (order(1, enqueue("one")), enqueued(1)),
            (ask(&ada, 1, claim(&ada, 1, &["/"])), claimed()),
            (
                ask(&ada, 2, write(1, "a", None, "first")),
                done(Done::UnderWay),
            ),
            (Carry(id(&she, 2), Part::All, true), Reply::Heard(true)),
            (
                ask(&ada, 3, write(1, "a", Some(at(5)), "second")),
                done(Done::UnderWay),
            ),
            (Carry(id(&she, 3), part, false), Reply::Heard(true)),
        ])
    });
    let text = |toy: &Toy| toy.store.read(&file("a")).unwrap().1.clone();
    assert_eq!(
        [text(&there), text(&not_there)],
        [b"second".to_vec(), b"first".to_vec()]
    );
    assert_eq!(there.history, not_there.history);
    for toy in [there, not_there] {
        let told = [BTreeMap::from([("a".to_owned(), at(5))]), BTreeMap::new()];
        assert_eq!(toy.by_entries().1, told);
    }
}

/// The write wants nothing to be there. Somebody makes the file, the engine sees it, and then it is gone again. So
/// the write lands, and what came before it is told.
#[test]
fn g21_a_file_that_came_and_went_has_an_entry_for_both() {
    let ada = start(1, "ada", 1);
    let she = Author::Agent(ada.clone());
    let at = |count| revision(1, count);
    let toy = act(&[
        (Join(1, "ada", 1), joined(&ada)),
        (order(1, enqueue("one")), enqueued(1)),
        (ask(&ada, 1, claim(&ada, 1, &["/"])), claimed()),
        (Read("a"), Reply::Read(None)),
        (
            ask(&ada, 2, write(1, "a", None, "mine")),
            done(Done::UnderWay),
        ),
        (put("a", Some("theirs")), Reply::Nothing),
        (Read("a"), read(at(5), "theirs")),
        (put("a", None), Reply::Nothing),
        (Carry(id(&she, 2), Part::All, true), Reply::Heard(true)),
        (Read("a"), read(at(7), "mine")),
    ]);
    let told = [7, 6].map(|count| BTreeMap::from([("a".to_owned(), at(count))]));
    assert_eq!(toy.by_entries().1, told);
}

/// Nothing is written, because somebody has changed the file, or because the store did not take it. The entries tell
/// the two apart, also if the engine forgets all that it can in between.
#[test]
fn g21_a_change_that_a_write_comes_upon_has_an_entry() {
    let ada = start(1, "ada", 1);
    let begin = [
        (Join(1, "ada", 1), joined(&ada)),
        (order(1, enqueue("one")), enqueued(1)),
        (ask(&ada, 1, claim(&ada, 1, &["/"])), claimed()),
    ];
    for first in [None, Some("old")] {
        for then in [None, Some("old"), Some("new")] {
            let seen = first.map(|_| revision(1, 3));
            let mut script = vec![(put("a", first), Reply::Nothing)];
            script.extend(begin.clone());
            script.extend([
                (Read("a"), Reply::Read(seen.map(|at| (at, b"old".to_vec())))),
                (
                    ask(&ada, 2, write(1, "a", seen, "mine")),
                    done(Done::UnderWay),
                ),
                (Forget, Reply::Nothing),
            ]);
            if then != first {
                script.push((put("a", then), Reply::Nothing));
            }
            let ends = id(&Author::Agent(ada.clone()), 2);
            script.push((Carry(ends, Part::Nothing, true), Reply::Heard(true)));

            let toy = act(&script);
            let found = (then != first).then(|| revision(1, 5));
            assert_eq!(toy.by_entries().1[1].get("a"), found.as_ref());
            let Change::Written { how, .. } = &toy.history.last().unwrap().0.change else {
                panic!("it has no end")
            };
            assert_eq!(*how, WriteEnd::Untouched);
        }
    }
}

#[test]
fn g17_whoever_goes_on_from_the_state_after_a_gap_misses_nothing_and_sees_nothing_twice() {
    let mut toy = Toy::default();
    let mut keys = 1..;
    let mut enqueue = |toy: &mut Toy| {
        let by = Author::Operator { epoch: toy.now() };
        let ask = id(&by, keys.next().unwrap());
        toy.ask(&ask, &enqueue("one")).unwrap().unwrap();
        ask
    };
    let mut follows = |toy: &mut Toy, from: Revision| {
        assert_eq!(toy.after(from).unwrap_err(), Gap::new());
        // Something happens before the state is read, and something after.
        let before = enqueue(toy);
        let (state, comes_with) = (toy.origins.clone(), toy.revision());
        assert_eq!(state.last().unwrap().0, before);
        let next = [1, 2].map(|more| {
            let at = Revision::new(comes_with.epoch(), comes_with.count() + more);
            (at, enqueue(toy))
        });
        let entries = toy.after(comes_with).unwrap().iter();
        let told = entries.map(|Kept(Entry { at, change, .. })| match change {
            Change::Asked { ask, .. } => (*at, ask.clone()),
            other => panic!("{other:?}"),
        });
        assert_eq!(told.collect::<Vec<_>>(), next);
        comes_with
    };

    // Some of what came after it is not kept any more.
    let first = toy.revision();
    toy.join(toy.now(), &agent("ada"), Key::new(1)).unwrap();
    assert_eq!(toy.after(first).unwrap().len(), 1);
    toy.forgotten = 1;
    let last = follows(&mut toy, first);
    // It lies ahead.
    follows(&mut toy, revision(1, 9));

    // It is of an earlier history, and this one has got as far, or of a later one.
    toy.start_over(at(2));
    for name in ["ada", "bea", "cal"] {
        toy.join(toy.now(), &agent(name), Key::new(1)).unwrap();
    }
    assert!(last.count() <= toy.revision().count());
    follows(&mut toy, last);
    follows(&mut toy, revision(3, 1));
}

/// There is a budget of 8 and room for five entries, and each `Say` may cost 3.
#[test]
fn g18_no_outcome_and_no_gap_tells_how_long_a_text_is() {
    let ada = start(1, "ada", 1);
    let mut first = Toy::default();
    (first.budget, first.room) = (Some(8), Some(5));
    let brings = |key, spent| {
        let said = from_files(Ok("to it"), spent);
        (
            Bring(ada.clone(), id(&operator(1), key), said),
            Reply::Heard(true),
        )
    };
    let says = |key| (order(key, say(&ada, "it")), done(Done::UnderWay));
    let is_spent = |key| (order(key, say(&ada, "it")), refused(Refusal::Spent));
    let toy = act_in(
        &first,
        &[
            (Join(1, "ada", 1), joined(&ada)),
            says(1),
            says(2),
            // Two times 3 are held.
            is_spent(3),
            brings(1, Some(1)),
            says(4),
            // Nobody knows, so it counts as 3.
            brings(2, None),
            brings(4, Some(0)),
            says(5),
            // It cost more than it might have.
            brings(5, Some(4)),
            is_spent(6),
        ],
    );
    assert_eq!(toy.spent_or_held(), 8);
    assert_eq!(toy.forgotten, 6);

    // To start over brings no money back, also not what was held, and no more room.
    let mut toy = first;
    for message in [Join(1, "ada", 1), order(1, say(&ada, "it")), StartOver(2)] {
        toy.deliver(&message);
    }
    assert_eq!((toy.budget, toy.room), (Some(8), Some(5)));
    assert_eq!(toy.spent_or_held(), 3);
}

/// Two hold all of a budget of 6. One costs more than it held, and the other nothing.
#[test]
fn what_is_left_does_not_go_by_who_ends_first() {
    let ada = start(1, "ada", 1);
    let first = Toy {
        budget: Some(6),
        ..Toy::default()
    };
    let says = |key, units| {
        let mut say = say(&ada, "it");
        if let Command::Say { most, .. } = &mut say {
            *most = Units::new(units);
        }
        order(key, say)
    };
    for ends in [[(1, 4), (2, 0)], [(2, 0), (1, 4)]] {
        let [one, two] = ends.map(|(key, cost)| {
            let said = from_files(Ok("to it"), Some(cost));
            let ask = id(&operator(1), key);
            (Bring(ada.clone(), ask, said), Reply::Heard(true))
        });
        act_in(
            &first,
            &[
                (Join(1, "ada", 1), joined(&ada)),
                (says(1, 3), done(Done::UnderWay)),
                (says(2, 3), done(Done::UnderWay)),
                one,
                two,
                (says(3, 3), refused(Refusal::Spent)),
                (says(4, 2), done(Done::UnderWay)),
                (says(5, 1), refused(Refusal::Spent)),
            ],
        );
    }
}

/// A machine of 32 bits would cut these to 0 and to 1, and there is a first task, barrier, and entry.
#[test]
fn no_number_is_taken_for_a_smaller_one() {
    let ada = start(1, "ada", 1);
    let she = Author::Agent(ada.clone());
    let mut toy = act(&[
        (Join(1, "ada", 1), joined(&ada)),
        (order(1, enqueue("one")), enqueued(1)),
        (ask(&ada, 1, claim(&ada, 1, &["/"])), claimed()),
        (
            ask(&ada, 2, write(1, "a", None, "new")),
            done(Done::UnderWay),
        ),
        (Carry(id(&she, 2), Part::Half, false), Reply::Heard(true)),
    ]);
    let shut = barrier(1, 1);
    assert!(toy.is_shut_by(shut, &file("a")));
    let state = toy.state();
    for (far, key) in [(1 << 32, 3), ((1 << 32) + 1, 5)] {
        let clear = Command::Clear {
            barrier: barrier(1, far),
        };
        let finish = Command::Finish {
            task: task(1, far),
            how: TaskEnd::Completed,
        };
        for message in [
            order(key, clear),
            order(key + 1, finish),
            ask(&ada, key, claim(&ada, far, &["src"])),
            ask(&ada, key + 1, write(far, "a", None, "new")),
        ] {
            assert_eq!(toy.deliver(&message), refused(Refusal::Unknown));
        }
        assert!(!toy.is_shut_by(barrier(1, far), &file("a")));
        assert_eq!(toy.after(revision(1, far)).unwrap_err(), Gap::new());
    }
    assert_eq!(toy.state(), state);
}

/// Each holds as much as there can be, and there is no more budget than for one.
#[test]
fn no_sum_of_costs_comes_round_to_a_small_one() {
    let ada = start(1, "ada", 1);
    let first = Toy {
        budget: Some(u64::MAX),
        ..Toy::default()
    };
    let says = |key| {
        let mut say = say(&ada, "it");
        if let Command::Say { most, .. } = &mut say {
            *most = Units::new(u64::MAX);
        }
        order(key, say)
    };
    let cost = from_files(Ok("to it"), Some(u64::MAX));
    act_in(
        &first,
        &[
            (Join(1, "ada", 1), joined(&ada)),
            (says(1), done(Done::UnderWay)),
            (says(2), refused(Refusal::Spent)),
            (
                Bring(ada.clone(), id(&operator(1), 1), cost),
                Reply::Heard(true),
            ),
            (says(3), refused(Refusal::Spent)),
        ],
    );
}

/// The key of a closed text is used again, with a guess at the text.
#[test]
fn g18_only_the_author_hears_that_a_text_is_another() {
    let ada = start(1, "ada", 1);
    let replies = ["one", "two"].map(|guess| {
        let mut toy = act(&[
            (Join(1, "ada", 1), joined(&ada)),
            (order(1, say(&ada, "one")), done(Done::UnderWay)),
        ]);
        let before = toy.clone();
        let reply = toy.deliver(&order(1, say(&ada, guess)));
        assert_eq!(toy, before);
        reply
    });
    let reused = Unheard::KeyReused { key: Key::new(1) };
    assert_eq!(replies, [done(Done::UnderWay), unheard(reused)]);
}

/// Under which key each note was that has ended, how, and where that is entered.
fn notes_ended(toy: &Toy) -> Vec<(u64, NoteEnd, u64)> {
    let ends = toy
        .history
        .iter()
        .filter_map(|Kept(entry)| match &entry.change {
            Change::Noted { ask, how } => Some((ask.key.get(), *how, entry.at.count())),
            _ => None,
        });
    ends.collect()
}

/// Everybody else watches too, and that brings her nothing. Nor does it end when she only gets it: the reply can get
/// lost, and then she watches from the same place again.
#[test]
fn g27_a_note_is_given_when_its_start_has_got_it_and_goes_on() {
    let (ada, bea) = (start(1, "ada", 1), start(1, "bea", 1));
    let others = [None, Some(operator(1)), Some(Author::Agent(bea.clone()))];
    let mut script = vec![
        (Join(1, "ada", 1), joined(&ada)),
        (Join(1, "bea", 1), joined(&bea)),
        (order(1, remind(&ada, "one")), done(Done::UnderWay)),
    ];
    for by in others {
        script.push((Watch(by.clone(), revision(1, 2)), gets(3)));
        script.push((Watch(by, revision(1, 3)), gets(None)));
    }
    script.extend([
        (watch(&ada, 0), gets(1)),
        (watch(&ada, 2), gets(3)),
        (watch(&ada, 2), gets(3)),
        (order(2, remind(&ada, "two")), done(Done::UnderWay)),
    ]);
    let toy = act(&script);
    assert_eq!((notes_ended(&toy), toy.notes.len()), (vec![], 2));

    // It is entered right then, so she sees that too. The second one she has got only after that.
    script.extend([
        (watch(&ada, 3), gets(4)),
        (watch(&ada, 4), gets(5)),
        (watch(&ada, 6), gets(None)),
        // Once is enough.
        (watch(&ada, 2), gets(3)),
        (watch(&ada, 3), gets(4)),
        (Leave(ada), Reply::Left(Ok(()))),
    ]);
    let toy = act(&script);
    let given = [(1, NoteEnd::Given, 5), (2, NoteEnd::Given, 6)];
    assert_eq!(notes_ended(&toy), given);
}

/// She has got both, the later one first, and then goes on after both.
#[test]
fn g27_one_watch_can_end_several_notes() {
    let ada = start(1, "ada", 1);
    let toy = act(&[
        (Join(1, "ada", 1), joined(&ada)),
        (order(1, remind(&ada, "one")), done(Done::UnderWay)),
        (order(2, remind(&ada, "two")), done(Done::UnderWay)),
        (watch(&ada, 2), gets(3)),
        (watch(&ada, 1), gets(2)),
        (watch(&ada, 3), gets(4)),
    ]);
    let given = [(1, NoteEnd::Given, 4), (2, NoteEnd::Given, 5)];
    assert_eq!(notes_ended(&toy), given);
}

/// Nobody waits for the next entry to hear of the second one.
#[test]
fn g27_all_that_is_noted_for_a_start_ends_with_it() {
    let ada = start(1, "ada", 1);
    let toy = act(&[
        (Join(1, "ada", 1), joined(&ada)),
        (order(1, remind(&ada, "one")), done(Done::UnderWay)),
        (order(2, remind(&ada, "two")), done(Done::UnderWay)),
        (Leave(ada), Reply::Left(Ok(()))),
    ]);
    let unknown = [(1, NoteEnd::Unknown, 5), (2, NoteEnd::Unknown, 6)];
    assert_eq!(notes_ended(&toy), unknown);
}

/// It is for a task, and is still for the start when that is over.
#[test]
fn g19_a_note_outlasts_its_task() {
    let ada = start(1, "ada", 1);
    let mut note = remind(&ada, "one");
    if let Command::Note { task, .. } = &mut note {
        *task = Some(1.named());
    }
    let toy = act(&[
        (Join(1, "ada", 1), joined(&ada)),
        (order(1, enqueue("one")), enqueued(1)),
        (ask(&ada, 1, claim(&ada, 1, &["src"])), claimed()),
        (order(2, note), done(Done::UnderWay)),
        (order(3, finish(1)), done(Done::Finished)),
        (watch(&ada, 3), gets(4)),
        (watch(&ada, 4), gets(5)),
    ]);
    assert_eq!(notes_ended(&toy), [(2, NoteEnd::Given, 6)]);
}

/// She asks where the history stands, and begins to watch there. So the note is behind her, and nobody has told her.
#[test]
fn g27_whoever_begins_to_watch_after_a_note_has_not_got_it() {
    let (ada, bea) = (start(1, "ada", 1), start(1, "bea", 1));
    let mut script = vec![
        (Join(1, "ada", 1), joined(&ada)),
        (order(1, remind(&ada, "one")), done(Done::UnderWay)),
        (watch(&ada, 2), gets(None)),
        (Join(1, "bea", 1), joined(&bea)),
        (watch(&ada, 2), gets(3)),
        (watch(&ada, 3), gets(None)),
        // Nor is a place that lies ahead, or that is of another history, one that she has come to.
        (watch(&ada, 9), Reply::Watched(Ok(Err(Gap::new())))),
    ];
    let toy = act(&script);
    assert_eq!((notes_ended(&toy), toy.notes.len()), (vec![], 1));
    // Whoever goes back gets it after all.
    let mut back = toy;
    back.deliver(&watch(&ada, 1));
    let far = Watch(Some(Author::Agent(ada.clone())), revision(2, 2));
    for from in [watch(&ada, 9), far] {
        assert_eq!(back.deliver(&from), Reply::Watched(Ok(Err(Gap::new()))));
    }
    assert_eq!(notes_ended(&back), []);
    // From later on is as good as from there.
    assert_eq!(back.deliver(&watch(&ada, 3)), gets(4));
    assert_eq!(notes_ended(&back), [(1, NoteEnd::Given, 4)]);

    script.push((Leave(ada), Reply::Left(Ok(()))));
    let toy = act(&script);
    assert_eq!(notes_ended(&toy), [(1, NoteEnd::Unknown, 5)]);
}

/// The engine keeps two entries. The note is no longer there when she comes to it, or is gone right after she got it.
#[test]
fn g27_a_note_that_fell_into_a_gap_was_not_given() {
    let ada = start(1, "ada", 1);
    let first = Toy {
        room: Some(2),
        ..Toy::default()
    };
    let gap = || Reply::Watched(Ok(Err(Gap::new())));
    let more = |key, task| (order(key, enqueue("one")), enqueued(task));
    let begin = [
        (Join(1, "ada", 1), joined(&ada)),
        (order(1, remind(&ada, "one")), done(Done::UnderWay)),
    ];
    let missed = [
        more(2, 1),
        more(3, 2),
        (watch(&ada, 1), gap()),
        // She reads the present state, and goes on from there.
        (watch(&ada, 4), gets(None)),
        (GiveUp(ada.clone()), Reply::Heard(true)),
    ];
    let toy = act_in(&first, &[&begin[..], &missed].concat());
    assert_eq!(notes_ended(&toy), [(1, NoteEnd::Unknown, 6)]);

    // She is told of a gap, and that she watches from there says that she has it.
    let got = [
        (watch(&ada, 1), gets(2)),
        more(2, 1),
        more(3, 2),
        more(4, 3),
        (watch(&ada, 2), gap()),
        (GiveUp(ada), Reply::Heard(true)),
    ];
    let toy = act_in(&first, &[&begin[..], &got].concat());
    assert_eq!(notes_ended(&toy), [(1, NoteEnd::Given, 6)]);
}

/// However it ends, and whether or not she had got it: she never said so. That is entered right after her end, and
/// what is noted for somebody else goes on.
#[test]
fn g27_what_is_noted_for_a_start_that_is_over_ends_unknown() {
    let (ada, bea) = (start(1, "ada", 1), start(1, "bea", 1));
    let dismiss = Command::Dismiss { run: ada.clone() };
    for (ends, reply) in [
        (Leave(ada.clone()), Reply::Left(Ok(()))),
        (GiveUp(ada.clone()), Reply::Heard(true)),
        (order(3, dismiss), done(Done::Dismissed)),
        (Join(1, "ada", 2), joined(&start(1, "ada", 2))),
    ] {
        for has_got_it in [false, true] {
            let mut script = vec![
                (Join(1, "ada", 1), joined(&ada)),
                (Join(1, "bea", 1), joined(&bea)),
                (order(1, remind(&ada, "one")), done(Done::UnderWay)),
                (order(2, remind(&bea, "two")), done(Done::UnderWay)),
            ];
            if has_got_it {
                script.push((watch(&ada, 2), gets(3)));
            }
            script.push((ends.clone(), reply.clone()));
            let over = Reply::Watched(Err(Unheard::Ended { run: ada.clone() }));
            script.push((watch(&ada, 3), over));
            let mut toy = act(&script);
            assert_eq!(notes_ended(&toy), [(1, NoteEnd::Unknown, 6)]);
            assert_eq!(toy.notes.len(), 1);
            // The next start does not know of it, and that it watches does not change what is entered.
            toy.deliver(&Join(1, "ada", 9));
            let run = toy.live[&agent("ada")].clone();
            for from in 2..=6 {
                toy.deliver(&watch(&run, from));
            }
            assert_eq!(notes_ended(&toy), [(1, NoteEnd::Unknown, 6)]);
        }
    }
}

/// Then nothing is left of it but its lineage, and nobody can still ask for it.
#[test]
fn g27_a_note_has_no_end_in_the_next_history() {
    let (ada, next) = (start(1, "ada", 1), start(2, "ada", 1));
    let (asked, now) = (at(1), at(2));
    let other = Unheard::OtherHistory { asked, now };
    let plain = Parcel::new(Lineage::PRISTINE, (Ok("well".to_owned()), None));
    let mut go = say(&next, "go");
    if let Command::Say { prompt, .. } = &mut go {
        *prompt = Parcel::new(Lineage::PRISTINE, Prompt::new("go").unwrap());
    }
    let turn = id(&operator(2), 1);
    let note = order(1, remind(&ada, "one"));
    let mut toy = act(&[
        (Join(1, "ada", 1), joined(&ada)),
        (note.clone(), done(Done::UnderWay)),
        (StartOver(2), Reply::Nothing),
        (Join(2, "ada", 1), joined(&next)),
        (Ask(turn.clone(), go), done(Done::UnderWay)),
        (Bring(next, turn, plain), Reply::Heard(true)),
    ]);
    assert_eq!(toy.deliver(&note), unheard(other));
    assert_eq!((notes_ended(&toy), toy.notes.len()), (vec![], 0));
    // Nobody can tell that she had not read it, so what she says now has its lineage.
    let Some(Kept(Entry {
        change: Change::Answered { said, .. },
        ..
    })) = toy.history.last()
    else {
        panic!("she has not answered")
    };
    assert_eq!(said.lineage(), &web());
}

/// A note counts from when it is under way, whether or not she has watched since. One that was refused does not.
#[test]
fn g19_an_answer_has_the_lineage_of_what_was_noted() {
    let ada = start(1, "ada", 1);
    let plain = || {
        Parcel::new(
            Lineage::PRISTINE,
            (Ok("well".to_owned()), Some(Units::new(0))),
        )
    };
    let mut go = say(&ada, "go");
    if let Command::Say { prompt, .. } = &mut go {
        *prompt = Parcel::new(Lineage::PRISTINE, Prompt::new("go").unwrap());
    }
    for (task, lineage) in [(None, web()), (Some(1.named()), Lineage::PRISTINE)] {
        let mut note = remind(&ada, "one");
        if let Command::Note { task: of, .. } = &mut note {
            *of = task;
        }
        let came = if task.is_none() {
            done(Done::UnderWay)
        } else {
            refused(Refusal::Unknown)
        };
        let toy = act(&[
            (Join(1, "ada", 1), joined(&ada)),
            (order(1, go.clone()), done(Done::UnderWay)),
            (order(2, note), came),
            (
                Bring(ada.clone(), id(&operator(1), 1), plain()),
                Reply::Heard(true),
            ),
        ]);
        let Some(Kept(Entry {
            change: Change::Answered { said, .. },
            ..
        })) = toy.history.last()
        else {
            panic!("she has not answered")
        };
        assert_eq!(said.lineage(), &lineage);
    }
}

/// Three are open with one start, and end in another order. Of two more, one is for a task that ends before the answer
/// comes, and the other is still open when the start ends.
#[test]
fn g19_each_say_has_one_end_that_names_it() {
    let (ada, bea) = (start(1, "ada", 1), start(1, "bea", 1));
    let (me, she) = (operator(1), Author::Agent(bea.clone()));
    let brings = |ask, said| {
        (
            Bring(ada.clone(), ask, from_files(said, Some(1))),
            Reply::Heard(true),
        )
    };
    let mut for_task = say(&ada, "four");
    if let Command::Say { task, .. } = &mut for_task {
        *task = Some(1.named());
    }
    let not_now = refused(Refusal::NotNow { task: task(1, 1) });
    let nothing = from_files(Err(Silence::Failed), None);
    let toy = act(&[
        (Join(1, "ada", 1), joined(&ada)),
        (Join(1, "bea", 1), joined(&bea)),
        (order(1, say(&ada, "one")), done(Done::UnderWay)),
        (order(2, say(&ada, "two")), done(Done::UnderWay)),
        (ask(&bea, 1, say(&ada, "three")), done(Done::UnderWay)),
        // Not hers to answer.
        (Bring(bea, id(&me, 1), nothing), Reply::Heard(false)),
        brings(id(&she, 1), Ok("to three")),
        brings(id(&me, 2), Err(Silence::NotSent)),
        brings(id(&me, 1), Ok("to one")),
        (order(3, enqueue("one")), enqueued(1)),
        (order(4, for_task.clone()), not_now),
        (ask(&ada, 1, claim(&ada, 1, &[])), claimed()),
        (order(5, for_task), done(Done::UnderWay)),
        (order(6, say(&ada, "five")), done(Done::UnderWay)),
        (ask(&ada, 2, finish(1)), done(Done::Finished)),
        brings(id(&me, 5), Ok("to four")),
        (Leave(ada.clone()), Reply::Left(Ok(()))),
        brings(id(&me, 6), Ok("to five")),
    ]);
    // They cost 1 each, also those that came too late.
    assert_eq!(toy.spent, 5);

    // All that a watcher goes by.
    let mut trail = Trail::new(Lineage::PRISTINE);
    let (mut asked, mut ends) = (HashMap::new(), Vec::new());
    for Kept(entry) in toy.history {
        let (ask, end) = match entry.change {
            Change::Asked {
                ask,
                command: Command::Say { prompt, .. },
                outcome: Ok(_),
            } => {
                asked.insert(ask, prompt.open(&mut trail).into_string());
                continue;
            }
            Change::Answered { ask, said } => (ask, said.open(&mut trail).0.into_string()),
            Change::Unanswered { ask, why } => (ask, format!("{:?}", why.open(&mut trail).0)),
            _ => continue,
        };
        ends.push((asked.remove(&ask).unwrap(), end));
    }
    let ends: Vec<_> = ends
        .iter()
        .map(|(asked, end)| (&asked[..], &end[..]))
        .collect();
    let expected = [
        ("three", "to three"),
        ("two", "NotSent"),
        ("one", "to one"),
        ("four", "Late"),
        ("five", "Late"),
    ];
    assert_eq!(ends, expected);
    assert!(asked.is_empty());
}

#[test]
fn g19_an_answer_and_the_lack_of_one_have_the_lineage_of_all_that_was_read() {
    let ada = start(1, "ada", 1);
    let [most, over] = [0, 1].map(|more| "x".repeat(Answer::MAX_BYTES + more));
    let sources = ["files", "web"].map(|name| SourceName::new(name).unwrap());
    let sources = Sources::new(sources).unwrap();
    let both = Lineage::new(
        DataClassification::Restricted,
        Integrity::Untrusted,
        sources,
    );
    for (said, cost, came) in [
        (Ok(""), Some(0), Ok("")),
        (Ok(&most[..]), Some(3), Ok(&most[..])),
        (Ok(&over[..]), Some(3), Err(Silence::Unusable)),
        (Err(Silence::Unusable), Some(1), Err(Silence::Unusable)),
        (Err(Silence::NotSent), Some(0), Err(Silence::NotSent)),
        (Err(Silence::Failed), None, Err(Silence::Failed)),
    ] {
        let said = Bring(ada.clone(), id(&operator(1), 1), from_files(said, cost));
        let mut toy = act(&[
            (Join(1, "ada", 1), joined(&ada)),
            (order(1, say(&ada, "one")), done(Done::UnderWay)),
            (said, Reply::Heard(true)),
        ]);
        let mut trail = Trail::new(Lineage::PRISTINE);
        let end = match toy.history.pop().unwrap().0.change {
            Change::Answered { said, .. } => said.map(|(answer, spent)| (Ok(answer), spent)),
            Change::Unanswered { why, .. } => why.map(|(why, spent)| (Err(why), spent)),
            other => panic!("{other:?}"),
        };
        assert_eq!(end.lineage(), &both);
        let (is, spent) = end.open(&mut trail);
        assert_eq!(is.as_ref().map(Answer::as_str), came.as_ref().copied());
        assert_eq!(spent, cost.map(Units::new));
    }
}

/// The start is still to come, and the task is over, or of an earlier history.
#[test]
fn g8_what_is_gone_for_good_is_said_first() {
    let mut toy = Toy::default();
    toy.start_over(at(2));
    let me = |key| id(&operator(2), key);
    toy.ask(&me(1), &enqueue("one")).unwrap().unwrap();
    toy.ask(&me(2), &call_off(task(2, 1))).unwrap().unwrap();
    toy.ask(&me(3), &enqueue("two")).unwrap().unwrap();
    let (ada, asked, now) = (start(2, "ada", 1), at(1), at(2));
    let mut keys = 4..;
    for (of, why) in [
        (task(1, 1), Refusal::OtherHistory { asked, now }),
        (task(2, 1), Refusal::Finished { task: task(2, 1) }),
        // She may still come, and so may the last one.
        (task(2, 2), Refusal::Unknown),
        (task(2, 3), Refusal::Unknown),
    ] {
        let mut for_task = say(&ada, "go");
        if let Command::Say { task, .. } = &mut for_task {
            *task = Some(of);
        }
        for command in [claim(&ada, of, &["src"]), noted(&for_task), for_task] {
            let came = toy.ask(&me(keys.next().unwrap()), &command);
            assert_eq!(came, Ok(Err(why.clone())), "{command:?}");
        }
    }
}

/// Asks for everything at every moment, also what names a start, a task, or a history that is still to come.
#[test]
fn g8_what_is_over_never_succeeds_under_any_key() {
    let mut requests = Vec::new();
    for epoch in [1, 2] {
        for generation in 1..=4 {
            let run = start(epoch, "ada", generation);
            let she = Author::Agent(run.clone());
            for author in [operator(1), operator(2), she.clone()] {
                requests.push((author.clone(), enqueue("one")));
                requests.push((author.clone(), say(&run, "one")));
                requests.push((author.clone(), remind(&run, "one")));
                requests.push((author, Command::Dismiss { run: run.clone() }));
            }
            for task in (1..=7).flat_map(|number| [1, 2].map(|epoch| task(epoch, number))) {
                for author in [operator(1), operator(2), she.clone()] {
                    let mut for_task = say(&run, "one");
                    if let Command::Say { task: of, .. } = &mut for_task {
                        *of = Some(task);
                    }
                    requests.push((author.clone(), noted(&for_task)));
                    requests.push((author.clone(), for_task));
                    requests.push((author.clone(), claim(&run, task, &["docs"])));
                    requests.push((author, call_off(task)));
                }
                for command in [
                    write(task, "src/a", None, "new"),
                    write(task, "docs/a", None, "new"),
                    finish(task),
                ] {
                    requests.push((she.clone(), command));
                }
            }
        }
        for number in 1..=7 {
            let barrier = barrier(epoch, number);
            for author in [operator(1), operator(2)] {
                requests.push((author, Command::Clear { barrier }));
            }
        }
    }

    // Each start has two tasks, one after the other. It finishes the first, and the second ends with it.
    let life = |epoch: u64| {
        (1..=3).flat_map(move |round| {
            let run = start(epoch, "ada", round);
            let numbers = [2 * round - 1, 2 * round];
            let [first, second] = numbers.map(|number| task(epoch, number));
            let enqueue = |task: TaskId| {
                let key = 1 + task.number().get();
                Ask(id(&operator(epoch), key), enqueue("one"))
            };
            [
                Join(epoch, "ada", round),
                enqueue(first),
                ask(&run, 1, claim(&run, first, &["src"])),
                ask(&run, 2, finish(first)),
                enqueue(second),
                ask(&run, 3, claim(&run, second, &["src"])),
            ]
        })
    };
    let mut steps: Vec<_> = life(1).collect();
    let barrier = barrier(2, 1);
    let clear = Ask(id(&operator(2), 1), Command::Clear { barrier });
    steps.extend([StartOver(2), clear]);
    steps.extend(life(2));

    let mut toy = Toy::default();
    let (mut over, mut waiting) = (BTreeSet::new(), BTreeSet::new());
    // Which commands came true after they had not, and which were over.
    let [mut later, mut gone] = [(); 2].map(|()| HashSet::new());
    let mut reached = [false; 5];
    for step in &steps {
        let reply = toy.deliver(step);
        assert!(
            !matches!(reply, Reply::Asked(Ok(Err(_)) | Err(_))),
            "{step:?} {reply:?}"
        );
        for (at, (by, command)) in requests.iter().enumerate() {
            // On a copy, so that no answer depends on what was asked before, and every key is new.
            let mut toy = toy.clone();
            let why = match toy.ask(&id(by, 99), command) {
                Ok(Ok(_)) => {
                    assert!(!over.contains(&at), "{by} {command:?}");
                    if waiting.contains(&at) {
                        later.insert(discriminant(command));
                    }
                    continue;
                }
                Ok(Err(refusal)) if refusal.is_over() => match refusal {
                    Refusal::Ended { .. } => 0,
                    Refusal::Finished { .. } => 1,
                    _ => 2,
                },
                Err(unheard) if unheard.is_over() => match unheard {
                    Unheard::Ended { .. } => 3,
                    _ => 4,
                },
                _ => {
                    waiting.insert(at);
                    continue;
                }
            };
            over.insert(at);
            gone.insert(discriminant(command));
            reached[why] = true;
        }
    }
    assert_eq!(reached, [true; 5]);
    assert_eq!((later.len(), gone.len()), (8, 8));
}

/// The same as a note.
fn noted(say: &Command) -> Command {
    let Command::Say {
        to, task, prompt, ..
    } = say.clone()
    else {
        unreachable!()
    };
    let text = prompt;
    Command::Note { to, task, text }
}

/// All starts and all tasks that there are, were, and are still to come, at each moment.
#[test]
fn g8_a_note_is_refused_as_what_is_said_would_be() {
    let (ada, next) = (start(1, "ada", 1), start(1, "ada", 2));
    let steps = [
        Join(1, "ada", 1),
        order(1, enqueue("one")),
        order(2, claim(&ada, 1, &["src"])),
        order(3, enqueue("two")),
        order(4, finish(1)),
        Join(1, "ada", 2),
        order(5, claim(&next, 2, &["src"])),
        StartOver(2),
        Join(2, "ada", 1),
    ];
    let mut toy = Toy::default();
    let mut reached = HashSet::new();
    for step in steps {
        toy.deliver(&step);
        let me = Author::Operator { epoch: toy.now() };
        let ask = id(&me, 99);
        for run in [
            ada.clone(),
            next.clone(),
            start(2, "ada", 1),
            start(1, "bea", 1),
        ] {
            let tasks = [task(1, 1), task(1, 2), task(2, 1)].map(Some);
            for of in tasks.into_iter().chain([None]) {
                let mut say = say(&run, "go");
                if let Command::Say { task, .. } = &mut say {
                    *task = of;
                }
                let [said, noted] =
                    [&say, &noted(&say)].map(|command| toy.clone().ask(&ask, command).unwrap());
                assert_eq!(said, noted, "{run} {of:?}");
                reached.insert(said.err().map(|why| discriminant(&why)));
                // An agent may not, also not to itself, and whatever else is in the way.
                if let Some(she) = toy.live.get(&agent("ada")) {
                    let hers = id(&Author::Agent(she.clone()), 99);
                    let came = toy.clone().ask(&hers, &self::noted(&say));
                    assert_eq!(came, Ok(Err(Refusal::NotYours)));
                }
            }
        }
    }
    // It was done, the start was over or still to come, and the task was over, not held, or of another history.
    assert_eq!(reached.len(), 6);

    // It costs nothing, so it goes on when nothing is left. But there is only so much room, until one of them ends.
    let first = Toy {
        budget: Some(0),
        ..Toy::default()
    };
    let more = |key, at: &str| order(key, remind(&ada, at));
    act_in(
        &first,
        &[
            (Join(1, "ada", 1), joined(&ada)),
            (order(1, say(&ada, "go")), refused(Refusal::Spent)),
            (more(2, "one"), done(Done::UnderWay)),
            (more(3, "two"), done(Done::UnderWay)),
            (more(4, "three"), refused(Refusal::Full)),
            (watch(&ada, 2), gets(3)),
            (watch(&ada, 3), gets(4)),
            (more(5, "four"), done(Done::UnderWay)),
        ],
    );
}

/// The start or the history that it is of is still to come. So the key below it is not spent, and a copy is taken up.
#[test]
fn g12_what_came_too_early_uses_no_key() {
    let run = start(1, "ada", 1);
    let [asked, now] = [2, 1].map(at);
    for (by, why, then) in [
        (
            Author::Agent(run.clone()),
            Unheard::Unknown { run: run.clone() },
            (Join(1, "ada", 1), joined(&run)),
        ),
        (
            operator(2),
            Unheard::OtherHistory { asked, now },
            (StartOver(2), Reply::Nothing),
        ),
    ] {
        let [low, high] = [1, 2].map(|key| Ask(id(&by, key), enqueue("one")));
        act(&[
            (high.clone(), unheard(why)),
            then,
            (low, enqueued(task(by.epoch().number().get(), 1))),
            (high, enqueued(task(by.epoch().number().get(), 2))),
        ]);
    }
}

/// Such as one that was added by mistake. Without this it could go only to somebody who takes it first.
#[test]
fn the_operator_can_call_off_a_task_that_nobody_holds() {
    let ada = start(1, "ada", 1);
    let task = task(1, 1);
    let over = Refusal::Finished { task };
    let failed = |task| Command::Finish {
        task: Named::named(task),
        how: TaskEnd::Failed,
    };
    act(&[
        (Join(1, "ada", 1), joined(&ada)),
        (order(1, enqueue("one")), enqueued(1)),
        (ask(&ada, 1, call_off(1)), refused(Refusal::NotNow { task })),
        (order(2, finish(1)), refused(Refusal::NotNow { task })),
        (order(3, call_off(1)), done(Done::Finished)),
        (order(3, call_off(1)), done(Done::Finished)),
        (order(4, call_off(1)), refused(over.clone())),
        (ask(&ada, 2, claim(&ada, 1, &["src"])), refused(over)),
        // What it might have taken is free.
        (order(5, enqueue("two")), enqueued(2)),
        (ask(&ada, 3, claim(&ada, 2, &["src"])), claimed()),
        (order(6, enqueue("three")), enqueued(3)),
        (order(7, failed(3)), done(Done::Finished)),
        (order(8, call_off(4)), refused(Refusal::Unknown)),
    ]);
}

#[test]
fn a_claim_without_scopes_takes_the_task_and_nobody_writes_for_it() {
    let ada = start(1, "ada", 1);
    let taken = Refusal::NotNow { task: task(1, 1) };
    let nothing = claim(&ada, 1, &[]);
    act(&[
        (Join(1, "ada", 1), joined(&ada)),
        (order(1, enqueue("one")), enqueued(1)),
        (order(2, nothing.clone()), claimed()),
        (order(3, nothing.clone()), refused(taken)),
        (
            ask(&ada, 1, write(1, "a", None, "new")),
            refused(Refusal::NotLeased { task: task(1, 1) }),
        ),
        (
            order(4, Command::Dismiss { run: ada.clone() }),
            done(Done::Dismissed),
        ),
        (order(5, nothing), refused(Refusal::Ended { run: ada })),
    ]);
}
