//! What a caller can rely on, whatever becomes of a message, and wherever they stop waiting. The calls go to the small
//! engine of this test over a line that loses, repeats, and delays what it is given.

use core::error::Error as _;
use core::fmt;
use core::future::{poll_fn, ready};
use core::pin::{Pin, pin};
use core::task::{Context, Poll, Waker};
use std::sync::{Arc, LazyLock, Mutex, MutexGuard, PoisonError};

use wolves::gang::{Agent, Call, CallError, Engine, Gang, Missed, Operator, Page, UnderWay};

use super::*;

/// How all that is under way ends: what comes of a `Say`, how much the store does of a `Write`, and whether the engine
/// hears so. With `None` nothing ends by itself.
type Ends = Option<(Said, Part, bool)>;

fn well() -> Ends {
    Some((from_files(Ok("done"), Some(2)), Part::All, true))
}

fn badly(why: Silence, part: Part, is_heard: bool) -> Ends {
    Some((from_files(Err(why), None), part, is_heard))
}

/// The ask that it tells of.
fn ask_of(change: &mut Change) -> Option<&mut AskId> {
    match change {
        Change::Asked { ask, .. }
        | Change::Answered { ask, .. }
        | Change::Unanswered { ask, .. }
        | Change::Written { ask, .. }
        | Change::Noted { ask, .. } => Some(ask),
        _ => None,
    }
}

impl Toy {
    fn end_all(&mut self, ends: &Ends) {
        let Some((said, part, is_heard)) = ends else {
            return;
        };
        for say in self.says.clone() {
            self.deliver(&Bring(say.to, say.ask, said.clone()));
        }
        for write in self.writes.clone() {
            self.deliver(&Carry(write.ask, *part, *is_heard));
        }
    }

    /// The lineage of what is in the file now: that of the place, and that of all that agents may have put there.
    fn lineage_in(&self, place: &str) -> Lineage {
        let written = self.lineages.get(&one_name(&file(place)));
        let lineage = lineage_of(place);
        written.map_or(lineage.clone(), |written| written.join(&lineage))
    }

    fn is_folder(&self, place: &str) -> bool {
        let folder = one_name(&file(place)) + "/";
        let mut names = self.store.files.keys();
        names.any(|name| name.starts_with(&folder))
    }

    /// The entry that ended it, if the engine still has it, or `None` as long as it is under way.
    fn end_of(&self, ask: &AskId) -> Option<Result<Entry, Unheard>> {
        if let Err(why) = self.is_now(ask.by.epoch()) {
            return Some(Err(why));
        }
        let mut open = self.says.iter().map(|say| &say.ask);
        let mut written = self.writes.iter().map(|write| &write.ask);
        let mut noted = self.notes.iter().map(|note| &note.ask);
        if open.any(|it| it == ask) || written.any(|it| it == ask) || noted.any(|it| it == ask) {
            return None;
        }
        let mut kept = self.history[self.forgotten..].iter().rev().cloned();
        let last = kept.find_map(|Kept(mut it)| {
            (ask_of(&mut it.change).as_deref() == Some(ask)).then_some(it)
        });
        let key = ask.key;
        let highest = self.outcomes.get(&ask.by).map(|&(highest, ..)| highest);
        let is_over = match &ask.by {
            Author::Agent(run) => self.is_there(run).err().filter(Unheard::is_over),
            _ => None,
        };
        let never = match highest {
            Some(highest) if key <= highest => Unheard::KeySpent { key, highest },
            _ => is_over.unwrap_or(Unheard::Unused { key }),
        };
        Some(last.ok_or(never))
    }

    /// The lineage of what whoever waits for this end reads. An engine keeps it with the end. This one looks it up,
    /// also in entries that nobody gets any more.
    fn told_by(&self, end: &Entry) -> Option<Lineage> {
        match &end.change {
            Change::Answered { said, .. } => Some(said.lineage().clone()),
            Change::Unanswered { why, .. } => Some(why.lineage().clone()),
            Change::Written {
                ask,
                how: WriteEnd::Landed,
            } => self.history.iter().find_map(|Kept(it)| match &it.change {
                Change::Asked {
                    ask: asked,
                    command,
                    ..
                } if asked == ask => lineage_of_text(command).cloned(),
                _ => None,
            }),
            _ => None,
        }
    }
}

/// The line gave up, and nobody knows what became of the message. This shows more than anybody should see.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Lost;

const PASSWORD: &str = "tcp://ada:hush@line";

impl fmt::Display for Lost {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(PASSWORD)
    }
}

impl core::error::Error for Lost {}

/// What the engine says instead of the truth.
#[derive(Clone, Debug, Default)]
struct Lies {
    /// How an ask went.
    done: Option<Done>,
    /// Why nothing is done, or not heard, whatever it is.
    refusal: Option<Refusal>,
    unheard: Option<Unheard>,
    /// What ended it.
    change: Option<Change>,
    /// Where an entry stands.
    at: Option<Revision>,
    /// Which start has begun, and which keys an operator has.
    run: Option<Incarnation>,
    keys: Option<(GangEpoch, Key)>,
    /// What comes next where the history has a gap.
    next: Option<Entry>,
}

impl Lies {
    fn told(self, entry: Entry) -> Entry {
        Entry::new(
            self.at.unwrap_or(entry.at),
            self.change.unwrap_or(entry.change),
        )
    }

    fn or<T>(self, reply: Result<T, Refusal>) -> Result<T, Refusal> {
        self.refusal.map_or(reply, Err)
    }

    fn or_heard<T>(self, reply: Result<T, Unheard>) -> Result<T, Missed<Lost>> {
        Ok(self.unheard.map_or(reply, Err)?)
    }
}

type Late = Box<dyn FnMut(&mut Toy) + Send>;

#[derive(Default)]
struct World {
    toy: Toy,
    ends: Ends,
    lies: Lies,
    sent: u64,
    /// After which key the last program that is the operator began, and how often somebody has joined.
    begun: Option<u64>,
    joins: u64,
    /// Whether each join is sent twice, because the first reply gets lost.
    insists: bool,
    /// Who has waited last, and how many wait now.
    waiter: Option<Author>,
    waiting: usize,
    /// How often the line has broken, and which starts and operators were given over the one that is there now.
    line: usize,
    given: Vec<Author>,
    /// What comes after the next message of anybody.
    late: Option<Late>,
    /// How much more can go wrong.
    troubles: usize,
    /// Which way this course takes at each turn, out of how many, and how many turns it has taken.
    turns: Vec<(usize, usize)>,
    taken: usize,
}

impl World {
    /// Takes one of so many ways. Only on the first nothing goes wrong.
    fn turn(&mut self, ways: usize) -> usize {
        if self.troubles == 0 {
            return 0;
        }
        if self.taken == self.turns.len() {
            self.turns.push((0, ways));
        }
        let (way, _) = self.turns[self.taken];
        self.taken += 1;
        self.troubles -= usize::from(way > 0);
        way
    }

    /// It comes, or comes twice, or only the reply gets lost, or all of it, or it is late.
    fn carry<T>(&mut self, mut act: impl FnMut(&mut Toy) -> T + Send + 'static) -> Result<T, Lost> {
        self.sent += 1;
        let (late, way) = (self.late.take(), self.turn(5));
        let times = [1, 2, 1, 0, 0][way];
        let came = (0..times).map(|_| act(&mut self.toy)).last();
        if way == 4 {
            self.late = Some(Box::new(move |toy| drop(act(toy))));
        }
        if let Some(mut late) = late {
            late(&mut self.toy);
        }
        came.filter(|_| way < 2).ok_or(Lost)
    }
}

/// How many keys each program of the operator has for itself.
const KEYS: u64 = 1 << 32;

/// It has no `Debug`, so nothing that has it can show it.
#[derive(Clone)]
struct Line(Arc<Mutex<World>>);

/// Two free tasks, a file in each folder, and a place that a broken write has shut.
static GROUND: LazyLock<Toy> = LazyLock::new(|| {
    let (ada, mut toy) = (start(1, "ada", 1), Toy::default());
    let broken = ask(&ada, 2, write(1, "docs/shut", None, "x"));
    for message in [
        Join(1, "ada", 1),
        order(1, enqueue("one")),
        order(2, enqueue("two")),
        ask(&ada, 1, claim(&ada, 1, &["docs"])),
        broken,
        Carry(id(&Author::Agent(ada), 2), Part::Half, false),
        put("src/a", Some("old")),
        put("docs/a", Some("notes")),
    ] {
        toy.deliver(&message);
    }
    toy
});

/// One who waits, until this is dropped.
struct Waiting(Line);

impl Drop for Waiting {
    fn drop(&mut self) {
        // Also after a check has failed meanwhile, or that would end the whole run and name no test.
        let world = self.0.0.lock();
        world.unwrap_or_else(PoisonError::into_inner).waiting -= 1;
    }
}

/// Is pending once.
async fn pause() {
    let mut left = 0..1;
    poll_fn(|_| left.next().map_or(Poll::Ready(()), |_| Poll::Pending)).await;
}

impl Line {
    fn new(ends: &Ends) -> Self {
        let (toy, ends) = (GROUND.clone(), ends.clone());
        let world = World {
            toy,
            ends,
            ..World::default()
        };
        Self(Arc::new(Mutex::new(world)))
    }

    fn world(&self) -> MutexGuard<'_, World> {
        self.0.lock().unwrap()
    }

    fn toy(&self) -> Toy {
        self.world().toy.clone()
    }

    fn lies(&self) -> Lies {
        self.world().lies.clone()
    }

    fn deliver(&self, message: &Message) -> Reply {
        self.world().toy.deliver(message)
    }

    /// From now on it is another line, over which nothing has been given yet. What was sent over the last one may still
    /// arrive, but no reply to it does.
    fn connect_anew(&self) {
        let mut world = self.world();
        world.line += 1;
        world.given.clear();
    }

    fn begins_to_wait(&self, by: Option<&Author>) -> Waiting {
        let mut world = self.world();
        world.waiter = by.cloned();
        world.waiting += 1;
        Waiting(self.clone())
    }

    fn may_speak(&self, by: &Author) -> Result<(), Unheard> {
        let is_given = self.world().given.contains(by);
        is_given.then_some(()).ok_or(Unheard::NotYours)
    }

    /// Goes to the engine and back.
    async fn trip<T>(
        &self,
        act: impl FnMut(&mut Toy) -> T + Send + 'static,
    ) -> Result<T, Missed<Lost>> {
        let line = self.world().line;
        pause().await;
        let came = self.world().carry(act);
        pause().await;
        let is_there = self.world().line == line;
        let came = came.and_then(|came| is_there.then_some(came).ok_or(Lost));
        came.map_err(Missed::Lost)
    }

    /// Waits for it, unless this course drops it before.
    fn drive<F: IntoFuture>(&self, future: F) -> Option<F::Output> {
        poll(future, || self.world().turn(2) == 0)
    }
}

/// Whether it need not be tried again. Only what is dropped or lost is.
fn is_heard(came: Option<Heard<()>>) -> bool {
    let lost = |why| assert_eq!(why, CallError::Lost(Lost));
    came.is_some_and(|came| came.map_err(lost).is_ok())
}

/// Polls it as long as it goes on.
fn poll<F: IntoFuture>(future: F, mut goes_on: impl FnMut() -> bool) -> Option<F::Output> {
    let mut future = pin!(future.into_future());
    for _ in 0..99 {
        if !goes_on() {
            return None;
        }
        let mut context = Context::from_waker(Waker::noop());
        if let Poll::Ready(came) = future.as_mut().poll(&mut context) {
            return Some(came);
        }
    }
    panic!("it waits for ever")
}

fn poll_for<F: IntoFuture>(polls: usize, future: F) -> Option<F::Output> {
    let mut left = 0..polls;
    poll(future, || left.next().is_some())
}

fn now<F: IntoFuture>(future: F) -> F::Output {
    poll(future, || true).unwrap()
}

/// The messages want names that last.
fn lasting(name: &str) -> &'static str {
    let mut all = [
        "ada",
        "bea",
        "src/a",
        "src/b",
        "docs/a",
        "docs/none",
        "docs",
        "SRC/A",
    ]
    .into_iter();
    all.find(|it| *it == name).unwrap()
}

/// What is in `src` came from the web, and the rest from the files.
fn lineage_of(place: &str) -> Lineage {
    let files = from_files(Ok(""), None).lineage().clone();
    if one_name(&file(place)).starts_with("src") {
        web()
    } else {
        files
    }
}

/// Says no to a start that is over, and to anybody of an earlier history.
fn can_ask(toy: &Toy, by: &Author) -> Result<(), Unheard> {
    match by {
        Author::Agent(run) => toy.is_there(run),
        _ => toy.is_now(by.epoch()),
    }
}

fn web_and_files() -> Lineage {
    web().join(&lineage_of("docs"))
}

impl Engine for Line {
    type Error = Lost;

    async fn now(&self) -> Result<Revision, Missed<Lost>> {
        let now = self.trip(|toy| toy.revision()).await?;
        self.lies().or_heard(Ok(now))
    }

    async fn operator(&self) -> Result<(GangEpoch, Key), Missed<Lost>> {
        let last = {
            let mut world = self.world();
            let epoch = world.toy.now();
            let used = world.toy.outcomes.get(&Author::Operator { epoch });
            let used = used.map_or(0, |(key, ..)| key.get());
            let next = world.begun.map_or(0, |last| last.saturating_add(KEYS));
            *world.begun.insert(used.max(next))
        };
        let begun = self.trip(move |toy| (toy.now(), Key::new(last))).await?;
        let lies = self.lies();
        let begun = lies.keys.unwrap_or(begun);
        let epoch = begun.0;
        self.world().given.push(Author::Operator { epoch });
        lies.or_heard(Ok(begun))
    }

    async fn join(&self, agent: &AgentId) -> Result<Result<Incarnation, Refusal>, Missed<Lost>> {
        let message = {
            let mut world = self.world();
            world.joins += 1;
            // The first one was before this line.
            Join(
                world.toy.now().number().get(),
                lasting(agent.as_str()),
                world.joins + 1,
            )
        };
        if self.world().insists {
            // A connection may do so until it hears.
            let first = message.clone();
            self.trip(move |toy| drop(toy.deliver(&first))).await?;
        }
        let Reply::Joined(run) = self.trip(move |toy| toy.deliver(&message)).await? else {
            unreachable!()
        };
        let mut lies = self.lies();
        let run = lies.run.take().map_or(run, Ok);
        let given = run.iter().cloned().map(Author::Agent);
        self.world().given.extend(given);
        let why = lies.refusal.take();
        lies.or_heard(run.map(|run| why.map_or(Ok(run), Err)))
    }

    async fn leave(&self, run: &Incarnation) -> Result<(), Missed<Lost>> {
        self.may_speak(&Author::Agent(run.clone()))?;
        let message = Leave(run.clone());
        let left = self.trip(move |toy| match toy.deliver(&message) {
            Reply::Left(Err(why)) if !why.is_over() => Err(why),
            _ => Ok(()),
        });
        let left = left.await?;
        self.lies().or_heard(left)
    }

    async fn beat(&self, run: &Incarnation) -> Result<(), Missed<Lost>> {
        self.may_speak(&Author::Agent(run.clone()))?;
        let run = run.clone();
        let heard = self.trip(move |toy| toy.is_there(&run)).await?;
        self.lies().or_heard(heard)
    }

    async fn ask(&self, ask: &AskId, command: &Command) -> Result<Outcome, Missed<Lost>> {
        self.may_speak(&ask.by)?;
        let message = Ask(ask.clone(), command.clone());
        let Reply::Asked(came) = self.trip(move |toy| toy.deliver(&message)).await? else {
            unreachable!()
        };
        let mut lies = self.lies();
        let came = lies.done.take().map_or(came, |done| Ok(Ok(done)));
        let came = lies.refusal.take().map_or(came, |why| Ok(Err(why)));
        lies.or_heard(came)
    }

    async fn wait(&self, by: Option<&Author>, ask: &AskId) -> Result<Entry, Missed<Lost>> {
        by.map_or(Ok(()), |by| self.may_speak(by))?;
        let _waiting = self.begins_to_wait(by);
        let (by, ask, ends) = (by.cloned(), ask.clone(), self.world().ends.clone());
        let look = move |toy: &mut Toy| {
            toy.end_all(&ends);
            let end = toy.end_of(&ask);
            if let (Some(Author::Agent(run)), Some(Ok(entry))) = (&by, &end)
                && let Some(lineage) = toy.told_by(entry)
            {
                toy.reads(run.agent(), &lineage);
            }
            end
        };
        loop {
            if let Some(end) = self.trip(look.clone()).await? {
                let end = end.map(|entry| self.lies().told(entry));
                return self.lies().or_heard(end);
            }
        }
    }

    async fn watch(
        &self,
        by: Option<&Author>,
        after: Revision,
    ) -> Result<Result<Entry, Gap>, Missed<Lost>> {
        by.map_or(Ok(()), |by| self.may_speak(by))?;
        let _waiting = self.begins_to_wait(by);
        let by = by.cloned();
        let look = move |toy: &mut Toy| {
            let Reply::Watched(next) = toy.deliver(&Watch(by.clone(), after)) else {
                unreachable!()
            };
            let entry = |at: Revision| toy.history[at.count() as usize - 1].0.clone();
            Ok(next?.map(|at| at.map(entry)).transpose())
        };
        loop {
            if let Some(entry) = self.trip(look.clone()).await?.transpose() {
                let lies = self.lies();
                let next = lies.next.clone();
                let entry = entry.map(|it| it.map(|entry| lies.told(entry)));
                let entry = entry.map(|it| it.or_else(|gap| next.ok_or(gap)));
                return self.lies().or_heard(entry);
            }
        }
    }

    async fn read(
        &self,
        by: &Author,
        place: &ScopePath,
    ) -> Result<Result<Option<(Revision, Parcel<Contents>)>, Refusal>, Missed<Lost>> {
        self.may_speak(by)?;
        let (by, place) = (by.clone(), lasting(place.as_str()));
        let look = move |toy: &mut Toy| {
            can_ask(toy, &by)?;
            if toy.is_folder(place) {
                return Ok(Err(Refusal::Unsupported));
            }
            let Reply::Read(Some((at, bytes))) = toy.deliver(&Read(place)) else {
                return Ok(Ok(None));
            };
            let Ok(contents) = Contents::new(bytes) else {
                return Ok(Err(Refusal::Unsupported));
            };
            let lineage = toy.lineage_in(place);
            if let Author::Agent(run) = &by {
                toy.reads(run.agent(), &lineage);
            }
            Ok(Ok(Some((at, Parcel::new(lineage, contents)))))
        };
        let found = self.trip(look).await?;
        let lies = self.lies();
        let told = |(at, contents)| (lies.at.unwrap_or(at), contents);
        let found = found.map(|found| lies.clone().or(found.map(|page| page.map(told))));
        lies.or_heard(found)
    }
}

/// Plays the course in every way in which things can go wrong, for as many of them as it allows.
fn every_way(ends: &Ends, course: impl Fn(&Line)) {
    let mut turns = Vec::new();
    loop {
        let line = Line::new(ends);
        line.world().turns = turns;
        course(&line);
        turns = core::mem::take(&mut line.world().turns);
        // The last turn that has a way left takes that.
        while turns.pop_if(|(way, ways)| *way + 1 == *ways).is_some() {}
        let Some((way, _)) = turns.last_mut() else {
            return;
        };
        *way += 1;
    }
}

/// Everybody who asks. The operator and ada have read `src/a`, and she holds the first task, with `src`.
#[derive(Debug)]
struct Stage {
    me: Operator<Line>,
    ada: Agent<Line>,
    page: Page,
}

/// The task of that number in the first history.
fn job(number: u64) -> TaskId {
    task(1, number)
}

type Heard<T> = Result<T, CallError<Lost>>;

macro_rules! same_if_equal {
    ($($kind:ty)*) => {
        $(impl Same for $kind {
            fn same(&self, other: &Self) -> bool {
                self == other
            }
        })*
    };
}

/// What an agent answers, and what that has cost.
type Turn = (Answer, Option<Units>);

same_if_equal!(() TaskId AskId Turn);

/// Two gangs never have an equal page, and each course has a gang of its own.
impl Same for Page {
    fn same(&self, other: &Self) -> bool {
        // This shows the place and the revision.
        (self.text(), format!("{self:?}")) == (other.text(), format!("{other:?}"))
    }
}

fn assert_same<T: Debug + Same>(one: &Heard<T>, other: &Heard<T>) {
    let is_same = match (one, other) {
        (Ok(one), Ok(other)) => one.same(other),
        (one, other) => one.as_ref().err() == other.as_ref().err(),
    };
    assert!(is_same, "{one:?} {other:?}");
}

fn ada() -> Incarnation {
    start(1, "ada", 2)
}

impl Stage {
    fn begin(line: &Line) -> Self {
        let gang = Gang::new(line.clone());
        let mut me = now(gang.operator()).unwrap();
        let mut ada = now(gang.join("ada")).unwrap();
        now(ada.claim(job(1), ["src"])).unwrap();
        let page = now(me.read("src/a")).unwrap();
        assert_eq!(page.place(), &file("src/a"));
        assert_eq!(now(ada.read("src/a")).unwrap(), page);
        Self { me, ada, page }
    }

    fn trails(&self) -> [Lineage; 2] {
        [self.me.trail(), self.ada.trail()].map(|trail| trail.current().clone())
    }

    /// The same one asks for something else, and then all that is under way ends.
    fn go_on(&mut self, by: &Author, line: &Line) -> Toy {
        if *by == operator(1) {
            now(self.me.enqueue("later")).unwrap();
        } else {
            let unknown = Err(CallError::Refused(Refusal::Unknown));
            assert_eq!(now(self.ada.claim(job(9), [])), unknown);
        }
        let ends = line.world().ends.clone();
        line.world().toy.end_all(&ends);
        line.toy()
    }
}

type Make<T> = for<'a> fn(&'a mut Stage) -> Call<'a, Line, T>;

type Soon<'a, T> = Pin<Box<dyn Future<Output = Heard<T>> + 'a>>;

/// What comes after a call: the wait for what is under way then, or nothing.
type Then<T, U> = for<'a> fn(&'a mut Stage, &'a T) -> Soon<'a, U>;

/// It is over at once.
fn at_once<'a, T: Clone>(_: &'a mut Stage, it: &'a T) -> Soon<'a, T> {
    Box::pin(ready(Ok(it.clone())))
}

/// Nobody waits for it.
fn its_name<'a, T>(_: &'a mut Stage, it: &'a UnderWay<T>) -> Soon<'a, AskId> {
    Box::pin(ready(Ok(it.id().clone())))
}

fn i_wait<'a, T>(s: &'a mut Stage, it: &'a UnderWay<T>) -> Soon<'a, T> {
    Box::pin(s.me.wait(it))
}

fn she_waits<'a, T>(s: &'a mut Stage, it: &'a UnderWay<T>) -> Soon<'a, T> {
    Box::pin(s.ada.wait(it))
}

/// Both steps, if nothing goes wrong.
async fn both_steps<T, U>(stage: &mut Stage, make: Make<T>, then: Then<T, U>) -> Heard<U> {
    let it = make(stage).await?;
    then(stage, &it).await
}

/// Both steps of a write, as in the example at [`Agent::write`].
async fn writes(ada: &mut Agent<Line>, task: TaskId, page: &Page, text: &str) -> Heard<Page> {
    let write = ada.write(task, page, text).await?;
    ada.wait(&write).await
}

/// Both steps of what the operator says for no task, for up to 3 units.
async fn talks(me: &mut Operator<Line>, to: &Incarnation, text: &str) -> Heard<Turn> {
    let turn = me.say(to, None, text, 3).await?;
    me.wait(&turn).await
}

/// Tries one step until it is heard, or gives it up. At each point the engine is where it can be.
fn insist<T>(
    line: &Line,
    here: &[Toy],
    mut again: impl FnMut() -> Option<Heard<T>>,
) -> Option<Heard<T>> {
    loop {
        let heard = again();
        assert!(here.contains(&line.toy()));
        if !matches!(heard, None | Some(Err(CallError::Lost(Lost)))) {
            return heard;
        } else if line.world().turn(2) > 0 {
            return None;
        }
    }
}

/// Makes the call, which has to ask for that command, and does what comes after it, which has to give what is expected,
/// in every way in which three things go wrong. Tries each step until it is heard, or gives it up. Returns the trails
/// after that. G12, G22, G23, and G24.
fn stands<T, U: Debug + Same>(
    ends: &Ends,
    make: Make<T>,
    then: Then<T, U>,
    asked: &Command,
    expected: &Heard<U>,
) -> [Lineage; 2] {
    let ask = make(&mut Stage::begin(&Line::new(ends))).id().cloned();
    let ask = ask.unwrap();
    // What the engine can have come to when the caller stops, and after the next call.
    let (mut here, mut later) = (Vec::new(), Vec::new());
    for polls in 0..7 {
        let line = Line::new(ends);
        let mut stage = Stage::begin(&line);
        poll_for(polls, both_steps(&mut stage, make, then));
        here.push(line.toy());
        later.push(stage.go_on(&ask.by, &line));
    }

    let line = Line::new(ends);
    let mut stage = Stage::begin(&line);
    let before = stage.trails();
    let mut call = make(&mut stage);
    // To await it again gives the same, and nobody has read anything by that.
    let steps = [(); 2].map(|()| now(&mut call));
    drop(call);
    assert_eq!(stage.trails(), before);
    // To wait again gives the same too.
    for it in steps.iter().flat_map(|it| [it; 2]) {
        let heard = match it {
            Ok(it) => now(then(&mut stage, it)),
            Err(why) => Err(why.clone()),
        };
        assert_same(&heard, expected);
    }
    let (toy, after) = (line.toy(), stage.trails());
    assert_eq!(here.last(), Some(&toy));
    assert!((0..2).all(|who| before[who].flows_to(&after[who])));
    let mut history = toy.history.iter().map(|Kept(entry)| &entry.change);
    assert!(history.any(|change| match change {
        Change::Asked {
            ask: it, command, ..
        } => *it == ask && command.same(asked),
        _ => false,
    }));
    // It gives a no exactly if the history has that, and says that nothing was done exactly if the history does.
    let no = expected.as_ref().err();
    assert_eq!(no, no_in(&toy, &ask).as_ref());
    let mut history = toy.history.iter().map(|Kept(entry)| &entry.change);
    let is_as_before = history.any(|change| match change {
        Change::Asked {
            ask: it, outcome, ..
        } => *it == ask && outcome.is_err(),
        Change::Written { ask: it, how } => *it == ask && *how == WriteEnd::Untouched,
        _ => false,
    });
    assert_eq!(no.is_some_and(CallError::nothing_was_done), is_as_before);

    every_way(ends, |line| {
        let mut stage = Stage::begin(line);
        line.world().troubles = 3;
        let mut call = make(&mut stage);
        let it = insist(line, &here, || line.drive(&mut call));
        drop(call);
        assert_eq!(stage.trails(), before);
        let heard = match it {
            Some(Ok(it)) => insist(line, &here, || line.drive(then(&mut stage, &it))),
            Some(Err(why)) => Some(Err(why)),
            None => None,
        };
        line.world().troubles = 0;
        if let Some(heard) = &heard {
            assert_same(heard, expected);
            assert_eq!(line.toy(), toy);
        }
        let trails = if heard.is_some() { &after } else { &before };
        assert_eq!(stage.trails(), *trails);
        assert!(later.contains(&stage.go_on(&ask.by, line)));
    });
    after
}

type NoIn = fn(&Toy, &AskId) -> Option<CallError<Lost>>;

/// The no that the history has for this ask.
fn no_in(toy: &Toy, ask: &AskId) -> Option<CallError<Lost>> {
    match toy.end_of(ask)?.unwrap().change {
        Change::Asked { outcome, .. } => outcome.err().map(CallError::Refused),
        Change::Unanswered { why, .. } => {
            let (why, spent) = why.open(&mut Trail::new(web()));
            Some(CallError::Unanswered { why, spent })
        }
        Change::Written { how, .. } => match how {
            WriteEnd::Landed => None,
            WriteEnd::Untouched => Some(CallError::Untouched),
            WriteEnd::Unknown { barrier } => Some(CallError::MaybeWritten { barrier }),
        },
        _ => None,
    }
}

/// Stops at every point. Then the author is over: ada is dismissed, and another program is the operator. To await the
/// call again gives what came of it, as long as the engine keeps that for its author, and never makes up a no. Whoever
/// holds what is under way has its end in any case, and so has whoever has the name. G22 and G23.
fn outlasts<T, U: Debug>(ends: &Ends, make: Make<T>, then: Then<T, U>, no_in: NoIn) {
    let mut came_in_time = [0; 2];
    for (polls, holds) in (0..7).flat_map(|polls| [(polls, false), (polls, true)]) {
        let line = Line::new(ends);
        let mut s = Stage::begin(&line);
        let mut other = now(Gang::new(line.clone()).operator()).unwrap();
        let mut left = 0..polls;
        let mut goes_on = || left.next().is_some();
        let mut call = make(&mut s);
        let ask = call.id().unwrap().clone();
        let mut steps = Vec::from_iter(poll(&mut call, &mut goes_on));
        let mut call = Some(call);
        if let (true, Some(Ok(it))) = (holds, steps.first()) {
            // Whoever holds it does not ask again, and stops in the wait.
            call = None;
            poll(then(&mut s, it), &mut goes_on);
        }
        now(other.dismiss(&ada())).unwrap();
        let toy = line.toy();
        let mut history = toy.history.iter().map(|Kept(entry)| &entry.change);
        let was_asked = history.any(|it| matches!(it, Change::Asked { ask: it, .. } if *it == ask));
        came_in_time[usize::from(was_asked)] += 1;
        let is_held = call.is_none();
        if let Some(mut call) = call {
            steps = [(); 2].map(|()| now(&mut call)).into();
        }
        for it in steps.iter().flat_map(|it| [it; 2]) {
            // With nobody who answers, this comes at once too.
            let heard = match it {
                Ok(it) => now(then(&mut s, it)),
                Err(why) => Err(why.clone()),
            };
            if let Err(CallError::Unheard(why)) = &heard {
                // This engine keeps only the last thing that the operator asked for.
                assert!(
                    !was_asked || matches!(why, Unheard::KeySpent { .. }),
                    "{why:?}"
                );
                assert!(!was_asked || ask.by == operator(1));
                assert!(!is_held);
            } else {
                assert!(was_asked);
                assert_eq!(heard.err(), no_in(&line.toy(), &ask), "{polls}");
            }
        }
        let end = poll_for(9, Gang::new(line.clone()).wait(&ask));
        assert_eq!(matches!(end, Some(Err(_))), !was_asked, "{end:?}");
        let toy = line.toy();
        let is_open = toy.says.iter().any(|say| say.ask == ask)
            || toy.writes.iter().any(|write| write.ask == ask)
            || toy.notes.iter().any(|note| note.ask == ask);
        assert_eq!(end.is_none(), is_open, "{end:?}");
    }
    assert!(came_in_time.iter().all(|times| *times > 3));
}

#[test]
fn g22_what_came_of_a_call_can_be_had_when_its_author_is_over() {
    let write: Make<_> = |s| s.ada.write(job(1), &s.page, "new");
    let she_says: Make<_> = |s| s.ada.say(job(1), "go", 3);
    let i_say: Make<_> = |s| s.me.say(&ada(), job(1), "go", 3);
    for ends in [&well(), &badly(Silence::Failed, Part::Half, false)] {
        outlasts(ends, write, she_waits, no_in);
        outlasts(ends, she_says, she_waits, no_in);
        outlasts(ends, i_say, i_wait, no_in);
    }
    // The calls themselves end well as soon as it is under way, whether anybody answers or not.
    for ends in [&None, &well(), &badly(Silence::Failed, Part::All, true)] {
        outlasts(ends, write, its_name, |_, _| None);
        outlasts(ends, she_says, its_name, |_, _| None);
        outlasts(ends, i_say, its_name, |_, _| None);
    }
    outlasts(&None, |s| s.ada.claim(job(2), ["docs/a"]), at_once, no_in);
    // This one is refused.
    outlasts(&None, |s| s.ada.claim(job(1), []), at_once, no_in);
    outlasts(&None, |s| s.ada.finish(job(1)), at_once, no_in);
    outlasts(&None, |s| s.me.enqueue("three"), at_once, no_in);
    let i_note: Make<_> = |s| s.me.note(&ada(), job(1), "mind the tests");
    outlasts(&None, i_note, at_once, no_in);
    outlasts(&None, |s| s.me.cancel(job(2)), at_once, no_in);
    outlasts(&None, |s| s.me.clear(barrier(1, 1)), at_once, no_in);
}

#[test]
fn g22_a_call_is_one_ask_however_often_it_is_awaited() {
    let (ends, barrier, run) = (&well(), barrier(1, 1), ada());
    let title = Parcel::new(web(), TaskTitle::new("three").unwrap());
    let three = Command::Enqueue { title };
    stands(
        ends,
        |s| s.me.enqueue("three"),
        at_once,
        &three,
        &Ok(job(3)),
    );
    // Whoever does not wait has only the name of it.
    let (go, hers) = (say(&run, "go"), id(&Author::Agent(ada()), 2));
    stands(ends, |s| s.ada.say(None, "go", 3), its_name, &go, &Ok(hers));
    let i_say: Make<_> = |s| s.me.say(&ada(), None, "go", 3);
    stands(ends, i_say, its_name, &go, &Ok(id(&operator(1), 3)));
    // A note gives no more than that.
    let i_note: Make<_> = |s| s.me.note(&ada(), None, "go");
    let mine = Ok(id(&operator(1), 3));
    stands(ends, i_note, at_once, &remind(&ada(), "go"), &mine);

    let (task, how) = (job(1), TaskEnd::Failed);
    let (claim, failed) = (claim(&run, 2, &["docs/a"]), Command::Finish { task, how });
    let orders: [(Make<()>, _); 9] = [
        (|s| s.me.claim_for(&ada(), job(2), ["docs/a"]), &claim),
        (|s| s.ada.claim(job(2), ["docs/a"]), &claim),
        (|s| s.me.finish(job(1)), &finish(1)),
        (|s| s.ada.finish(job(1)), &finish(1)),
        (|s| s.me.fail(job(1)), &failed),
        (|s| s.ada.fail(job(1)), &failed),
        (|s| s.me.cancel(job(2)), &call_off(2)),
        (
            |s| s.me.clear(self::barrier(1, 1)),
            &Command::Clear { barrier },
        ),
        (|s| s.me.dismiss(&ada()), &Command::Dismiss { run }),
    ];
    for (make, asked) in orders {
        stands(ends, make, at_once, asked, &Ok(()));
    }
}

#[test]
fn g23_whoever_is_refused_is_told_so_by_the_engine() {
    let (barrier, seen) = (barrier(1, 1), Some(revision(1, 8)));
    let not_now = |task| Refusal::NotNow { task: job(task) };
    let taken: Make<_> = |s| s.ada.claim(job(1), ["docs/a"]);
    let shut: Make<_> = |s| s.me.claim_for(&ada(), job(2), ["docs"]);
    let shuts = Err(CallError::Refused(Refusal::Quarantined { barrier }));
    let refused = Err(CallError::Refused(not_now(1)));
    stands(
        &None,
        taken,
        at_once,
        &claim(&ada(), 1, &["docs/a"]),
        &refused,
    );
    stands(&None, shut, at_once, &claim(&ada(), 2, &["docs"]), &shuts);
    let refused = Err(CallError::Refused(not_now(2)));
    let write = write(2, "src/a", seen, "new");
    stands(
        &None,
        |s| s.ada.write(job(2), &s.page, "new"),
        she_waits,
        &write,
        &refused,
    );
}

#[test]
fn g22_and_g24_an_answer_is_given_once_and_raises_the_trail() {
    let mut go = say(&ada(), "go");
    if let Command::Say { task, .. } = &mut go {
        *task = Some(1.named());
    }
    let done = Ok((Answer::new("done").unwrap(), Some(Units::new(2))));
    let (why, spent) = (Silence::Failed, None);
    let failed = Err(CallError::Unanswered { why, spent });
    let badly = badly(Silence::Failed, Part::All, true);
    for (ends, end) in [(well(), done), (badly, failed)] {
        let say: Make<_> = |s| s.me.say(&ada(), job(1), "go", 3);
        let trails = stands(&ends, say, i_wait, &go, &end);
        assert_eq!(trails, [web_and_files(), web()]);
        let say: Make<_> = |s| s.ada.say(job(1), "go", 3);
        let trails = stands(&ends, say, she_waits, &go, &end);
        assert_eq!(trails, [web(), web_and_files()]);
    }
}

#[test]
fn g22_and_g23_a_write_is_done_once_and_tells_how_it_ended() {
    let asked = write(1, "src/a", Some(revision(1, 8)), "new");
    let write: Make<_> = |s| s.ada.write(job(1), &s.page, "new");
    let mut stage = Stage::begin(&Line::new(&well()));
    now(both_steps(&mut stage, write, she_waits)).unwrap();
    // The page that it gives is what a read gives then.
    let page = now(stage.ada.read("src/a"));
    stands(&well(), write, she_waits, &asked, &page);
    let barrier = barrier(1, 2);
    for (part, is_heard, no) in [
        (Part::Nothing, true, CallError::Untouched),
        (Part::Half, false, CallError::MaybeWritten { barrier }),
        (Part::All, false, CallError::MaybeWritten { barrier }),
    ] {
        let ends = badly(Silence::Late, part, is_heard);
        stands(&ends, write, she_waits, &asked, &Err(no));
    }
}

#[test]
fn g22_what_is_under_way_is_heard_also_when_another_program_has_gone_on() {
    let line = Line::new(&None);
    let mut s = Stage::begin(&line);
    let turn = now(s.me.say(&ada(), None, "go", 3)).unwrap();
    assert!(poll_for(5, s.me.wait(&turn)).is_none());
    let mut other = now(Gang::new(line.clone()).operator()).unwrap();
    assert_eq!(now(other.enqueue("three")), Ok(job(3)));
    line.world().ends = well();
    assert_eq!(now(s.me.wait(&turn)).unwrap().0.as_str(), "done");
    // Of two operators the last one is heard, and the other never takes what that one did for its own.
    for key in [4, 5] {
        let mut call = s.me.enqueue("three");
        assert_eq!(call.id().unwrap().key, Key::new(key));
        let unheard = CallError::Unheard(spent(key, KEYS + 3));
        assert_eq!(now(&mut call), Err(unheard));
    }
    // Also if both begin before either asks for anything.
    let [mut one, mut two] = [(); 2].map(|()| now(Gang::new(line.clone()).operator()).unwrap());
    assert_eq!(now(one.enqueue("three")), Ok(job(4)));
    assert_eq!(now(two.enqueue("three")), Ok(job(5)));
    let is_spent = |heard| matches!(heard, Err(CallError::Unheard(Unheard::KeySpent { .. })));
    assert!(is_spent(now(one.enqueue("three"))));
}

#[test]
fn g22_nobody_ever_asks_under_a_key_of_somebody_else() {
    let line = Line::new(&None);
    line.deliver(&order(u64::MAX - 1, enqueue("last but one")));
    let mut s = Stage::begin(&line);
    let last = s.me.enqueue("the last one").id().cloned();
    assert_eq!(last.unwrap().key, Key::new(u64::MAX));
    // The engine has none left either.
    for _ in 0..2 {
        let sent = line.world().sent;
        let mut call = s.me.enqueue("one more");
        // What nobody asks has no name, or somebody would wait for another ask by it.
        assert_eq!(call.id(), None);
        assert_eq!(now(&mut call), Err(CallError::OutOfKeys));
        assert_eq!(line.world().sent, sent);
        now(s.me.resume()).unwrap();
    }
}

#[test]
fn g24_whoever_begins_again_has_still_read_what_they_have_read() {
    let line = Line::new(&well());
    let mut s = Stage::begin(&line);
    let (mut other, before) = (now(Gang::new(line.clone()).operator()).unwrap(), s.trails());
    now(other.enqueue("three")).unwrap();
    now(other.dismiss(&ada())).unwrap();
    now(s.me.resume()).unwrap();
    now(s.ada.rejoin()).unwrap();
    assert_eq!(
        (s.trails(), s.ada.incarnation()),
        (before, &start(1, "ada", 3))
    );
    now(s.me.enqueue("four")).unwrap();
    // The next start has all its keys.
    let turn = now(s.ada.say(None, "go", 3)).unwrap();
    assert_eq!(turn.id().key, Key::new(1));
    // Also in another history.
    line.deliver(&StartOver(2));
    let bea = now(Gang::new(line.clone()).join("bea")).unwrap();
    now(s.me.resume()).unwrap();
    drop(now(s.me.say(bea.incarnation(), None, "go", 3)).unwrap());
    now(s.ada.rejoin()).unwrap();
    drop(now(s.ada.say(None, "go", 3)).unwrap());
    assert_eq!(s.trails(), [web(), web()]);
    let toy = line.toy();
    let said = toy.history.iter().rev().filter_map(|Kept(entry)| {
        let Change::Asked { command, .. } = &entry.change else {
            return None;
        };
        match command {
            Command::Enqueue { title } => Some(title.lineage()),
            Command::Say { prompt, .. } => Some(prompt.lineage()),
            _ => None,
        }
    });
    let said: Vec<_> = said.take(2).collect();
    assert_eq!(said, [&web(), &web()]);
}

/// The engine starts over while that is under way.
fn breaks_off<T>(make: Make<UnderWay<T>>, then: Then<UnderWay<T>, T>) {
    let (asked, now_is) = (at(1), at(2));
    let unheard = CallError::Unheard(Unheard::OtherHistory { asked, now: now_is });
    for asks_again in [false, true] {
        let line = Line::new(&None);
        let mut s = Stage::begin(&line);
        let mut call = make(&mut s);
        let it = now(&mut call).unwrap();
        if asks_again {
            line.deliver(&StartOver(2));
            for _ in 0..2 {
                assert_eq!(now(&mut call).err(), Some(unheard.clone()));
            }
            continue;
        }
        drop(call);
        assert!(poll_for(5, then(&mut s, &it)).is_none());
        assert!(line.toy().end_of(it.id()).is_none());
        line.deliver(&StartOver(2));
        for _ in 0..2 {
            assert_eq!(now(then(&mut s, &it)).err(), Some(unheard.clone()));
        }
        let end = now(Gang::new(line.clone()).wait(it.id()));
        assert_eq!(end.err(), Some(unheard.clone()));
        assert_eq!(s.trails(), [web(), web()]);
    }
}

#[test]
fn g15_what_was_under_way_has_no_end_in_the_next_history() {
    breaks_off(|s| s.ada.write(job(1), &s.page, "new"), she_waits);
    breaks_off(|s| s.ada.say(None, "go", 3), she_waits);
    breaks_off(|s| s.me.say(&ada(), None, "go", 3), i_wait);
}

/// Whoever goes on in the next history still has the names of the last one, and the same numbers are there again.
#[test]
fn g15_an_old_name_of_a_task_touches_no_task_of_the_next_history() {
    let line = Line::new(&None);
    let mut s = Stage::begin(&line);
    let (old, page) = (job(1), s.page.clone());
    line.deliver(&StartOver(2));
    let mut other = now(Gang::new(line.clone()).operator()).unwrap();
    now(other.clear(barrier(2, 1))).unwrap();
    let theirs = now(other.enqueue("Pay the bill")).unwrap();
    assert_eq!((theirs, theirs.number()), (task(2, 1), old.number()));
    now(s.me.resume()).unwrap();
    now(s.ada.rejoin()).unwrap();
    let before = line.toy().tasks;
    let run = s.ada.incarnation().clone();
    let (asked, now_is) = (at(1), at(2));
    let other_history = Err(CallError::Refused(Refusal::OtherHistory {
        asked,
        now: now_is,
    }));
    for heard in [
        now(s.me.note(&run, old, "go")).map(drop),
        now(s.me.cancel(old)),
        now(s.me.finish(old)),
        now(s.me.claim_for(&run, old, [])),
        now(s.me.say(&run, old, "go", 3)).map(drop),
        now(s.ada.claim(old, ["src"])),
        now(s.ada.write(old, &page, "new")).map(drop),
        now(s.ada.finish(old)),
    ] {
        assert_eq!(heard, other_history);
    }
    assert_eq!(line.toy().tasks, before);
    now(s.ada.claim(theirs, ["src"])).unwrap();
}

#[test]
fn g16_what_has_not_come_yet_can_still_come_so_the_same_is_asked_again() {
    let line = Line::new(&None);
    let mut s = Stage::begin(&line);
    let mut call = s.me.enqueue("three");
    let ask = call.id().unwrap().clone();
    {
        let mut world = line.world();
        (world.troubles, world.turns, world.taken) = (1, vec![(4, 5)], 0);
    }
    assert_eq!(now(&mut call), Err(CallError::Lost(Lost)));
    // It comes right after the wait has found nothing.
    let (gang, unused) = (Gang::new(line.clone()), Unheard::Unused { key: ask.key });
    assert_eq!(now(gang.wait(&ask)).err(), Some(CallError::Unheard(unused)));
    assert_eq!(line.toy().tasks.len(), 3);
    assert_eq!(now(&mut call), Ok(job(3)));
    assert_eq!(line.toy().tasks.len(), 3);
    now(gang.wait(&ask)).unwrap();
}

#[test]
fn g11_whoever_leaves_until_they_are_heard_has_left_and_can_begin_again() {
    every_way(&None, |line| {
        let mut s = Stage::begin(line);
        let ended = CallError::Unheard(Unheard::Ended { run: ada() });
        // She still waits for work.
        let mut work = Box::pin(s.ada.watch(revision(1, line.toy().history.len() as u64)));
        assert!(poll_for(9, work.as_mut()).is_none());
        line.world().troubles = 3;
        while !is_heard(line.drive(s.ada.leave())) {}
        line.world().troubles = 0;
        assert!(line.toy().live.is_empty());
        assert_eq!(now(work).err(), Some(ended.clone()));
        assert_eq!(now(s.ada.beat()), Err(ended));
        now(s.ada.rejoin()).unwrap();
        assert_eq!(
            (s.ada.incarnation(), s.trails()),
            (&start(1, "ada", 3), [web(), web()])
        );
    });
}

#[test]
fn g15_what_is_asked_of_an_earlier_history_goes_unheard() {
    let line = Line::new(&well());
    let mut s = Stage::begin(&line);
    line.deliver(&StartOver(2));
    let before = line.toy();
    let (asked, now_is) = (at(1), at(2));
    let unheard = CallError::Unheard(Unheard::OtherHistory { asked, now: now_is });
    for (call, _) in all_calls() {
        assert_eq!(call(&mut s).as_ref(), Err(&unheard));
    }
    // Nor can either of them read or watch, and that has the same name.
    let next = revision(2, 0);
    let (hers, mine) = (now(s.ada.read("docs/a")), now(s.me.read("docs/a")));
    assert_eq!([hers.as_ref(), mine.as_ref()], [Err(&unheard); 2]);
    let (hers, mine) = (now(s.ada.watch(next)), now(s.me.watch(next)));
    assert_eq!(
        [hers.err(), mine.err()],
        [Some(unheard.clone()), Some(unheard.clone())]
    );
    assert_eq!(now(s.ada.leave()), Ok(()));
    assert_eq!(line.toy(), before);

    // A join that was on its way then has begun no start.
    let line = Line::new(&None);
    let gang = Gang::new(line.clone());
    let mut join = pin!(gang.join("ada"));
    let mut context = Context::from_waker(Waker::noop());
    assert!(join.as_mut().poll(&mut context).is_pending());
    line.deliver(&StartOver(2));
    assert_eq!(now(join).err(), Some(unheard));
    assert!(line.toy().live.is_empty());
}

#[test]
fn g15_a_copy_of_a_join_that_comes_too_late_is_unheard_and_not_refused() {
    for is_restarted in [false, true] {
        let line = Line::new(&None);
        let gang = Gang::new(line.clone());
        line.world().insists = true;
        let mut join = Box::pin(gang.join("ada"));
        while line.toy().live.get(&agent("ada")) != Some(&ada()) {
            assert!(poll_for(1, join.as_mut()).is_none());
        }
        // The first copy has begun a start, so nobody can say that nothing was done.
        if is_restarted {
            line.deliver(&StartOver(2));
        } else {
            now(gang.join("ada")).unwrap();
        }
        let before = line.toy();
        assert!(matches!(now(join), Err(CallError::Unheard(_))));
        assert_eq!(line.toy(), before);
    }
}

#[test]
fn g15_whoever_still_watches_hears_that_they_are_over() {
    for how in 0..3 {
        let line = Line::new(&None);
        let mut s = Stage::begin(&line);
        let gang = Gang::new(line.clone());
        let from = now(gang.now()).unwrap();
        let mut hers = Box::pin(s.ada.watch(from));
        let mut mine = Box::pin(s.me.watch(from));
        let mut nobodys = Box::pin(gang.watch(from));
        assert!(poll_for(9, hers.as_mut()).is_none());
        assert!(poll_for(9, mine.as_mut()).is_none());
        assert!(poll_for(9, nobodys.as_mut()).is_none());
        match how {
            0 => now(s.me.dismiss(&ada())).unwrap(),
            1 => now(s.ada.leave()).unwrap(),
            _ => drop(line.deliver(&StartOver(2))),
        }
        let is_over = |heard| matches!(heard, Err(CallError::Unheard(why)) if why.is_over());
        assert!(is_over(now(hers)));
        // Only a new history is one that the operator is not of.
        let (mine, nobodys) = (now(mine), now(nobodys));
        if how == 2 {
            assert!(is_over(mine));
            assert_eq!(nobodys.err(), Some(CallError::Gap(Gap::new())));
        } else {
            assert_eq!(mine.map(|entry| entry.at), nobodys.map(|entry| entry.at));
        }
    }
}

#[test]
fn g23_what_cannot_be_said_is_not_sent() {
    let line = Line::new(&well());
    let (mut s, long) = (Stage::begin(&line), "x".repeat(Contents::MAX_BYTES + 1));
    let sent = line.world().sent;
    let texts = [
        now(s.me.enqueue("a\nb")).err(),
        now(s.me.say(&ada(), None, "", 3)).err(),
        now(s.ada.say(None, "", 3)).err(),
        now(s.me.note(&ada(), None, "")).err(),
        now(s.ada.write(job(1), &s.page, &long)).err(),
        now(Gang::new(line.clone()).join("Ada")).err(),
    ];
    assert!(
        texts
            .iter()
            .all(|why| matches!(why, Some(CallError::Text(_))))
    );
    let scopes = [
        now(s.me.claim_for(&ada(), job(2), ["../a"])).err(),
        now(s.ada.claim(job(2), ["docs", "../a"])).err(),
        now(s.ada.read("../a")).err(),
    ];
    assert!(
        scopes
            .iter()
            .all(|why| matches!(why, Some(CallError::Scope(_))))
    );
    // Nobody has asked for that, so it has no name, and no key is used up.
    let before = s.me.enqueue("three").id().unwrap().key.get();
    assert_eq!(s.me.enqueue("a\nb").id(), None);
    let after = s.me.enqueue("three").id().unwrap().key.get();
    assert_eq!(after, before + 1);
    let other = Stage::begin(&Line::new(&None)).page;
    let before = s.ada.finish(job(1)).id().unwrap().key.get();
    assert_eq!(s.ada.claim(job(2), ["../a"]).id(), None);
    assert_eq!(s.ada.write(job(1), &other, "new").id(), None);
    let after = s.ada.finish(job(1)).id().unwrap().key.get();
    assert_eq!(after, before + 1);
    // Of too many places, only one too many is looked at.
    let mut looked = 0;
    let mut endless = core::iter::repeat_with(|| {
        looked += 1;
        "src"
    });
    let too_many = Err(CallError::Scope(ScopeError::TooManyScopes));
    assert_eq!(now(s.ada.claim(job(2), &mut endless)), too_many);
    assert_eq!(now(s.me.claim_for(&ada(), job(2), endless)), too_many);
    assert_eq!(looked, 2 * (MAX_LEASE_SCOPES + 1));
    assert_eq!(line.world().sent, sent);

    // Whoever waits for what nobody has asked hears that, and later that it can come no more.
    let ask = s.me.enqueue("three").id().unwrap().clone();
    let (gang, later) = (
        Gang::new(line.clone()),
        spent(ask.key.get(), ask.key.get() + 1),
    );
    for (task, never) in [(3, Unheard::Unused { key: ask.key }), (4, later)] {
        assert_eq!(now(gang.wait(&ask)).unwrap_err(), CallError::Unheard(never));
        let mut call = s.me.enqueue("four");
        assert_eq!(now(&mut call), Ok(job(task)));
        let later = call.id().unwrap().clone();
        let mut entry = now(gang.wait(&later)).unwrap();
        assert_eq!(ask_of(&mut entry.change), Some(&mut later.clone()));
    }
}

#[test]
fn g24_only_whoever_gets_the_text_of_a_file_has_read_it() {
    every_way(&None, |line| {
        let mut s = Stage::begin(line);
        line.world().troubles = 2;
        let page = line.drive(s.ada.read("docs/a"));
        let is_read = matches!(page, Some(Ok(page)) if page.text() == Some("notes"));
        let lineage = if is_read { web_and_files() } else { web() };
        assert_eq!(s.trails(), [web(), lineage]);
    });
    let line = Line::new(&None);
    let mut s = Stage::begin(&line);
    line.deliver(&Put("docs/a", Some(vec![0xff])));
    let refused = Err(CallError::Refused(Refusal::Unsupported));
    assert_eq!(
        (now(s.me.read("docs/a")), s.trails()),
        (refused.clone(), [web(), web()])
    );
    assert_eq!(now(s.me.read("docs")), refused);
}

#[test]
fn g24_whoever_only_waits_or_watches_has_read_nothing() {
    let line = Line::new(&None);
    let (mut s, gang) = (Stage::begin(&line), Gang::new(line.clone()));
    let mut from = now(gang.now()).unwrap();
    let [one, two] = ["one", "two"].map(|text| {
        let turn = now(s.me.say(&ada(), None, text, 3)).unwrap();
        turn.id().clone()
    });
    let [mut first, second] = [&one, &two].map(|ask| Box::pin(gang.wait(ask)));
    let bring = |ask: &AskId, text| {
        let said = from_files(Ok(text), None);
        line.deliver(&Bring(ada(), ask.clone(), said))
    };
    // The second one is answered first.
    bring(&two, "b");
    assert!(poll_for(9, first.as_mut()).is_none());
    let end = now(second).unwrap();
    bring(&one, "a");
    let ends = [now(first).unwrap(), end];
    assert_eq!(s.trails(), [web(), web()]);
    let [one, two] = ends.map(|entry| match entry.change {
        Change::Answered { said, .. } => said,
        other => panic!("{other:?}"),
    });
    // Ada had read what came from the web.
    assert_eq!([one.lineage(), two.lineage()], [&web_and_files(); 2]);
    assert_eq!(s.me.open(one).0.as_str(), "a");
    assert_eq!(s.trails(), [web_and_files(), web()]);
    assert_eq!(s.ada.open(two).0.as_str(), "b");
    assert_eq!(s.trails(), [web_and_files(), web_and_files()]);

    for Kept(entry) in line.toy().after(from).unwrap() {
        let seen = now(gang.watch(from)).unwrap();
        assert!(seen.same(entry));
        from = seen.at;
    }
    assert!(poll_for(9, gang.watch(from)).is_none());
    let ahead = revision(1, from.count() + 1);
    for gap in [
        now(gang.watch(ahead)),
        now(s.me.watch(ahead)),
        now(s.ada.watch(ahead)),
    ] {
        assert_eq!(gap.unwrap_err(), CallError::Gap(Gap::new()));
    }
}

#[test]
fn g25_a_write_lands_only_over_what_its_page_shows() {
    let a = file("src/a");
    for course in 0..6_usize.pow(4) {
        let line = Line::new(&well());
        let mut s = Stage::begin(&line);
        let store = || line.world().toy.store.clone();
        let (mut shown, mut is_forgotten, mut landed) = (store().stamp(&a), false, vec![]);
        let steps = (0..4).map(|at| course / 6_usize.pow(at) % 6);
        for (number, step) in steps.chain([0, 1, 1]).enumerate() {
            let (before, text) = (store(), number.to_string());
            match step {
                0 => {
                    s.page = now(s.ada.read("src/a")).unwrap();
                    (shown, is_forgotten) = (before.stamp(&a), false);
                }
                1 => match now(writes(&mut s.ada, job(1), &s.page, &text)) {
                    Ok(page) => {
                        assert_eq!(before.stamp(&a), shown, "{course}");
                        assert_eq!(store().read(&a).unwrap().1, text.as_bytes());
                        assert_eq!(page.text(), Some(&*text));
                        (s.page, shown) = (page, store().stamp(&a));
                        landed.push(number);
                    }
                    Err(CallError::Untouched | CallError::Refused(Refusal::Changed)) => {
                        assert!(is_forgotten || before.stamp(&a) != shown, "{course}");
                        assert_eq!(store(), before);
                    }
                    other => panic!("{other:?}"),
                },
                2 => drop(line.deliver(&put("src/a", Some(&text)))),
                3 => drop(line.deliver(&put("src/a", None))),
                // The engine finds out what the file is now.
                4 => drop(now(s.me.read("src/a")).unwrap()),
                _ => is_forgotten = line.deliver(&Forget) == Reply::Nothing,
            }
        }
        // Whoever has read again gets through, and once more without a read.
        assert!(landed.ends_with(&[5, 6]), "{course}");
    }
}

/// The example at [`Agent::write`].
async fn note(ada: &mut Agent<Line>, line: &str) -> Heard<()> {
    let mut page = ada.read("src/a").await?;
    loop {
        let text = [page.text().unwrap_or_default(), line].concat();
        let why = match writes(ada, job(1), &page, &text).await {
            Err(why @ (CallError::Refused(Refusal::Changed) | CallError::Untouched)) => why,
            done => return done.map(drop),
        };
        let now = ada.read("src/a").await?;
        if now.revision() == page.revision() {
            return Err(why);
        }
        page = now;
    }
}

#[test]
fn g25_whoever_reads_again_writes_over_nothing_that_they_have_not_read() {
    let line = Line::new(&well());
    let mut s = Stage::begin(&line);
    // Somebody is quicker, right after she has read it.
    line.world().late = Some(Box::new(|toy| {
        toy.deliver(&put("src/a", Some("theirs")));
    }));
    now(note(&mut s.ada, ", hers")).unwrap();
    assert_eq!(
        now(s.me.read("src/a")).unwrap().text(),
        Some("theirs, hers")
    );

    // The store takes nothing, and nobody has changed the file. To go on would never end.
    line.world().ends = badly(Silence::Late, Part::Nothing, true);
    assert_eq!(
        poll_for(99, note(&mut s.ada, "!")),
        Some(Err(CallError::Untouched))
    );
    assert_eq!(
        now(s.me.read("src/a")).unwrap().text(),
        Some("theirs, hers")
    );
}

#[test]
fn g25_a_page_of_one_gang_is_no_page_of_another() {
    let [here, there] = [(); 2].map(|()| Line::new(&well()));
    let (mut s, other) = (Stage::begin(&here), Stage::begin(&there));
    // They look the same, down to the text.
    let not_here = other.page;
    assert_eq!(format!("{not_here:?}"), format!("{:?}", s.page));
    assert_eq!(not_here.text(), s.page.text());
    assert_ne!(s.page, not_here);
    let sent = here.world().sent;
    // Nor does it become one by a write there.
    let mut hers = other.ada;
    let written = now(writes(&mut hers, job(1), &not_here, "old")).unwrap();
    for page in [not_here, written] {
        assert_eq!(
            now(writes(&mut s.ada, job(1), &page, "new")),
            Err(CallError::OtherGang)
        );
    }
    assert_eq!(here.world().sent, sent);
    now(writes(&mut s.ada, job(1), &s.page, "new")).unwrap();
}

/// Each has a turn and a write under way, under the same names. Two gangs over one engine are two gangs as well.
#[test]
fn g25_what_is_under_way_in_one_gang_is_not_in_another() {
    let [here, there] = [(); 2].map(|()| Line::new(&well()));
    let (mut s, mut other) = (Stage::begin(&here), Stage::begin(&there));
    let mut again = now(Gang::new(here.clone()).operator()).unwrap();
    let [(mine, hers), (theirs, their_write)] = [&mut s, &mut other].map(|s| {
        let turn = now(s.me.say(&ada(), None, "go", 3)).unwrap();
        (turn, now(s.ada.write(job(1), &s.page, "new")).unwrap())
    });
    assert_eq!((mine.id(), hers.id()), (theirs.id(), their_write.id()));
    let sent = here.world().sent;
    let elsewhere = CallError::Elsewhere;
    assert_eq!(now(s.me.wait(&theirs)), Err(elsewhere.clone()));
    assert_eq!(now(s.ada.wait(&theirs)), Err(elsewhere.clone()));
    assert_eq!(now(s.ada.wait(&their_write)), Err(elsewhere.clone()));
    assert_eq!(now(s.me.wait(&their_write)), Err(elsewhere.clone()));
    assert_eq!(now(again.wait(&mine)), Err(elsewhere.clone()));
    // It goes on there, so whoever said it anew because of this would say it twice.
    assert!(!elsewhere.nothing_was_done());
    assert_eq!((here.world().sent, s.trails()), (sent, [web(), web()]));
    assert_eq!(again.trail().current(), &Lineage::PRISTINE);
    now(other.me.wait(&theirs)).unwrap();
    now(s.ada.wait(&hers)).unwrap();
}

#[test]
fn g25_a_page_keeps_the_name_that_it_was_read_by() {
    let line = Line::new(&well());
    let mut s = Stage::begin(&line);
    now(s.ada.finish(job(1))).unwrap();
    now(s.ada.claim(job(2), ["src", "SRC"])).unwrap();
    let page = now(s.ada.read("SRC/A")).unwrap();
    let page = now(writes(&mut s.ada, job(2), &page, "new")).unwrap();
    assert_eq!((page.place(), page.text()), (&file("SRC/A"), Some("new")));
    now(writes(&mut s.ada, job(2), &page, "newer")).unwrap();
}

type Act = fn(&mut Stage) -> Heard<()>;

/// All calls, each with what the engine says when it is done. The first six are of ada, the next five for her start. A
/// write is there with the wait for its end, and what is said with that and without.
fn all_calls() -> [(Act, Done); 16] {
    let task = job(1);
    [
        (|s| now(s.ada.claim(job(2), [])), Done::Claimed),
        (
            |s| now(writes(&mut s.ada, job(1), &s.page, "x")).map(drop),
            Done::UnderWay,
        ),
        (
            |s| now(both_steps(s, |s| s.ada.say(None, "x", 0), she_waits)).map(drop),
            Done::UnderWay,
        ),
        (|s| now(s.ada.say(None, "x", 0)).map(drop), Done::UnderWay),
        (|s| now(s.ada.finish(job(1))), Done::Finished),
        (|s| now(s.ada.fail(job(1))), Done::Finished),
        (|s| now(s.me.claim_for(&ada(), job(2), [])), Done::Claimed),
        (
            |s| now(talks(&mut s.me, &ada(), "x")).map(drop),
            Done::UnderWay,
        ),
        (
            |s| now(s.me.say(&ada(), None, "x", 0)).map(drop),
            Done::UnderWay,
        ),
        (|s| now(s.me.dismiss(&ada())), Done::Dismissed),
        (
            |s| now(s.me.note(&ada(), None, "x")).map(drop),
            Done::UnderWay,
        ),
        (
            |s| now(s.me.enqueue("x")).map(drop),
            Done::Enqueued { task },
        ),
        (|s| now(s.me.finish(job(1))), Done::Finished),
        (|s| now(s.me.fail(job(1))), Done::Finished),
        (|s| now(s.me.cancel(job(1))), Done::Finished),
        (|s| now(s.me.clear(barrier(1, 1))), Done::Cleared),
    ]
}

#[test]
fn g6_nothing_is_done_for_a_start_that_is_over() {
    let refused = CallError::Refused(Refusal::Ended { run: ada() });
    let unheard = CallError::Unheard(Unheard::Ended { run: ada() });
    let calls = all_calls();
    for (number, (call, _)) in calls[..11].iter().chain(&calls[..11]).enumerate() {
        let line = Line::new(&well());
        let mut s = Stage::begin(&line);
        if number < 11 {
            now(s.me.dismiss(&ada())).unwrap();
        } else {
            now(Gang::new(line.clone()).join("ada")).unwrap();
        }
        let before = line.toy().state();
        let why = if number % 11 < 6 { &unheard } else { &refused };
        assert_eq!(call(&mut s).as_ref(), Err(why), "{number}");
        assert_eq!(now(s.ada.beat()).as_ref(), Err(&unheard));
        assert_eq!(now(s.ada.read("docs/a")).as_ref(), Err(&unheard));
        let watched = now(s.ada.watch(revision(1, 0)));
        assert_eq!(watched.as_ref().err(), Some(&unheard));
        assert_eq!(line.toy().state(), before);
        assert_eq!(s.trails(), [web(), web()]);
    }
}

#[test]
fn g6_the_next_start_goes_on_where_the_last_one_was_dismissed() {
    every_way(&well(), |line| {
        let mut s = Stage::begin(line);
        let turn = now(s.me.say(&ada(), job(1), "go", 3)).unwrap();
        now(s.me.wait(&turn)).unwrap();
        // This may still be on its way, or be under way, when she is dismissed.
        line.world().troubles = 2;
        line.drive(writes(&mut s.ada, job(1), &s.page, "late"));
        line.world().troubles = 0;
        now(s.me.dismiss(&ada())).unwrap();
        let mut next = now(Gang::new(line.clone()).join("ada")).unwrap();
        now(next.claim(job(1), ["src"])).unwrap();
        line.world().toy.end_all(&well());

        let (before, run) = (line.toy(), ada());
        let ended = Err(CallError::Unheard(Unheard::Ended { run }));
        assert_eq!(now(writes(&mut s.ada, job(1), &s.page, "later")), ended);
        assert_eq!(line.toy(), before);
        let page = now(next.read("src/a")).unwrap();
        assert!(matches!(page.text(), Some("old" | "late")));
        now(writes(&mut next, job(1), &page, "new")).unwrap();
        assert_eq!(now(s.me.read("src/a")).unwrap().text(), Some("new"));
    });
}

#[test]
fn g11_whoever_joins_until_they_are_heard_speaks_for_the_start_that_is_there() {
    every_way(&None, |line| {
        let gang = Gang::new(line.clone());
        line.world().troubles = 3;
        let mut tries = core::iter::repeat_with(|| line.drive(gang.join("ada")));
        let ada = tries.find_map(|came| {
            came?
                .map_err(|why| assert_eq!(why, CallError::Lost(Lost)))
                .ok()
        });
        let ada = ada.unwrap();
        line.world().troubles = 0;
        // What was late has come by now.
        now(gang.now()).unwrap();
        assert_eq!(line.toy().live.get(&agent("ada")), Some(ada.incarnation()));
        assert_eq!((now(ada.beat()), now(ada.leave())), (Ok(()), Ok(())));
        assert!(line.toy().live.is_empty());
    });
}

#[test]
fn g11_whoever_begins_again_until_they_are_heard_can_go_on() {
    every_way(&None, |line| {
        let mut s = Stage::begin(line);
        line.world().troubles = 2;
        let before = s.ada.incarnation().clone();
        while !is_heard(line.drive(s.ada.rejoin())) {
            assert_eq!(s.ada.incarnation(), &before);
        }
        while !is_heard(line.drive(s.me.resume())) {}
        line.world().troubles = 0;
        // What was late has come by now.
        now(Gang::new(line.clone()).now()).unwrap();
        assert_eq!(
            line.toy().live.get(&agent("ada")),
            Some(s.ada.incarnation())
        );
        now(s.ada.claim(job(2), ["src"])).unwrap();
        now(s.me.enqueue("three")).unwrap();
        assert_eq!(s.trails(), [web(), web()]);
    });
}

#[test]
fn g19_an_answer_has_the_lineage_of_all_that_the_agent_had_read() {
    let line = Line::new(&well());
    let mut s = Stage::begin(&line);
    // This one has read nothing, and ada has read what came from the web.
    let mut other = now(Gang::new(line.clone()).operator()).unwrap();
    assert_eq!(other.trail().current(), &Lineage::PRISTINE);
    now(talks(&mut other, s.ada.incarnation(), "go")).unwrap();
    assert_eq!(other.trail().current(), &web_and_files());

    // She has read her own answer too. That holds over a restart, also for one that comes with a lower lineage.
    line.deliver(&StartOver(2));
    now(s.ada.rejoin()).unwrap();
    let (run, turn) = (s.ada.incarnation().clone(), id(&operator(2), 1));
    line.deliver(&Ask(turn.clone(), say(&run, "and now?")));
    let plain = Parcel::new(Lineage::PRISTINE, (Ok("well".to_owned()), None));
    line.deliver(&Bring(run, turn.clone(), plain));
    let gang = Gang::new(line.clone());
    let Change::Answered { said, .. } = now(gang.wait(&turn)).unwrap().change else {
        unreachable!()
    };
    assert_eq!(said.lineage(), &web_and_files());
}

/// Answers a prompt that comes from nowhere, and does not say what the agent has read. So the engine has to know, and
/// this returns what it knows.
fn answers(line: &Line, run: &Incarnation, number: u64) -> Lineage {
    let turn = id(&operator(run.epoch().number().get()), KEYS * 2 + number);
    let (to, task, most) = (run.clone(), None, Units::new(3));
    let prompt = Parcel::new(Lineage::PRISTINE, Prompt::new("and now?").unwrap());
    let ask = Command::Say {
        to,
        task,
        prompt,
        most,
    };
    assert_eq!(line.deliver(&Ask(turn.clone(), ask)), done(Done::UnderWay));
    let said = Parcel::new(Lineage::PRISTINE, (Ok("well".to_owned()), None));
    line.deliver(&Bring(run.clone(), turn.clone(), said));
    match now(Gang::new(line.clone()).wait(&turn)).unwrap().change {
        Change::Answered { said, .. } => said.lineage().clone(),
        other => panic!("{other:?}"),
    }
}

/// The engine does not see who opens what, so it goes by who has waited.
#[test]
fn g19_an_answer_has_the_lineage_of_what_the_agent_has_waited_for() {
    let late = badly(Silence::Late, Part::All, true);
    for (ends, is_write) in [(late, false), (well(), false), (well(), true)] {
        let line = Line::new(&ends);
        let gang = Gang::new(line.clone());
        let [mut ada, mut bea] = ["ada", "bea"].map(|name| now(gang.join(name)).unwrap());
        now(ada.claim(job(1), ["src"])).unwrap();
        let page = now(ada.read("src/a")).unwrap();
        let turn = now(ada.say(None, "go", 3)).unwrap();
        let write = now(ada.write(job(1), &page, "new")).unwrap();
        // Whoever only looks on has read nothing, and nobody else has either.
        for ask in [turn.id(), write.id()] {
            now(gang.wait(ask)).unwrap();
        }
        assert_eq!(answers(&line, bea.incarnation(), 1), Lineage::PRISTINE);
        let read = if is_write {
            now(bea.wait(&write)).unwrap();
            web()
        } else {
            // A reason why there is no answer is something to read too.
            let _ = now(bea.wait(&turn));
            web_and_files()
        };
        assert_eq!(bea.trail().current(), &read);
        assert_eq!(answers(&line, bea.incarnation(), 2), read);
    }
}

/// The engine keeps one entry, and the one with the text of the write is gone when bea hears of its end.
#[test]
fn g19_what_an_agent_waited_for_counts_also_when_only_its_end_is_kept() {
    let line = Line::new(&well());
    let gang = Gang::new(line.clone());
    let [mut ada, mut bea] = ["ada", "bea"].map(|name| now(gang.join(name)).unwrap());
    now(ada.claim(job(1), ["src"])).unwrap();
    let page = now(ada.read("src/a")).unwrap();
    let write = now(ada.write(job(1), &page, "new")).unwrap();
    line.world().toy.room = Some(1);
    assert_eq!(now(bea.wait(&write)).unwrap().text(), Some("new"));
    assert_eq!(answers(&line, bea.incarnation(), 1), web());
}

/// Whoever is over can wait, and what they get then their next start has read.
#[test]
fn g19_what_an_agent_waited_for_when_it_was_over_counts_too() {
    let line = Line::new(&well());
    let gang = Gang::new(line.clone());
    let mut me = now(gang.operator()).unwrap();
    let [mut ada, mut bea] = ["ada", "bea"].map(|name| now(gang.join(name)).unwrap());
    let turn = now(ada.say(None, "go", 3)).unwrap();
    now(me.dismiss(bea.incarnation())).unwrap();
    now(bea.wait(&turn)).unwrap();
    now(bea.rejoin()).unwrap();
    // The answer comes from the files, and ada had read what came from the web.
    assert_eq!(bea.trail().current(), &web_and_files());
    assert_eq!(answers(&line, bea.incarnation(), 1), web_and_files());
}

/// An operator from an earlier history asks for nothing any more, and still hears how something ends in this one.
#[test]
fn g15_whoever_is_of_an_earlier_history_can_wait_in_the_next() {
    let line = Line::new(&well());
    let gang = Gang::new(line.clone());
    let mut me = now(gang.operator()).unwrap();
    line.deliver(&StartOver(2));
    let mut other = now(gang.operator()).unwrap();
    let ada = now(gang.join("ada")).unwrap();
    let turn = now(other.say(ada.incarnation(), None, "go", 3)).unwrap();
    let (asked, now_is) = (at(1), at(2));
    let unheard = CallError::Unheard(Unheard::OtherHistory { asked, now: now_is });
    assert_eq!(now(me.enqueue("three")), Err(unheard));
    assert_eq!(now(me.wait(&turn)).unwrap().0.as_str(), "done");
    assert_eq!(me.trail().current(), &web_and_files());
}

/// What is said to her next, as the docs of [`Agent`] find it, but closed.
async fn next_prompt(ada: &Agent<Line>, from: &mut Revision) -> Heard<Parcel<Prompt>> {
    loop {
        let entry = ada.watch(*from).await?;
        *from = entry.at;
        if let Change::Asked {
            command: Command::Say { to, prompt, .. },
            outcome: Ok(Done::UnderWay),
            ..
        } = entry.change
            && to == *ada.incarnation()
        {
            return Ok(prompt);
        }
    }
}

/// The engine counts a prompt for what ada answers. For what she writes, her program has to open it.
#[test]
fn g24_what_an_agent_writes_descends_from_a_prompt_that_its_program_has_opened() {
    for opens in [false, true] {
        let line = Line::new(&well());
        let gang = Gang::new(line.clone());
        let mut me = now(gang.operator()).unwrap();
        let [mut ada, mut bea] = ["ada", "bea"].map(|name| now(gang.join(name)).unwrap());
        now(ada.claim(job(1), ["src"])).unwrap();
        let page = now(ada.read("src/a")).unwrap();
        now(me.read("docs/a")).unwrap();
        let mut from = now(gang.now()).unwrap();
        // The first is refused, because it is for a task that she does not hold, and the second is not for her.
        let not_hers = now(me.say(ada.incarnation(), job(2), "no", 3));
        let task = job(2);
        assert_eq!(
            not_hers.err(),
            Some(CallError::Refused(Refusal::NotNow { task }))
        );
        for (run, text) in [(bea.incarnation(), "not you"), (ada.incarnation(), "go")] {
            drop(now(me.say(run, None, text, 3)).unwrap());
        }
        let prompt = now(next_prompt(&ada, &mut from)).unwrap();
        assert_eq!(now(gang.now()), Ok(from));
        if opens {
            assert_eq!(ada.open(prompt).as_str(), "go");
        }
        now(writes(&mut ada, job(1), &page, "new")).unwrap();
        now(bea.read("src/a")).unwrap();
        let read = if opens { web_and_files() } else { web() };
        assert_eq!(bea.trail().current(), &read);
    }
}

#[test]
fn g22_what_the_engine_has_forgotten_nobody_can_wait_for() {
    let line = Line::new(&well());
    let mut s = Stage::begin(&line);
    let gang = Gang::new(line.clone());
    let turn = now(s.ada.say(None, "go", 3)).unwrap();
    now(s.me.wait(&turn)).unwrap();
    line.world().toy.room = Some(1);
    now(s.me.enqueue("three")).unwrap();
    let (key, highest) = (turn.id().key, turn.id().key);
    let spent = CallError::Unheard(Unheard::KeySpent { key, highest });
    assert_eq!(now(s.me.wait(&turn)).err(), Some(spent.clone()));
    assert_eq!(now(gang.wait(turn.id())).err(), Some(spent));

    // Nor for what was skipped, since nothing can come under that key any more. After the highest, it still can.
    let by = Author::Agent(ada());
    let [skipped, last, next] = [2, 3, 4].map(|key| id(&by, key));
    let said = line.deliver(&Ask(last.clone(), say(&ada(), "go on")));
    assert_eq!(said, done(Done::UnderWay));
    let (key, highest) = (skipped.key, last.key);
    let spent = CallError::Unheard(Unheard::KeySpent { key, highest });
    assert_eq!(now(gang.wait(&skipped)).err(), Some(spent));
    let unused = |key| CallError::Unheard(Unheard::Unused { key });
    assert_eq!(now(gang.wait(&next)).err(), Some(unused(next.key)));

    // Nor for what a start has not asked that is over, also if it never asked anything. A later one still can.
    line.deliver(&order(KEYS * 2, Command::Dismiss { run: ada() }));
    line.deliver(&Join(1, "bea", 1));
    let [bea, later] = [1, 2].map(|generation| start(1, "bea", generation));
    line.deliver(&Leave(bea.clone()));
    for (ask, run) in [(next, ada()), (id(&Author::Agent(bea.clone()), 1), bea)] {
        let ended = CallError::Unheard(Unheard::Ended { run });
        assert_eq!(now(gang.wait(&ask)).err(), Some(ended));
    }
    let first = id(&Author::Agent(later), 1);
    assert_eq!(now(gang.wait(&first)).err(), Some(unused(first.key)));
}

/// So a start does not count as there because of a wait that nobody awaits any more.
#[test]
fn whoever_drops_a_wait_waits_no_more() {
    let line = Line::new(&None);
    let mut s = Stage::begin(&line);
    let turn = now(s.me.say(&ada(), None, "go", 3)).unwrap();
    let waiting = || line.world().waiting;
    let gang = Gang::new(line.clone());
    let (mut end, mut next) = (
        Box::pin(gang.wait(turn.id())),
        Box::pin(s.ada.watch(line.toy().revision())),
    );
    assert!(poll_for(9, end.as_mut()).is_none());
    assert!(poll_for(9, next.as_mut()).is_none());
    assert_eq!(waiting(), 2);
    drop(end);
    assert_eq!(waiting(), 1);
    drop(next);
    assert_eq!(waiting(), 0);
    let mut end = Box::pin(s.ada.wait(&turn));
    assert!(poll_for(9, end.as_mut()).is_none());
    assert_eq!(waiting(), 1);
    drop(end);
    assert_eq!(waiting(), 0);
}

/// Each has asked for something that is still on its way when the connection breaks.
#[test]
fn g16_whoever_may_not_ask_any_more_hears_nothing_of_what_is_on_its_way() {
    let not_yours = CallError::Unheard(Unheard::NotYours);
    let command = enqueue("three");
    for (by, comes_before) in [operator(1), Author::Agent(ada())]
        .into_iter()
        .flat_map(|by| [true, false].map(|before| (by.clone(), before)))
    {
        let line = Line::new(&None);
        let mut s = Stage::begin(&line);
        let there = now(s.me.say(&ada(), None, "go", 3)).unwrap();
        let (before, turn) = (line.toy().revision(), id(&by, 9));
        let tasks = line.toy().tasks.len();
        let copy = Ask(turn.clone(), command.clone());
        let looks = || line.toy().look_for(before, &turn, &command);
        line.connect_anew();
        let heard = [now(s.me.wait(&there)).err(), now(s.ada.wait(&there)).err()];
        assert_eq!(heard, [Some(not_yours.clone()), Some(not_yours.clone())]);
        // Nothing has come, and that is not the end of it. Whoever asks anew now gets it twice.
        assert_eq!(looks(), Found::NothingWasDone);
        let mut blind = line.toy();
        let anew = id(&operator(1), 10);
        blind.ask(&anew, &command).unwrap().unwrap();
        if by != anew.by {
            blind.deliver(&copy);
            assert_eq!(blind.tasks.len(), tasks + 2);
        }

        if comes_before {
            line.deliver(&copy);
        }
        now(s.me.resume()).unwrap();
        now(s.ada.rejoin()).unwrap();
        // Now a higher key is used, and that start is over. So nothing comes any more, and what they see holds.
        line.deliver(&order(KEYS * 2, enqueue("four")));
        let reply = line.deliver(&copy);
        assert_eq!(
            line.toy().tasks.len(),
            tasks + 1 + usize::from(comes_before)
        );
        let found = if comes_before {
            Found::Came(Ok(Done::Enqueued { task: job(3) }))
        } else {
            assert!(reply.unheard().is_some());
            Found::NothingWasDone
        };
        assert_eq!(looks(), found);
        let end = now(Gang::new(line.clone()).wait(&turn));
        assert_eq!(end.is_ok(), comes_before);
    }
}

/// The first try gets lost, and comes late.
#[test]
fn g16_a_call_that_may_not_ask_any_more_may_still_be_done() {
    let line = Line::new(&None);
    let mut s = Stage::begin(&line);
    let (from, tasks) = (line.toy().revision(), line.toy().tasks.len());
    {
        let mut world = line.world();
        (world.turns, world.taken, world.troubles) = (vec![(4, 5)], 0, 1);
    }
    let mut call = s.me.enqueue("three");
    assert_eq!(now(&mut call), Err(CallError::Lost(Lost)));
    line.connect_anew();
    let not_yours = Err(CallError::Unheard(Unheard::NotYours));
    assert_eq!(now(&mut call), not_yours);
    assert_eq!(line.toy().tasks.len(), tasks);
    drop(call);
    // It comes now, and whoever begins again finds it.
    now(s.me.resume()).unwrap();
    assert_eq!(line.toy().tasks.len(), tasks + 1);
    let entry = now(s.me.watch(from)).unwrap();
    let task = job(tasks as u64 + 1);
    let is_it = |change| matches!(change, Change::Asked { outcome: Ok(Done::Enqueued { task: it }), .. } if it == task);
    assert!(is_it(entry.change));
}

/// The engine began the start over a line that broke before it could say so. Nobody speaks for that one.
#[test]
fn g11_a_start_that_nobody_heard_of_ends_with_the_next() {
    let line = Line::new(&None);
    let gang = Gang::new(line.clone());
    for polls in [1, 2] {
        let mut joins = Box::pin(gang.join("ada"));
        assert!(poll_for(polls, joins.as_mut()).is_none());
        line.connect_anew();
        assert_eq!(now(joins).unwrap_err(), CallError::Lost(Lost));
        let begun = line.toy().live[&agent("ada")].clone();
        assert!(line.may_speak(&Author::Agent(begun.clone())).is_err());
        let s = now(gang.join("ada")).unwrap();
        assert!(*s.incarnation() > begun);
        assert_eq!(line.toy().live[&agent("ada")], *s.incarnation());
        now(s.beat()).unwrap();
    }
}

#[test]
fn whoever_connects_anew_joins_again_or_resumes() {
    let line = Line::new(&well());
    let mut s = Stage::begin(&line);
    // This goes on whoever is over by then.
    let write = now(s.ada.write(job(1), &s.page, "new")).unwrap();
    let (from, sent) = (revision(1, 0), line.world().sent);
    line.connect_anew();
    let all = |s: &mut Stage| {
        [
            now(s.me.read("docs/a")).map(drop),
            now(s.me.watch(from)).map(drop),
            now(s.me.wait(&write)).map(drop),
            now(s.ada.read("docs/a")).map(drop),
            now(s.ada.watch(from)).map(drop),
            now(s.ada.wait(&write)).map(drop),
            now(s.ada.beat()),
            now(s.ada.leave()),
        ]
    };
    for heard in all(&mut s) {
        assert_eq!(heard, Err(CallError::Unheard(Unheard::NotYours)));
    }
    assert_eq!((line.world().sent, s.trails()), (sent, [web(), web()]));
    now(s.me.resume()).unwrap();
    now(s.ada.rejoin()).unwrap();
    for heard in all(&mut s) {
        assert_eq!(heard, Ok(()));
    }
}

#[test]
fn g24_a_text_that_is_written_and_read_again_keeps_its_lineage() {
    let line = Line::new(&well());
    let mut s = Stage::begin(&line);
    let notes = now(s.ada.read("docs/a")).unwrap();
    let page = now(writes(&mut s.ada, job(1), &s.page, notes.text().unwrap())).unwrap();
    // That it is there now is the last entry.
    let landed = Some(line.toy().revision());
    assert_eq!(s.trails(), [web(), web_and_files()]);
    let again = now(s.me.read("src/a")).unwrap();
    assert_eq!(again.text(), notes.text());
    assert_eq!([page.revision(), again.revision()], [landed; 2]);
    assert_eq!(s.trails()[0], web_and_files());

    // Also when the engine starts over, and for whoever has read nothing yet.
    line.deliver(&StartOver(2));
    let mut other = now(Gang::new(line.clone()).operator()).unwrap();
    now(other.read("src/a")).unwrap();
    assert_eq!(other.trail().current(), &web_and_files());
}

#[test]
fn g19_the_end_of_a_turn_can_be_had_when_its_start_is_over() {
    let line = Line::new(&None);
    let mut s = Stage::begin(&line);
    let gang = Gang::new(line.clone());
    let turn = now(s.ada.say(job(1), "go", 3)).unwrap();
    let wait = gang.wait(turn.id());
    let next = now(s.ada.say(job(1), "go on", 3)).unwrap();
    assert!(poll_for(5, s.ada.wait(&next)).is_none());
    // The engine knows that she waits, or she would fall silent.
    assert_eq!(line.world().waiter, Some(Author::Agent(ada())));
    now(s.me.dismiss(&ada())).unwrap();
    // It is still under way, and that she is over does not end it.
    assert!(poll_for(9, s.me.wait(&turn)).is_none());
    line.world().ends = well();
    // It came too late, and only whoever gets the reason has read it.
    let (why, spent) = (Silence::Late, Some(Units::new(2)));
    let late = CallError::Unanswered { why, spent };
    assert_eq!(now(s.ada.wait(&next)), Err(late.clone()));
    // Whoever is not in the gang gets the entry, and lets nobody be heard.
    for entry in [now(wait), now(gang.wait(turn.id()))] {
        let end = entry.unwrap().change;
        assert!(matches!(end, Change::Unanswered { ask, .. } if ask == *turn.id()));
    }
    assert_eq!(line.world().waiter, None);
    assert_eq!(s.trails(), [web(), web_and_files()]);
    assert_eq!(now(s.ada.wait(&turn)), Err(late.clone()));
    // The operator waits last, and that does not let ada be heard. The end is the same for them, and now they have
    // read it too.
    assert_eq!(now(s.me.wait(&turn)), Err(late));
    assert_eq!(line.world().waiter, Some(operator(1)));
    assert_eq!(s.trails(), [web_and_files(), web_and_files()]);
}

#[test]
fn an_agent_waits_for_work_as_itself_and_takes_it() {
    let line = Line::new(&None);
    let mut s = Stage::begin(&line);
    let from = now(Gang::new(line.clone()).now()).unwrap();
    let mut next = Box::pin(s.ada.watch(from));
    assert!(poll_for(9, next.as_mut()).is_none());
    // The engine knows that she waits, and she does other things meanwhile.
    assert_eq!(line.world().waiter, Some(Author::Agent(ada())));
    now(s.ada.finish(job(1))).unwrap();
    assert!(
        matches!(now(next).unwrap().change, Change::Asked { ask, .. } if ask.key == Key::new(2))
    );
    now(s.me.enqueue("three")).unwrap();
    let entry = now(s.ada.watch(revision(1, from.count() + 1))).unwrap();
    let Change::Asked {
        outcome: Ok(Done::Enqueued { task }),
        ..
    } = entry.change
    else {
        panic!("{entry:?}")
    };
    now(s.ada.claim(task, ["docs/a"])).unwrap();
    // Whoever only looks on is nobody in the gang.
    now(Gang::new(line.clone()).watch(from)).unwrap();
    assert_eq!(
        (line.world().waiter.clone(), s.trails()),
        (None, [web(), web()])
    );
}

#[test]
fn an_agent_writes_while_its_program_waits_for_the_answer() {
    let line = Line::new(&None);
    let mut s = Stage::begin(&line);
    let gang = Gang::new(line.clone());
    let turn = now(s.ada.say(job(1), "go", 3)).unwrap();
    let mut answer = Box::pin(gang.wait(turn.id()));
    assert!(poll_for(9, answer.as_mut()).is_none());
    let write = now(s.ada.write(job(1), &s.page, "new")).unwrap();
    assert!(poll_for(5, s.ada.wait(&write)).is_none());
    line.deliver(&Carry(write.id().clone(), Part::All, true));
    assert_eq!(now(s.ada.wait(&write)).unwrap().text(), Some("new"));
    assert!(poll_for(9, answer.as_mut()).is_none());
    line.world().toy.end_all(&well());
    let end = now(answer).unwrap().change;
    assert!(matches!(end, Change::Answered { ask, .. } if ask == *turn.id()));
    // Nobody has read it yet. Now it is there, so whoever waits for it here gets it at once.
    assert_eq!(s.trails(), [web(), web()]);
    assert_eq!(
        poll_for(3, s.ada.wait(&turn)).unwrap().unwrap().0.as_str(),
        "done"
    );
    assert_eq!(s.trails(), [web(), web_and_files()]);
}

/// The example at [`Operator::note`].
async fn next_note(ada: &mut Agent<Line>, from: &mut Revision) -> Heard<Prompt> {
    loop {
        let entry = ada.watch(*from).await?;
        *from = entry.at;
        if let Change::Asked {
            command: Command::Note { to, text, .. },
            outcome: Ok(_),
            ..
        } = entry.change
            && to == *ada.incarnation()
        {
            return Ok(ada.open(text));
        }
    }
}

/// Whatever gets lost, and wherever either of them stops: it is noted once, her program gets it, and the engine does
/// not say so before. She has its lineage when she has its text.
#[test]
fn g27_a_note_gets_to_whoever_watches() {
    every_way(&None, |line| {
        let (mut s, gang) = (Stage::begin(line), Gang::new(line.clone()));
        let mut from = line.toy().revision();
        let begin = from;
        now(s.me.read("docs/a")).unwrap();
        line.world().troubles = 3;
        let ask = {
            let mut call = s.me.note(&ada(), job(1), "mind the tests");
            loop {
                match line.drive(&mut call) {
                    None | Some(Err(CallError::Lost(Lost))) => {}
                    heard => break heard.unwrap().unwrap(),
                }
            }
        };
        let mut found = None;
        while found.is_none() {
            assert_eq!(notes_ended(&line.toy()), []);
            assert_eq!(s.trails()[1], web());
            // What she has seen by then, she does not look at again.
            found = match line.drive(next_note(&mut s.ada, &mut from)) {
                None | Some(Err(CallError::Lost(Lost))) => None,
                heard => Some(heard.unwrap().unwrap()),
            };
        }
        assert_eq!(found.unwrap().as_str(), "mind the tests");
        assert_eq!(s.trails()[1], web_and_files());
        while !is_heard(line.drive(s.ada.watch(from)).map(|entry| entry.map(drop))) {}
        line.world().troubles = 0;
        let toy = line.toy();
        let is_it = |Kept(it): &&Kept<Entry>| {
            matches!(
                it.change,
                Change::Asked {
                    command: Command::Note { .. },
                    ..
                }
            )
        };
        assert_eq!(toy.after(begin).unwrap().iter().filter(is_it).count(), 1);
        let end = now(gang.wait(&ask)).unwrap();
        let how = NoteEnd::Given;
        assert!(end.change.same(&Change::Noted { ask, how }));
    });
}

/// It asks where the history stands and goes on from there, as whoever waits for work does. So the note is behind it.
#[test]
fn g27_whoever_watches_from_now_on_has_jumped_over_a_note() {
    let line = Line::new(&None);
    let (mut s, gang) = (Stage::begin(&line), Gang::new(line.clone()));
    let ask = now(s.me.note(&ada(), None, "mind the tests")).unwrap();
    let from = now(gang.now()).unwrap();
    assert!(poll_for(9, s.ada.watch(from)).is_none());
    now(s.me.enqueue("three")).unwrap();
    let next = now(s.ada.watch(from)).unwrap().at;
    assert!(poll_for(9, s.ada.watch(next)).is_none());
    // Others have seen it, and that does not count.
    let before = revision(1, from.count() - 1);
    assert_eq!(now(gang.watch(before)).unwrap().at, from);
    assert_eq!(now(s.me.watch(before)).unwrap().at, from);
    assert!(poll_for(9, gang.watch(next)).is_none());
    assert!(poll_for(9, gang.wait(&ask)).is_none());
    now(s.ada.leave()).unwrap();
    let end = now(gang.wait(&ask)).unwrap();
    let how = NoteEnd::Unknown;
    assert!(end.change.same(&Change::Noted { ask, how }));
}

/// They end in another order than they began, and are waited for in yet another. Each gives its own.
#[test]
fn many_are_under_way_at_once() {
    fn is_free<T: Send + Sync + Unpin + 'static>(_: &T) {}
    let line = Line::new(&None);
    let mut s = Stage::begin(&line);
    let texts = ["one", "two", "three"];
    let turns = texts.map(|text| now(s.me.say(&ada(), None, text, 2)).unwrap());
    let write = now(s.ada.write(job(1), &s.page, "new")).unwrap();
    is_free(&turns);
    is_free(&write);
    // Everybody can ask for something else meanwhile.
    assert_eq!(now(s.me.enqueue("three")), Ok(job(3)));
    now(s.ada.claim(job(2), ["docs/a"])).unwrap();
    line.deliver(&Carry(write.id().clone(), Part::All, true));
    for at in [2, 0, 1] {
        let said = from_files(Ok(texts[at]), Some(at as u64));
        line.deliver(&Bring(ada(), turns[at].id().clone(), said));
    }
    for at in [1, 2, 0, 1] {
        let (answer, spent) = now(s.me.wait(&turns[at])).unwrap();
        let spent = spent.map(Units::get);
        assert_eq!((answer.as_str(), spent), (texts[at], Some(at as u64)));
    }
    assert_eq!(now(s.ada.wait(&write)).unwrap().text(), Some("new"));
}

/// Another of the gang gets the same, and has read it then. Whoever asked has not, as long as they do not wait.
#[test]
fn g24_whoever_waits_for_what_another_has_asked_takes_on_its_lineage() {
    let line = Line::new(&well());
    let mut s = Stage::begin(&line);
    now(s.ada.read("docs/a")).unwrap();
    let write = now(s.ada.write(job(1), &s.page, "new")).unwrap();
    let turn = now(s.ada.say(None, "go", 3)).unwrap();
    assert_eq!(s.trails(), [web(), web_and_files()]);
    let page = now(s.me.wait(&write)).unwrap();
    assert_eq!(s.trails(), [web_and_files(), web_and_files()]);
    assert_eq!(page.text(), Some("new"));
    // It is a page of this gang, and of whoever has read its text.
    assert_eq!(now(s.ada.wait(&write)), Ok(page.clone()));
    now(writes(&mut s.ada, job(1), &page, "newer")).unwrap();

    let mut other = now(Gang::new(line.clone()).join("bea")).unwrap();
    let theirs = now(other.say(None, "go", 3)).unwrap();
    assert_eq!(other.trail().current(), &Lineage::PRISTINE);
    now(other.wait(&theirs)).unwrap();
    assert_eq!(other.trail().current(), &lineage_of("docs"));
    now(s.me.wait(&turn)).unwrap();

    // What was not written nobody gets.
    let line = Line::new(&badly(Silence::Late, Part::Nothing, true));
    let mut s = Stage::begin(&line);
    now(s.ada.read("docs/a")).unwrap();
    let write = now(s.ada.write(job(1), &s.page, "new")).unwrap();
    assert_eq!(now(s.me.wait(&write)), Err(CallError::Untouched));
    assert_eq!(s.trails(), [web(), web_and_files()]);
}

/// Whether it is the same kind of outcome in the first history, with whatever number.
fn is_like(done: &Done, right: &Done) -> bool {
    match (done, right) {
        (Done::Enqueued { task }, Done::Enqueued { .. }) => task.epoch() == at(1),
        _ => discriminant(done) == discriminant(right),
    }
}

#[test]
fn g26_what_is_no_reply_to_a_call_is_a_wrong_one() {
    let play = |call: Act, lies| {
        let line = Line::new(&well());
        let mut stage = Stage::begin(&line);
        line.world().lies = lies;
        let is_wrong = call(&mut stage) == Err(CallError::WrongReply);
        assert!(!is_wrong || stage.trails() == [web(), web()]);
        is_wrong
    };
    for (call, right) in all_calls() {
        for done in dones() {
            let is_wrong = !is_like(&done, &right);
            let lies = Lies {
                done: Some(done),
                ..Lies::default()
            };
            assert_eq!(play(call, lies.clone()), is_wrong, "{right:?} {lies:?}");
        }
    }

    // The write, and what each of the two says.
    let (hers, mine) = (id(&Author::Agent(ada()), 2), id(&operator(1), 3));
    for (number, own) in [(1, &hers), (2, &hers), (7, &mine)] {
        let (call, _) = all_calls()[number];
        for mut change in changes() {
            assert!(play(call, ends_with(&change)), "{change:?}");
            if let Some(ask) = ask_of(&mut change) {
                *ask = own.clone();
            }
            let fits = match &change {
                Change::Written {
                    how: WriteEnd::Unknown { barrier },
                    ..
                } if barrier.epoch() != at(1) => false,
                Change::Written { .. } => number == 1,
                Change::Answered { .. } | Change::Unanswered { .. } => number != 1,
                _ => false,
            };
            let lies = ends_with(&change);
            assert_eq!(play(call, lies.clone()), !fits, "{lies:?}");
        }
    }

    // No write ends before the state that it was to change, however it ends.
    for (part, is_heard) in [
        (Part::All, true),
        (Part::Nothing, true),
        (Part::Half, false),
    ] {
        let ends = badly(Silence::Late, part, is_heard);
        for (count, is_after) in [(1, false), (7, false), (8, false), (9, true)] {
            let line = Line::new(&ends);
            let mut s = Stage::begin(&line);
            line.world().lies = stands_at(revision(1, count));
            let heard = now(writes(&mut s.ada, job(1), &s.page, "x"));
            let is_wrong = heard == Err(CallError::WrongReply);
            assert_eq!(is_wrong, !is_after, "{count}: {heard:?}");
        }
    }

    let line = Line::new(&None);
    line.world().lies.run = Some(start(1, "bea", 1));
    let gang = Gang::new(line);
    assert_eq!(now(gang.join("ada")).unwrap_err(), CallError::WrongReply);
}

/// Which message a no answers is for the connection to know.
#[test]
fn g23_a_no_is_told_as_it_was_said() {
    let start = |lies: Lies| {
        let line = Line::new(&well());
        let mut s = Stage::begin(&line);
        let turn = now(s.me.say(&ada(), None, "go", 3)).unwrap();
        line.world().lies = lies;
        (Gang::new(line), s, turn)
    };
    for why in refusals() {
        let refused = Err(CallError::Refused(why.clone()));
        let lies = Lies {
            refusal: Some(why),
            ..Lies::default()
        };
        for (call, _) in all_calls() {
            assert_eq!(call(&mut start(lies.clone()).1), refused);
        }
        let (gang, mut s, _) = start(lies);
        for heard in [
            now(s.ada.read("docs/a")).map(drop),
            now(s.me.read("docs/a")).map(drop),
            now(s.ada.rejoin()),
            now(gang.join("ada")).map(drop),
        ] {
            assert_eq!(heard, refused);
        }
        assert_eq!(s.trails(), [web(), web()]);
    }
    let from = revision(1, 0);
    for why in unheards() {
        let unheard = Err(CallError::Unheard(why.clone()));
        let lies = Lies {
            unheard: Some(why),
            ..Lies::default()
        };
        for (call, _) in all_calls() {
            assert_eq!(call(&mut start(lies.clone()).1), unheard);
        }
        let (gang, mut s, turn) = start(lies);
        for heard in [
            now(gang.now()).map(drop),
            now(gang.operator()).map(drop),
            now(gang.join("ada")).map(drop),
            now(gang.watch(from)).map(drop),
            now(gang.wait(turn.id())).map(drop),
            now(s.me.resume()),
            now(s.me.watch(from)).map(drop),
            now(s.me.wait(&turn)).map(drop),
            now(s.ada.wait(&turn)).map(drop),
            now(s.ada.rejoin()),
            now(s.ada.read("docs/a")).map(drop),
            now(s.ada.watch(from)).map(drop),
            now(s.ada.beat()),
            now(s.ada.leave()),
        ] {
            assert_eq!(heard, unheard);
        }
        assert_eq!(s.trails(), [web(), web()]);
    }
}

#[test]
fn g26_whoever_begins_again_begins_anew() {
    let line = Line::new(&None);
    let mut s = Stage::begin(&line);
    let refuses = |s: &mut Stage, runs: &[Incarnation], keys: &[(u64, u64)]| {
        let shown = format!("{s:?}");
        for run in runs {
            line.world().lies.run = Some(run.clone());
            assert_eq!(now(s.ada.rejoin()), Err(CallError::WrongReply), "{run:?}");
        }
        for (epoch, last) in keys {
            line.world().lies.keys = Some((at(*epoch), Key::new(*last)));
            assert_eq!(now(s.me.resume()), Err(CallError::WrongReply), "{last}");
        }
        line.world().lies = Lies::default();
        // It has changed nothing.
        assert_eq!(format!("{s:?}"), shown);
    };
    // Her first start had claimed a task under key 1, and a new claim under that would only hear of the old one.
    let [first, same] = [1, 2].map(|generation| start(1, "ada", generation));
    let of_bea = start(1, "bea", 3);
    let runs = [first, same, of_bea];
    refuses(&mut s, &runs, &[(1, 0), (1, 2), (1, KEYS + 1)]);
    // Nor has a try that is dropped. `Debug` shows no key.
    assert!(poll_for(1, s.ada.rejoin()).is_none());
    assert!(poll_for(1, s.me.resume()).is_none());
    let hers = id(&Author::Agent(ada()), 2);
    assert_eq!(s.ada.finish(job(9)).id(), Some(&hers));
    assert_eq!(s.me.finish(job(9)).id(), Some(&id(&operator(1), 3)));
    now(s.me.enqueue("three")).unwrap();

    line.world().lies.keys = Some((at(1), Key::new(KEYS + 2)));
    now(s.me.resume()).unwrap();
    line.world().lies = Lies::default();
    now(s.ada.rejoin()).unwrap();
    now(s.ada.claim(job(2), ["src"])).unwrap();

    // Nor does anybody go back to an earlier history.
    line.deliver(&StartOver(2));
    now(s.ada.rejoin()).unwrap();
    now(s.me.resume()).unwrap();
    let early = start(1, "ada", 9);
    refuses(&mut s, &[early], &[(1, u64::MAX)]);
    // A new one may count from the beginning.
    line.world().lies.keys = Some((at(3), Key::new(0)));
    now(s.me.resume()).unwrap();
}

#[test]
fn g26_whoever_waits_gets_the_end_of_that_and_a_watcher_the_next_entry() {
    let line = Line::new(&well());
    let mut s = Stage::begin(&line);
    let turn = now(s.ada.say(None, "go", 3)).unwrap().id().clone();
    let gang = Gang::new(line.clone());
    let gives = |lies| {
        line.world().lies = lies;
        now(gang.wait(&turn)).map(drop)
    };
    let wrong = Err(CallError::WrongReply);
    assert_eq!(gives(Lies::default()), Ok(()));
    // An outcome is an end if it is one of this command, and not that it is under way.
    let run = ada();
    let commands = [
        (enqueue("one"), Done::Enqueued { task: job(1) }),
        (claim(&run, 1, &["src"]), Done::Claimed),
        (say(&run, "go"), Done::UnderWay),
        (remind(&run, "go"), Done::UnderWay),
        (write(1, "src/a", None, "x"), Done::UnderWay),
        (finish(1), Done::Finished),
        (call_off(1), Done::Finished),
        (
            Command::Clear {
                barrier: barrier(1, 1),
            },
            Done::Cleared,
        ),
        (Command::Dismiss { run }, Done::Dismissed),
    ];
    for (command, right) in &commands {
        for done in dones() {
            let fits = is_like(&done, right);
            let lies = ends_with(&Change::Asked {
                ask: turn.clone(),
                command: command.clone(),
                outcome: Ok(done.clone()),
            });
            let is_end = fits && done != Done::UnderWay;
            let expected = if is_end { Ok(()) } else { wrong.clone() };
            assert_eq!(gives(lies), expected, "{command:?} {done:?}");
            let seen = now(gang.watch(revision(1, 0))).map(drop);
            assert_eq!(seen, if fits { Ok(()) } else { wrong.clone() });
        }
    }
    // Nothing is done with what is of another history. To refuse that is right.
    let (run, there, far) = (ada(), start(2, "ada", 2), task(2, 1));
    let mut said = say(&run, "go");
    if let Command::Say { task, .. } = &mut said {
        *task = Some(far);
    }
    for (command, done) in [
        (enqueue("one"), Done::Enqueued { task: far }),
        (claim(&there, 1, &["src"]), Done::Claimed),
        (claim(&run, far, &["src"]), Done::Claimed),
        (say(&there, "go"), Done::UnderWay),
        (remind(&there, "go"), Done::UnderWay),
        (noted(&said), Done::UnderWay),
        (said, Done::UnderWay),
        (write(far, "src/a", None, "x"), Done::UnderWay),
        (write(1, "src/a", Some(revision(2, 1)), "x"), Done::UnderWay),
        (finish(far), Done::Finished),
        (
            Command::Clear {
                barrier: barrier(2, 1),
            },
            Done::Cleared,
        ),
        (Command::Dismiss { run: there }, Done::Dismissed),
    ] {
        for (outcome, expected) in [
            (Ok(done), wrong.clone()),
            (Err(Refusal::Unsupported), Ok(())),
        ] {
            let (ask, command) = (turn.clone(), command.clone());
            let change = Change::Asked {
                ask,
                command,
                outcome,
            };
            assert_eq!(gives(ends_with(&change)), expected, "{change:?}");
            let seen = now(gang.watch(revision(1, 0))).map(drop);
            assert_eq!(seen, expected, "{change:?}");
        }
    }
    // A refusal names what is of this history, or of the one that was asked for, and it is this one that is there.
    let foreign = [(2, 1), (3, 1), (1, 1)].map(|(asked, now)| {
        let (asked, now) = (at(asked), at(now));
        Refusal::OtherHistory { asked, now }
    });
    for why in refusals().into_iter().chain(foreign) {
        for (command, known) in [
            (enqueue("one"), [at(1), at(1)]),
            (finish(1), [at(1), at(1)]),
            (finish(far), [at(1), at(2)]),
        ] {
            let is_right = match &why {
                Refusal::Ended { run } => known.contains(&run.epoch()),
                Refusal::OtherHistory { asked, now } => {
                    *now == at(1) && *asked == known[1] && asked != now
                }
                Refusal::Quarantined { barrier } => known.contains(&barrier.epoch()),
                Refusal::NotNow { task }
                | Refusal::Finished { task }
                | Refusal::NotLeased { task }
                | Refusal::Held { task } => known.contains(&task.epoch()),
                _ => true,
            };
            let change = Change::Asked {
                ask: turn.clone(),
                command,
                outcome: Err(why.clone()),
            };
            let expected = if is_right { Ok(()) } else { wrong.clone() };
            assert_eq!(gives(ends_with(&change)), expected, "{change:?}");
            let seen = now(gang.watch(revision(1, 0))).map(drop);
            assert_eq!(seen, expected, "{change:?}");
        }
    }
    for mut change in changes() {
        assert_eq!(gives(ends_with(&change)), wrong, "{change:?}");
        if let Some(ask) = ask_of(&mut change) {
            *ask = turn.clone();
        }
        let is_end = match &change {
            Change::Asked { outcome, .. } => outcome.is_err(),
            Change::Written {
                how: WriteEnd::Unknown { barrier },
                ..
            } => barrier.epoch() == at(1),
            Change::Answered { .. }
            | Change::Unanswered { .. }
            | Change::Written { .. }
            | Change::Noted { .. } => true,
            _ => false,
        };
        let expected = if is_end { Ok(()) } else { wrong.clone() };
        assert_eq!(gives(ends_with(&change)), expected, "{change:?}");
        if ask_of(&mut change).is_some() {
            let seen = now(gang.watch(revision(1, 0))).map(drop);
            assert_eq!(seen, expected, "{change:?}");
        }
    }
    // Another history, and before the first entry of this one.
    for place in [revision(2, 1), revision(1, 0)] {
        assert_eq!(gives(stands_at(place)), wrong);
    }
    assert_eq!(gives(stands_at(revision(1, 1))), Ok(()));

    let from = |count| now(gang.watch(revision(1, count))).map(|entry| entry.at.count());
    line.world().lies = Lies::default();
    assert_eq!([from(0), from(4)], [Ok(1), Ok(5)]);
    for place in [revision(1, 4), revision(1, 6), revision(2, 5)] {
        line.world().lies = stands_at(place);
        assert_eq!(from(4), wrong.clone().map(|()| 0));
    }
    // After the last revision that there can be, nothing comes.
    line.world().lies.next = Some(Entry::new(
        revision(1, u64::MAX),
        Change::Joined { run: ada() },
    ));
    assert_eq!(from(u64::MAX), wrong.clone().map(|()| 0));
    // The name of a file says nothing of a history.
    let place = file("src/a");
    line.world().lies = ends_with(&Change::Found { place });
    assert_eq!(from(0), Ok(1));
    // An entry of the first history tells of nobody from the second.
    for epoch in [1, 2] {
        let (run, by) = (start(epoch, "ada", 1), operator(epoch));
        let (first, how) = (id(&by, 1), WriteEnd::Untouched);
        let asked = Change::Asked {
            ask: first.clone(),
            command: finish(task(epoch, 1)),
            outcome: Ok(Done::Finished),
        };
        let said = Change::Answered {
            ask: first.clone(),
            said: Parcel::new(Lineage::PRISTINE, (Answer::new("one").unwrap(), None)),
        };
        let silence = Change::Unanswered {
            ask: first.clone(),
            why: Parcel::new(Lineage::PRISTINE, (Silence::Late, None)),
        };
        for change in [
            Change::Joined { run: run.clone() },
            Change::Left { run: run.clone() },
            Change::Silent { run },
            Change::Noted {
                ask: first.clone(),
                how: NoteEnd::Given,
            },
            Change::Written { ask: first, how },
            asked,
            said,
            silence,
        ] {
            line.world().lies = ends_with(&change);
            let expected = if epoch == 1 {
                Ok(1)
            } else {
                Err(CallError::WrongReply)
            };
            assert_eq!(from(0), expected, "{change:?}");
        }
    }
}

#[test]
fn g26_whoever_watches_as_one_of_the_gang_watches_their_own_history() {
    let line = Line::new(&None);
    let mut s = Stage::begin(&line);
    line.deliver(&StartOver(2));
    now(s.me.resume()).unwrap();
    now(s.ada.rejoin()).unwrap();
    // Here an engine says that there is a gap, and this one gives an entry of the first history.
    line.world().lies.next = Some(Entry::new(revision(1, 1), Change::Joined { run: ada() }));
    let (from, wrong) = (revision(1, 0), Err(CallError::WrongReply));
    assert_eq!(now(s.me.watch(from)).map(drop), wrong);
    assert_eq!(now(s.ada.watch(from)).map(drop), wrong);
    // Whoever watches as nobody is of no history.
    assert_eq!(now(Gang::new(line).watch(from)).map(drop), Ok(()));
}

#[test]
fn g26_a_page_is_of_the_history_of_whoever_reads() {
    let line = Line::new(&None);
    let mut s = Stage::begin(&line);
    line.deliver(&StartOver(2));
    now(s.me.resume()).unwrap();
    let trail = s.me.trail().current().clone();
    for epoch in [1, 3] {
        line.world().lies = stands_at(revision(epoch, 5));
        assert_eq!(now(s.me.read("docs/a")), Err(CallError::WrongReply));
        // Where nothing is, there is no revision that could be wrong.
        let none = now(s.me.read("docs/none")).unwrap();
        assert_eq!((none.text(), none.revision()), (None, None));
    }
    // They have not got the text, so they have not read it.
    assert_eq!(s.me.trail().current(), &trail);
    line.world().lies = Lies::default();
    assert_eq!(now(s.me.read("docs/a")).unwrap().text(), Some("notes"));
}

fn ends_with(change: &Change) -> Lies {
    Lies {
        change: Some(change.clone()),
        ..Lies::default()
    }
}

fn stands_at(at: Revision) -> Lies {
    Lies {
        at: Some(at),
        ..Lies::default()
    }
}

/// Every call says so, and the next try gets through.
#[test]
fn g23_what_gets_lost_is_said_to_be_lost() {
    let line = Line::new(&well());
    let mut s = Stage::begin(&line);
    let gang = Gang::new(line.clone());
    let from = revision(1, 0);
    let turn = now(s.me.say(&ada(), None, "go", 3)).unwrap();
    // Only the reply gets lost, or all of it.
    for way in [2, 3] {
        for call in 0..12 {
            for (troubles, expected) in [(1, Err(CallError::Lost(Lost))), (0, Ok(()))] {
                {
                    let mut world = line.world();
                    (world.turns, world.taken) = (vec![(way, 5)], 0);
                    world.troubles = troubles;
                }
                let heard = match call {
                    0 => now(gang.now()).map(drop),
                    1 => now(gang.operator()).map(drop),
                    2 => now(gang.watch(from)).map(drop),
                    3 => now(gang.wait(turn.id())).map(drop),
                    4 => now(s.me.resume()),
                    5 => now(s.me.read("docs/a")).map(drop),
                    6 => now(s.me.watch(from)).map(drop),
                    7 => now(s.me.wait(&turn)).map(drop),
                    8 => now(s.ada.rejoin()),
                    9 => now(s.ada.read("src/a")).map(drop),
                    10 => now(s.ada.watch(from)).map(drop),
                    _ => now(s.ada.beat()),
                };
                assert_eq!(heard, expected, "{call}");
            }
        }
    }
}

#[test]
fn g15_whoever_is_over_by_the_time_that_it_comes_gets_nothing() {
    let dismissed = order(3, Command::Dismiss { run: ada() });
    let (asked, now_is) = (at(1), at(2));
    let other = Unheard::OtherHistory { asked, now: now_is };
    for (ends, why) in [
        (dismissed, Unheard::Ended { run: ada() }),
        (StartOver(2), other),
    ] {
        let expected = CallError::Unheard(why);
        let line = Line::new(&None);
        let mut s = Stage::begin(&line);
        let mut page = Box::pin(s.ada.read("docs/a"));
        assert!(poll_for(1, page.as_mut()).is_none());
        line.deliver(&ends);
        assert_eq!(now(page), Err(expected.clone()));
        assert_eq!(s.trails(), [web(), web()]);

        let line = Line::new(&None);
        let s = Stage::begin(&line);
        let mut beat = Box::pin(s.ada.beat());
        assert!(poll_for(1, beat.as_mut()).is_none());
        line.deliver(&ends);
        assert_eq!(now(beat), Err(expected));
    }
}

/// Writes `text` from `lineage` over the file as it is, and does not end it.
fn begins_to_write(line: &Line, key: u64, place: &str, lineage: &Lineage, text: &str) -> AskId {
    let turn = id(&Author::Agent(ada()), key);
    let mut reader = now(Gang::new(line.clone()).operator()).unwrap();
    let writes = Command::Write {
        task: job(1),
        place: file(place),
        seen: now(reader.read(place)).unwrap().revision(),
        contents: Parcel::new(lineage.clone(), Contents::new(text).unwrap()),
    };
    let said = line.deliver(&Ask(turn.clone(), writes));
    assert_eq!(said, done(Done::UnderWay));
    turn
}

/// The lineage that somebody gets who has read nothing before.
fn lineage_read(line: &Line, place: &str) -> Lineage {
    let mut other = now(Gang::new(line.clone()).operator()).unwrap();
    now(other.read(place)).unwrap();
    other.trail().current().clone()
}

/// The store has done it, or a part of it, and the engine has not heard so, or not yet, or starts over before it can.
#[test]
fn g24_what_may_have_landed_leaves_its_lineage() {
    let files = lineage_of("docs");
    for how in 0..4 {
        let line = Line::new(&None);
        now(Gang::new(line.clone()).join("ada")).unwrap();
        line.deliver(&ask(&ada(), 1, claim(&ada(), 1, &["src", "SRC"])));
        assert_eq!(lineage_read(&line, "src/a"), web());
        let turn = begins_to_write(&line, 2, "SRC/A", &files, "secret");
        match how {
            0 => drop(line.deliver(&Carry(turn, Part::All, false))),
            1 => drop(line.deliver(&Carry(turn, Part::Half, false))),
            2 => drop(line.deliver(&put("src/a", Some("secret")))),
            _ => {
                line.deliver(&put("src/a", Some("secret")));
                line.deliver(&StartOver(2));
            }
        }
        assert_eq!(lineage_read(&line, "src/a"), web_and_files(), "{how}");
    }
}

/// The second write may have changed nothing, so the first text may still be there.
#[test]
fn g24_what_may_not_have_landed_takes_no_lineage_away() {
    let line = Line::new(&None);
    now(Gang::new(line.clone()).join("ada")).unwrap();
    line.deliver(&ask(&ada(), 1, claim(&ada(), 1, &["docs/a"])));
    let first = begins_to_write(&line, 2, "docs/a", &web(), "from the web");
    line.deliver(&Carry(first, Part::All, true));
    let second = begins_to_write(&line, 3, "docs/a", &lineage_of("docs"), "ours");
    line.deliver(&Carry(second, Part::Nothing, false));
    assert_eq!(lineage_read(&line, "docs/a"), web_and_files());
}

/// She has said nothing, so only that she read it can tell, and that was an earlier start.
#[test]
fn g19_an_answer_has_the_lineage_of_a_file_that_the_agent_has_read() {
    let line = Line::new(&None);
    let mut bea = now(Gang::new(line.clone()).join("bea")).unwrap();
    now(bea.read("src/a")).unwrap();
    now(bea.rejoin()).unwrap();
    let (run, turn) = (bea.incarnation().clone(), id(&operator(1), 3));
    let mut go = say(&run, "go");
    if let Command::Say { prompt, .. } = &mut go {
        *prompt = Parcel::new(Lineage::PRISTINE, Prompt::new("go").unwrap());
    }
    line.deliver(&Ask(turn.clone(), go));
    let plain = Parcel::new(Lineage::PRISTINE, (Ok("well".to_owned()), None));
    line.deliver(&Bring(run, turn.clone(), plain));
    let gang = Gang::new(line);
    let Change::Answered { said, .. } = now(gang.wait(&turn)).unwrap().change else {
        unreachable!()
    };
    assert_eq!(said.lineage(), &web());
}

/// It shows in the lineage of what she writes or says, and what she answers too late, or why she does not, is hers too.
#[test]
fn g19_an_answer_has_the_lineage_of_all_that_the_agent_has_said_before() {
    for how in 0..4 {
        let line = Line::new(&None);
        let gang = Gang::new(line.clone());
        let mut s = now(gang.join("ada")).unwrap();
        line.deliver(&Join(1, "bea", 1));
        line.deliver(&ask(&ada(), 1, claim(&ada(), 1, &["src"])));
        let (go, files) = (id(&operator(1), 3), lineage_of("docs"));
        line.deliver(&Ask(go.clone(), say(&ada(), "go")));
        let mut to_bea = say(&start(1, "bea", 1), "look");
        if let Command::Say { prompt, .. } = &mut to_bea {
            *prompt = Parcel::new(files.clone(), Prompt::new("look").unwrap());
        }
        match how {
            0 => drop(begins_to_write(&line, 2, "src/a", &files, "x")),
            1 => drop(line.deliver(&ask(&ada(), 2, to_bea))),
            2 => drop(line.deliver(&Bring(ada(), go, from_files(Err(Silence::Failed), None)))),
            _ => {}
        }
        now(s.rejoin()).unwrap();
        if how == 3 {
            let late = id(&operator(1), 3);
            line.deliver(&Bring(ada(), late, from_files(Ok("late"), None)));
        }
        let (run, turn) = (s.incarnation().clone(), id(&operator(1), KEYS * 9));
        line.deliver(&Ask(turn.clone(), say(&run, "and now?")));
        let plain = Parcel::new(Lineage::PRISTINE, (Ok("well".to_owned()), None));
        line.deliver(&Bring(run, turn.clone(), plain));
        let Change::Answered { said, .. } = now(gang.wait(&turn)).unwrap().change else {
            unreachable!()
        };
        assert_eq!(said.lineage(), &web_and_files(), "{how}");
    }
}

/// This has to compile for every engine.
fn makes_all_futures<E: Engine>(
    gang: &Gang<E>,
    me: &mut Operator<E>,
    mut ada: Agent<E>,
    write: &UnderWay<Page>,
) {
    fn is_sent<F: IntoFuture<IntoFuture: Send>>(_: F) {}
    is_sent(gang.operator());
    is_sent(gang.join("ada"));
    is_sent(gang.now());
    is_sent(gang.watch(revision(1, 0)));
    is_sent(gang.wait(&id(&operator(1), 1)));
    is_sent(me.read("src/a"));
    is_sent(me.wait(write));
    is_sent(me.watch(revision(1, 0)));
    is_sent(me.resume());
    is_sent(ada.read("src/a"));
    is_sent(ada.wait(write));
    is_sent(ada.watch(revision(1, 0)));
    is_sent(ada.rejoin());
    // Of all calls the future has the same type.
    is_sent(me.enqueue("x"));
    is_sent(me.say(ada.incarnation(), None, "x", 1));
    is_sent(me.note(ada.incarnation(), None, "x"));
    is_sent(async move {
        let mut call = ada.finish(job(1));
        while (&mut call).await.is_err() {}
        ada.beat().await?;
        ada.leave().await
    });
}

#[test]
fn every_future_can_go_to_another_thread_and_does_nothing_before_it_is_awaited() {
    let line = Line::new(&None);
    let mut s = Stage::begin(&line);
    let write = now(s.ada.write(job(1), &s.page, "x")).unwrap();
    let sent = line.world().sent;
    makes_all_futures(&Gang::new(line.clone()), &mut s.me, s.ada, &write);
    assert_eq!(line.world().sent, sent);
}

#[test]
fn g5_what_a_call_shows_has_no_text_in_it() {
    let line = Line::new(&badly(Silence::Failed, Part::Half, false));
    let mut s = Stage::begin(&line);
    line.deliver(&put("src/a", Some("hush")));
    let page = now(s.ada.read("src/a")).unwrap();
    let (place, state) = (page.place(), Some((page.revision().unwrap(), 4)));
    let shown = format!("Page {{ place: {place:?}, state: {state:?} }}");
    assert_eq!(format!("{page:?}"), shown);
    let whys = [
        now(s.me.enqueue("hush\n")).unwrap_err(),
        now(talks(&mut s.me, &ada(), "hush")).unwrap_err(),
        now(writes(&mut s.ada, job(1), &page, "hush")).unwrap_err(),
        now(writes(&mut s.ada, job(1), &page, "hush")).unwrap_err(),
    ];
    let mut shown = format!("{page:?} {whys:?} {:?}", s.me.enqueue("hush"));
    shown += &format!("{:?}", s.ada.write(job(1), &page, "hush"));
    shown += &format!("{:?}", now(s.me.say(&ada(), None, "hush", 3)));
    shown += &format!("{:?}", s.me.note(&ada(), None, "hush"));
    shown += &format!(
        "{:?} {:?} {}",
        s.me,
        s.ada,
        whys.map(|why| why.to_string()).concat()
    );
    // Nor what the line would say, nor where any of it comes from.
    line.deliver(&put("docs/a", Some("files")));
    now(s.ada.read("docs/a")).unwrap();
    let (lost, missed) = (CallError::Lost(Lost), Missed::Lost(Lost));
    shown += &format!(
        "{:?} {:?} {:?} {lost:?} {lost} {missed:?}",
        Gang::new(line),
        s.me,
        s.ada
    );
    assert_eq!(lost.source().unwrap().to_string(), PASSWORD);
    // Why nobody answers is closed in the history too.
    for why in [
        Silence::NotSent,
        Silence::Failed,
        Silence::Unusable,
        Silence::Late,
    ] {
        for spent in [None, Some(Units::new(7))] {
            let silent = CallError::<Lost>::Unanswered { why, spent };
            let shown = format!("{silent:?}, {silent}");
            assert_eq!(shown, "Unanswered { .. }, there is no answer");
        }
    }
    for hidden in ["hush", "web", "files"] {
        assert!(!shown.contains(hidden), "{shown}");
    }
}

#[test]
fn an_error_says_which_one_it_is_and_what_is_behind_it() {
    let (text, scope) = (TextError::Blank, ScopePath::new("").unwrap_err());
    let (refusal, unheard) = (Refusal::Busy, Unheard::Unknown { run: ada() });
    let gap = Gap::new();
    let behind: [(CallError<Lost>, &str, String); 5] = [
        (text.into(), "Text", format!("{text}|{text:?}")),
        (scope.clone().into(), "Scope", format!("{scope}|{scope:?}")),
        (
            CallError::Refused(refusal.clone()),
            "Refused",
            format!("{refusal}|{refusal:?}"),
        ),
        (
            CallError::Unheard(unheard.clone()),
            "Unheard",
            format!("{unheard}|{unheard:?}"),
        ),
        (CallError::Gap(Gap::new()), "Gap", format!("{gap}|{gap:?}")),
    ];
    for (error, name, inner) in behind {
        let (says, shows) = inner.split_once('|').unwrap();
        assert_eq!(error.to_string(), says);
        assert_eq!(format!("{error:?}"), format!("{name}({shows})"));
    }
    let barrier = barrier(1, 4);
    let own: [(CallError<Lost>, &str, &str); 7] = [
        (
            CallError::OtherGang,
            "OtherGang",
            "the page is of another gang",
        ),
        (
            CallError::Elsewhere,
            "Elsewhere",
            "this is under way in another gang",
        ),
        (
            CallError::OutOfKeys,
            "OutOfKeys",
            "there is no key left to ask under, so begin again",
        ),
        (
            CallError::Untouched,
            "Untouched",
            "nothing was written, so read the file again before the next try",
        ),
        (
            CallError::MaybeWritten { barrier },
            &format!("MaybeWritten {{ barrier: {barrier:?} }}"),
            "the file may be half written, and E1:B4 shuts it until the operator has looked",
        ),
        (
            CallError::WrongReply,
            "WrongReply",
            "the engine replied to something else",
        ),
        (
            CallError::Lost(Lost),
            "Lost(..)",
            "the connection gave up, and nobody knows what came of it",
        ),
    ];
    for (error, shows, says) in own {
        assert_eq!(
            (format!("{error:?}"), error.to_string()),
            (shows.into(), says.into())
        );
    }

    // What an engine gives says the same, and shows as little.
    let lost = Missed::Lost(Lost);
    let missed = Missed::from(unheard.clone());
    for (missed, error) in [
        (lost.clone(), CallError::Lost(Lost)),
        (missed.clone(), CallError::Unheard(unheard.clone())),
    ] {
        assert_eq!(format!("{missed:?}"), format!("{error:?}"));
        assert_eq!(CallError::from(missed), error);
    }
    // Whoever wraps a connection has another reason, and the same no.
    assert_eq!(lost.map_lost(|Lost| PASSWORD), Missed::Lost(PASSWORD));
    let same = missed.map_lost(|Lost| unreachable!("nothing was lost"));
    assert_eq!(same, Missed::<&str>::Unheard(unheard));

    let line = Line::new(&None);
    let mut s = Stage::begin(&line);
    let (me, run) = (Author::Operator { epoch: at(1) }, ada());
    assert_eq!(format!("{:?}", Gang::new(line.clone())), "Gang { .. }");
    assert_eq!(
        format!("{:?}", s.me),
        format!("Operator {{ by: {me:?}, .. }}")
    );
    assert_eq!(
        format!("{:?}", s.ada),
        format!("Agent {{ run: {run:?}, .. }}")
    );
    let call = s.me.enqueue("three");
    let ask = call.id();
    let shows = format!("Call {{ ask: {ask:?}, .. }}");
    assert_eq!(format!("{call:?}"), shows);
    let turn = now(s.me.say(&ada(), None, "go", 3)).unwrap();
    let ask = turn.id();
    let shows = format!("UnderWay {{ ask: {ask:?}, .. }}");
    assert_eq!(format!("{turn:?}"), shows);
}

/// Only after these can nobody get it twice who asks anew.
#[test]
fn g23_nothing_was_done_only_where_the_engine_says_so_or_was_not_asked() {
    let (scope, barrier) = (ScopePath::new("").unwrap_err(), barrier(1, 4));
    let mut nos: Vec<(CallError<Lost>, bool)> = vec![
        (TextError::Blank.into(), true),
        (scope.into(), true),
        (CallError::OtherGang, true),
        (CallError::OutOfKeys, true),
        (CallError::Untouched, true),
        (CallError::Elsewhere, false),
        (CallError::MaybeWritten { barrier }, false),
        (CallError::Gap(Gap::new()), false),
        (CallError::WrongReply, false),
        (CallError::Lost(Lost), false),
    ];
    nos.extend(
        refusals()
            .into_iter()
            .map(|why| (CallError::Refused(why), true)),
    );
    nos.extend(
        unheards()
            .into_iter()
            .map(|why| (CallError::Unheard(why), false)),
    );
    // Also when it was not sent. The engine had taken it on, and has told an end.
    for why in [
        Silence::NotSent,
        Silence::Failed,
        Silence::Unusable,
        Silence::Late,
    ] {
        let spent = Some(Units::new(0));
        nos.push((CallError::Unanswered { why, spent }, false));
    }
    for (why, expected) in nos {
        assert_eq!(why.nothing_was_done(), expected, "{why:?}");
    }
}

/// The engine has done it, and says something else instead. As soon as it says how it is, the same call gives that.
#[test]
fn g22_a_call_asks_under_its_own_key_again_whatever_it_has_heard() {
    let refused = refusals().into_iter().map(|why| Lies {
        refusal: Some(why),
        ..Lies::default()
    });
    let unheard = unheards().into_iter().map(|why| Lies {
        unheard: Some(why),
        ..Lies::default()
    });
    let wrong = Lies {
        done: Some(Done::Claimed),
        ..Lies::default()
    };
    for lies in refused.chain(unheard).chain([wrong]) {
        let line = Line::new(&None);
        let mut s = Stage::begin(&line);
        let mut call = s.me.enqueue("three");
        let ask = call.id().cloned();
        line.world().lies = lies.clone();
        for _ in 0..2 {
            assert!(now(&mut call).is_err(), "{lies:?}");
        }
        line.world().lies = Lies::default();
        assert_eq!(now(&mut call), Ok(job(3)), "{lies:?}");
        assert_eq!((call.id(), line.toy().tasks.len()), (ask.as_ref(), 3));
    }
}

/// Another program has gone on, so to ask under the old key again would give nothing.
#[test]
fn g22_what_is_under_way_is_not_asked_for_again() {
    let line = Line::new(&None);
    let mut s = Stage::begin(&line);
    let turn = now(s.me.say(&ada(), None, "go", 3)).unwrap();
    assert!(poll_for(5, s.me.wait(&turn)).is_none());
    let mut other = now(Gang::new(line.clone()).operator()).unwrap();
    now(other.enqueue("three")).unwrap();
    // The wait is dropped once more, lost, unheard, and a wrong reply.
    assert!(poll_for(5, s.me.wait(&turn)).is_none());
    line.world().ends = well();
    {
        let mut world = line.world();
        (world.turns, world.taken, world.troubles) = (vec![(3, 5)], 0, 1);
    }
    assert_eq!(now(s.me.wait(&turn)), Err(CallError::Lost(Lost)));
    line.world().lies.unheard = Some(Unheard::NotYours);
    let not_yours = Err(CallError::Unheard(Unheard::NotYours));
    assert_eq!(now(s.me.wait(&turn)), not_yours);
    line.world().lies = stands_at(revision(2, 1));
    assert_eq!(now(s.me.wait(&turn)), Err(CallError::WrongReply));
    line.world().lies = Lies::default();
    assert_eq!(s.trails(), [web(), web()]);
    for _ in 0..2 {
        assert_eq!(now(s.me.wait(&turn)).unwrap().0.as_str(), "done");
    }
}
