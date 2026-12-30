//! One method for each thing to ask of a gang, over any connection to its engine.

use alloc::{boxed::Box, string::String, sync::Arc, vec::Vec};
use core::{
    fmt,
    future::{Future, IntoFuture},
    pin::Pin,
};

use super::{
    AgentId, Answer, AskId, Author, Barrier, Change, Command, Contents, Done, Entry, GangEpoch,
    Gap, Incarnation, Key, Outcome, Prompt, Refusal, Revision, Silence, TaskEnd, TaskId, TaskTitle,
    TextError, Unheard, Units, WriteEnd,
};
use crate::{
    lineage::{Lineage, Parcel, Trail},
    scope::{MAX_LEASE_SCOPES, PathScope, ScopeError, ScopePath, ScopeSet},
};

/// A connection to the engine of a gang. Whoever has the sockets and the clock implements this, and everybody else uses
/// [`Gang`].
///
/// It is a handle: cheap to clone, and each clone is the same connection. What it returns is what the engine said, but
/// for [`Missed::Lost`], which says that nobody knows what the engine did.
///
/// It outlasts the line beneath it. When that breaks, this gives [`Missed::Lost`], and the next call goes over a new
/// line. An [`Operator`] or an [`Agent`] begins again over the handle that it has, and could not if that were dead.
///
/// It may send a message again until it hears, but only as it is, with the same [`AskId`]. The engine knows that one,
/// so nothing is done twice. It never asks for the same under another key.
///
/// Whoever waits for one of these may drop it at any time. What was sent may still arrive.
///
/// What a reply has told, the engine still knows after a crash, or it begins another history. Otherwise whoever was
/// told that something is under way would wait for its end for ever.
///
/// It gives each message the reply to that very message. Nothing behind it can tell, because what the engine says to
/// one claim looks like what it says to any other. So a [`Gang`] tells a refusal and an [`Unheard`] as they are.
///
/// Each of these can say no. [`Missed::Lost`] is no place for that, because whoever gets it tries again. If the no is
/// to whoever asks, because they are over or this line may not speak for them, it is an [`Unheard`], so a program looks
/// for it in one place. Who may speak as whom is for the engine to know, by the line that a message comes over, and
/// [`Unheard::NotYours`] says that this one may not. A [`Refusal`] is only about what they ask for.
///
/// Each of these that names a start as the one who asks lets it be heard, for as long as it lasts. So nobody has to
/// call [`beat`](Self::beat) meanwhile. But the engine has to notice when nobody waits any more, or a start that is
/// gone would never fall silent.
///
/// Nobody who is over reads or watches any more, also no operator of an earlier history. They hear
/// [`Unheard::Ended`] or [`Unheard::OtherHistory`], and nothing else is done for them. They can still
/// [`leave`](Self::leave), which is done then, and [`wait`](Self::wait), because all that it gives is what came of
/// something. And whoever [asks](Self::ask) again for what they had asked in time still hears what came of that.
///
/// A later version may have more of these. Each will have a default that says [`Refusal::Unsupported`], so that no
/// implementation breaks.
///
/// There is no `dyn Engine`, because its futures have no names. Whoever learns only at run time which connection it is
/// makes one type of two, with an enum that passes each call on. That goes for what a later version adds too, or the
/// default says [`Refusal::Unsupported`] for a connection that can do it.
///
/// ```
/// use std::{error::Error, sync::Arc};
/// use wolves::{gang::*, lineage::Parcel, scope::ScopePath};
///
/// #[derive(Clone)]
/// enum Either<A, B> {
///     Near(A),
///     Far(B),
/// }
///
/// type Why = Arc<dyn Error + Send + Sync>;
///
/// fn own<X: Error + Send + Sync + 'static>(missed: Missed<X>) -> Missed<Why> {
///     missed.map_lost(|why| Arc::new(why) as Why)
/// }
///
/// macro_rules! pass_on {
///     ($($name:ident($($with:ident: $of:ty),*) -> $gives:ty;)*) => {$(
///         async fn $name(&self, $($with: $of),*) -> Result<$gives, Missed<Why>> {
///             match self {
///                 Self::Near(line) => line.$name($($with),*).await.map_err(own),
///                 Self::Far(line) => line.$name($($with),*).await.map_err(own),
///             }
///         }
///     )*};
/// }
///
/// impl<A: Engine, B: Engine> Engine for Either<A, B> {
///     type Error = Why;
///     pass_on! {
///         now() -> Revision;
///         operator() -> (GangEpoch, Key);
///         join(agent: &AgentId) -> Result<Incarnation, Refusal>;
///         leave(run: &Incarnation) -> ();
///         beat(run: &Incarnation) -> ();
///         ask(ask: &AskId, command: &Command) -> Outcome;
///         wait(by: Option<&Author>, ask: &AskId) -> Entry;
///         watch(by: Option<&Author>, after: Revision) -> Result<Entry, Gap>;
///         read(by: &Author, place: &ScopePath) -> Result<Option<(Revision, Parcel<Contents>)>, Refusal>;
///     }
/// }
/// ```
pub trait Engine: Clone + Send + Sync {
    /// Why it gave up. Neither [`Missed`] nor [`CallError`] shows any of it, and the latter has it as its
    /// [source](core::error::Error::source).
    type Error: core::error::Error + Send + Sync + 'static;

    /// Where the history stands.
    fn now(&self) -> impl Future<Output = Result<Revision, Missed<Self::Error>>> + Send;

    /// The current life of the gang, and the key after which a program that begins to speak as its operator goes on.
    ///
    /// The 2^32 keys after that one, or as many as there are, are for this program alone, and it uses no other. So each
    /// time this gives one that is at least 2^32 above the last, or `u64::MAX`, after which there is none. If two
    /// programs had one key in common, both could ask for the same thing under it, and each would hear that it was
    /// done.
    fn operator(
        &self,
    ) -> impl Future<Output = Result<(GangEpoch, Key), Missed<Self::Error>>> + Send;

    /// Begins a start of the agent, which ends the one before. No other program ever gets this one.
    ///
    /// The name of the agent is no key, so the connection gives each call a key of its own, and says which history it
    /// is for: the one that it knows as the current one, and after an [`Unheard::OtherHistory`] the one that this
    /// names. To send it again, as it is, begins no other start.
    ///
    /// What comes after a later call of this connection for the same agent begins none, or it would end the start that
    /// somebody got from that one. That is [`Unheard::KeySpent`], with the keys of the connection. Nor does what is for
    /// a history that is over, and that is [`Unheard::OtherHistory`]. Neither is refused, because an earlier copy may
    /// have begun one.
    fn join(
        &self,
        agent: &AgentId,
    ) -> impl Future<Output = Result<Result<Incarnation, Refusal>, Missed<Self::Error>>> + Send;

    /// Ends the start. If it was over before, that is done too.
    fn leave(
        &self,
        run: &Incarnation,
    ) -> impl Future<Output = Result<(), Missed<Self::Error>>> + Send;

    /// Lets the start be heard, and nothing else.
    fn beat(
        &self,
        run: &Incarnation,
    ) -> impl Future<Output = Result<(), Missed<Self::Error>>> + Send;

    /// Asks for `command` as `ask`.
    ///
    /// Whoever asks this again gets what came of it the first time, for as long as the engine keeps that, also if they
    /// are over by then.
    fn ask(
        &self,
        ask: &AskId,
        command: &Command,
    ) -> impl Future<Output = Result<Outcome, Missed<Self::Error>>> + Send;

    /// Waits until `ask` is over, for `by` if it is one of the gang who waits, and gives the entry that ended it. For
    /// what was done or refused at once that is its [`Change::Asked`]. An ask outlasts the start that made it, so its
    /// end can be had when that is over.
    ///
    /// If the engine does not keep that any more, it is [`Unheard::KeySpent`], or [`Unheard::Ended`] if it keeps
    /// nothing of that start, or [`Unheard::OtherHistory`]. If nothing has come under that key, it is
    /// [`Unheard::Unused`] as long as something still can. After a higher key of that author, or when that start is
    /// over, nothing can, and it is [`Unheard::KeySpent`] or [`Unheard::Ended`] too.
    ///
    /// An agent that waits has read what the end tells: an answer, the reason that there is none, or the contents of a
    /// write that has landed. So before the engine replies, it keeps in mind that this agent has read that, as after a
    /// [`read`](Self::read). It keeps the lineage of that for as long as the end, or takes [`Lineage::TOP`].
    ///
    /// [`Unheard::NotYours`] is about whoever waits, and every other one about the ask.
    fn wait(
        &self,
        by: Option<&Author>,
        ask: &AskId,
    ) -> impl Future<Output = Result<Entry, Missed<Self::Error>>> + Send;

    /// Waits for the first entry after that point, for `by` if it is one of the gang who waits.
    ///
    /// This is how a start gets what is [noted](Command::Note) for it. The engine keeps in mind, over a restart too,
    /// which of those entries it has given to the very start that they are for. When that start then watches from such
    /// an entry or from later on, the engine enters that the note is [given](super::NoteEnd::Given). A point that lies
    /// ahead, or is of another history, says nothing of that. If the start is over first, the end is
    /// [unknown](super::NoteEnd::Unknown), also for a note that the start has jumped over. Else whoever waits for the
    /// end of a note would wait for ever.
    fn watch(
        &self,
        by: Option<&Author>,
        after: Revision,
    ) -> impl Future<Output = Result<Result<Entry, Gap>, Missed<Self::Error>>> + Send;

    /// Reads a file for `by`: its text, and the revision that stands for the state that has this text. That is one of
    /// the history that `by` is of. `None` if there is no file.
    ///
    /// A file has no lineage, so the engine keeps one for it, or a text that is written and read again would lose where
    /// it came from. Nobody else can tell if that is wrong. It is at least the lineage of the last [`Contents`] that
    /// landed there, joined with that of each write since that may have, and with that of whatever came from outside
    /// the gang since. The host knows that last one, and where nobody does it is [`Lineage::TOP`]. The engine keeps
    /// all this over a restart too, and in the next history.
    ///
    /// It also keeps in mind that this agent has read it: for all its later starts, over a restart, and in the next
    /// history. Whoever [begins again](Agent::rejoin) has not forgotten it, so whatever the agent answers later
    /// descends from it. If the engine has lost that, the answers have [`Lineage::TOP`].
    ///
    /// What nobody can read here is [`Refusal::Unsupported`], such as a folder, or a file that is too long or no text.
    /// What others may read and `by` may not is [`Refusal::NotYours`], because to begin again does not help them. That
    /// it cannot be read just now is [`Missed::Lost`].
    fn read(
        &self,
        by: &Author,
        place: &ScopePath,
    ) -> impl Future<Output = Result<Result<Found, Refusal>, Missed<Self::Error>>> + Send;
}

/// What [`Engine::read`] gives of a file, or `None` if there is none.
type Found = Option<(Revision, Parcel<Contents>)>;

/// Why an [`Engine`] gives nothing.
///
/// There is no third way, and whoever wraps a connection can act on each. A [`Refusal`] or a [`Gap`] is in what a
/// function gives, and only where there can be one.
///
/// With `?` an [`Unheard`] becomes this, and this becomes a [`CallError`].
#[derive(Clone, Eq, PartialEq)]
pub enum Missed<X> {
    /// The connection gave up, and nobody knows what the engine did. `Debug` does not show why, as with
    /// [`CallError::Lost`].
    Lost(X),
    /// The engine did not take the message up. An earlier copy may have been carried out.
    Unheard(Unheard),
}

impl<X> Missed<X> {
    /// Changes what is in [`Self::Lost`], for whoever wraps a connection and has an error of their own. An [`Unheard`]
    /// stays as it is.
    #[must_use]
    pub fn map_lost<Y>(self, change: impl FnOnce(X) -> Y) -> Missed<Y> {
        match self {
            Self::Lost(why) => Missed::Lost(change(why)),
            Self::Unheard(why) => Missed::Unheard(why),
        }
    }
}

impl<X> From<Unheard> for Missed<X> {
    fn from(why: Unheard) -> Self {
        Self::Unheard(why)
    }
}

impl<X> fmt::Debug for Missed<X> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Lost(_) => f.write_str("Lost(..)"),
            Self::Unheard(why) => f.debug_tuple("Unheard").field(why).finish(),
        }
    }
}

/// A gang of agents, over a connection to its engine. This is where people and programs begin.
///
/// ```
/// use wolves::gang::{CallError, Engine, Gang};
///
/// async fn fix<E: Engine>(gang: &Gang<E>) -> Result<(), CallError<E::Error>> {
///     let mut me = gang.operator().await?;
///     let task = me.enqueue("Fix the build").await?;
///
///     let mut ada = gang.join("ada").await?;
///     ada.claim(task, ["src"]).await?;
///     let page = ada.read("src/lib.rs").await?;
///     let write = ada.write(task, &page, "fn main() {}").await?;
///     let page = ada.wait(&write).await?;
///     assert_eq!(page.text(), Some("fn main() {}"));
///     ada.finish(task).await
/// }
/// ```
///
/// What an awaited call gives, the engine has decided, and the call waits for nothing more. What is not over by then
/// comes as [`UnderWay`], and whoever has that waits for its end when they want it. A [note](Operator::note) gives only
/// its name.
///
/// Keys and lineages take care of themselves. What somebody writes goes out with the lineage of all that they have read
/// here by then, and what they read raises that lineage before they get it.
///
/// `Debug` shows nothing of the connection, and of an [`Operator`] or an [`Agent`] only who it is.
#[derive(Clone)]
pub struct Gang<E> {
    engine: E,
    id: Id,
}

impl<E> fmt::Debug for Gang<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Gang").finish_non_exhaustive()
    }
}

/// Tells one [`Gang`] from another, whatever their engines say.
#[derive(Clone)]
struct Id(Arc<()>);

impl PartialEq for Id {
    fn eq(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }
}

impl Eq for Id {}

impl<E: Engine> Gang<E> {
    /// Steers the gang behind that connection. Whoever needs this in several places clones it, because a [`Page`] of
    /// one is no page for another.
    pub fn new(engine: E) -> Self {
        let id = Id(Arc::new(()));
        Self { engine, id }
    }

    /// Speaks as the operator. One program does at a time, and the last one is heard: once it has asked for something,
    /// whatever the one before asks for next is [`Unheard::KeySpent`].
    ///
    /// This one has read nothing yet. A program that was the operator before goes on with [`Operator::resume`].
    pub async fn operator(&self) -> Result<Operator<E>, CallError<E::Error>> {
        let (by, keys) = self.begin_operator().await?;
        Ok(Operator(Speaker::new(self, by, keys)))
    }

    /// Begins a start of the agent, and speaks for it. The start before is over, and all it held is free.
    ///
    /// This one has read nothing yet. A program that spoke for the start before goes on with [`Agent::rejoin`]. If
    /// another takes over and goes on with the same conversation, it brings what was read there. So a program keeps the
    /// lineage of its [trail](Agent::trail), and the next one opens a parcel of that with nothing in it:
    ///
    /// ```
    /// use wolves::gang::{Agent, CallError, Engine, Gang};
    /// use wolves::lineage::{Lineage, Parcel};
    ///
    /// async fn take_over<E: Engine>(
    ///     gang: &Gang<E>,
    ///     had_read: Lineage,
    /// ) -> Result<Agent<E>, CallError<E::Error>> {
    ///     let mut ada = gang.join("ada").await?;
    ///     ada.open(Parcel::new(had_read, ()));
    ///     Ok(ada)
    /// }
    /// ```
    ///
    /// If this is dropped, lost, unheard, or a wrong reply, a start may have begun that nobody speaks for. To join
    /// again ends it.
    pub async fn join(&self, agent: &str) -> Result<Agent<E>, CallError<E::Error>> {
        let run = self.begin_start(&AgentId::new(agent)?).await?;
        let speaker = Speaker::new(self, Author::Agent(run.clone()), Keys::after(Key::new(0)));
        Ok(Agent { run, speaker })
    }

    async fn begin_operator(&self) -> Result<(Author, Keys), CallError<E::Error>> {
        let (epoch, last) = self.engine.operator().await?;
        Ok((Author::Operator { epoch }, Keys::after(last)))
    }

    async fn begin_start(&self, agent: &AgentId) -> Result<Incarnation, CallError<E::Error>> {
        let run = self.engine.join(agent).await?;
        let run = run.map_err(CallError::Refused)?;
        let is_theirs = run.agent() == agent;
        is_theirs.then_some(run).ok_or(CallError::WrongReply)
    }

    /// Returns where the history stands, for whoever wants to [watch](Self::watch) from now on.
    pub async fn now(&self) -> Result<Revision, CallError<E::Error>> {
        Ok(self.engine.now().await?)
    }

    /// Waits for the first entry after that point. Whoever goes on from its [`at`](Entry::at) misses none.
    ///
    /// Its texts are closed, because it can be about anybody.
    ///
    /// This is for whoever is not in the gang. An agent that waits for work [watches](Agent::watch) as itself, or it
    /// falls silent.
    pub async fn watch(&self, after: Revision) -> Result<Entry, CallError<E::Error>> {
        next_after(&self.engine, None, after).await
    }

    /// Waits until that ask is over, and gives the entry that ended it, as [`Engine::wait`] does. Its texts are closed.
    ///
    /// This too is for whoever is not in the gang, such as a window that shows one turn. It needs no [`Operator`] or
    /// [`Agent`], so it is also for whoever waits for several at once, as [`UnderWay`] says.
    pub async fn wait(&self, ask: &AskId) -> Result<Entry, CallError<E::Error>> {
        end_of(&self.engine, None, ask).await
    }
}

/// The keys that are for one [`Operator`] or [`Agent`] alone.
struct Keys {
    /// The last one that was used.
    last: u64,
    /// The last one that there is.
    end: u64,
}

impl Keys {
    const fn after(last: Key) -> Self {
        let last = last.get();
        let end = last.saturating_add(1 << 32);
        Self { last, end }
    }

    fn next(&mut self) -> Option<Key> {
        self.last = (self.last < self.end).then(|| self.last + 1)?;
        Some(Key::new(self.last))
    }
}

/// Whoever asks, with all that no caller has to think of.
struct Speaker<E> {
    gang: Gang<E>,
    by: Author,
    keys: Keys,
    trail: Trail,
}

impl<E: Engine> Speaker<E> {
    fn new(gang: &Gang<E>, by: Author, keys: Keys) -> Self {
        Self {
            gang: gang.clone(),
            by,
            keys,
            trail: Trail::new(Lineage::PRISTINE),
        }
    }

    /// Closes what it says with the lineage of all that it has read.
    fn close<T>(&self, text: Result<T, TextError>) -> Result<Parcel<T>, Unsaid> {
        let text = text.map_err(Unsaid::Text)?;
        Ok(Parcel::new(self.trail.current().clone(), text))
    }

    fn call<T>(&mut self, said: Result<(Command, Give<T>), Unsaid>) -> Call<'_, E, T> {
        let said = said.and_then(|(command, give)| {
            let key = self.keys.next().ok_or(Unsaid::OutOfKeys)?;
            let by = self.by.clone();
            Ok(Said {
                ask: AskId { by, key },
                command,
                give,
            })
        });
        Call { by: self, said }
    }

    /// Asks for what is over at once, with nothing to tell.
    fn order(&mut self, command: Result<Command, Unsaid>) -> Call<'_, E, ()> {
        self.call(command.map(|command| (command, Box::new(|_: &_, _| Some(())) as Give<_>)))
    }

    /// Asks for what is only under way then. `read` reads its end.
    fn begin<T: 'static>(
        &mut self,
        said: Result<(Command, Read<T>), Unsaid>,
    ) -> Call<'_, E, UnderWay<T>> {
        let gang = self.gang.id.clone();
        self.call(said.map(|(command, read)| {
            let under_way = move |ask: &AskId, _| {
                let (gang, ask, read) = (gang.clone(), ask.clone(), read.clone());
                Some(UnderWay { gang, ask, read })
            };
            (command, Box::new(under_way) as Give<_>)
        }))
    }

    async fn wait<T>(&mut self, it: &UnderWay<T>) -> Result<T, CallError<E::Error>> {
        if it.gang != self.gang.id {
            return Err(CallError::Elsewhere);
        }
        let entry = end_of(&self.gang.engine, Some(&self.by), &it.ask).await?;
        Ok((it.read)(entry, &mut self.trail)?)
    }

    fn finish(&mut self, task: TaskId, how: TaskEnd) -> Call<'_, E, ()> {
        self.order(Ok(Command::Finish { task, how }))
    }

    fn claim<'p>(
        &mut self,
        run: &Incarnation,
        task: TaskId,
        places: impl IntoIterator<Item = &'p str>,
    ) -> Call<'_, E, ()> {
        // One more than there can be is enough to see that there are too many.
        let places = places.into_iter().take(MAX_LEASE_SCOPES + 1);
        let scopes: Result<Vec<_>, _> = places.map(PathScope::parse).collect();
        let run = run.clone();
        let command = scopes
            .and_then(ScopeSet::new)
            .map(|scopes| Command::Claim { run, task, scopes })
            .map_err(Unsaid::Scope);
        self.order(command)
    }

    fn say(
        &mut self,
        to: &Incarnation,
        task: Option<TaskId>,
        prompt: &str,
        most: Units,
    ) -> Call<'_, E, UnderWay<Turn>> {
        let to = to.clone();
        let command = self.close(Prompt::new(prompt)).map(|prompt| Command::Say {
            to,
            task,
            prompt,
            most,
        });
        self.begin(command.map(|command| (command, Arc::new(answered) as Read<_>)))
    }

    async fn read(&mut self, place: &str) -> Result<Page, CallError<E::Error>> {
        let place = ScopePath::new(place)?;
        let found = self.gang.engine.read(&self.by, &place).await?;
        let found = found.map_err(CallError::Refused)?;
        let is_theirs = |(at, _): &(Revision, _)| at.epoch() == self.by.epoch();
        if !found.as_ref().is_none_or(is_theirs) {
            return Err(CallError::WrongReply);
        }
        let state = found.map(|(at, contents)| {
            let text = text_of(contents.open(&mut self.trail));
            text.map(|text| (at, text)).ok_or(CallError::WrongReply)
        });
        let (gang, state) = (self.gang.id.clone(), state.transpose()?);
        Ok(Page { gang, place, state })
    }
}

/// The histories of whatever a command names.
fn named_by(command: &Command) -> impl Iterator<Item = GangEpoch> {
    let named = match command {
        Command::Enqueue { .. } => [None, None],
        Command::Claim { run, task, .. } => [Some(run.epoch()), Some(task.epoch())],
        Command::Say { to, task, .. } | Command::Note { to, task, .. } => {
            [Some(to.epoch()), task.map(|task| task.epoch())]
        }
        Command::Write { task, seen, .. } => [Some(task.epoch()), seen.map(|at| at.epoch())],
        Command::Finish { task, .. } => [Some(task.epoch()), None],
        Command::Clear { barrier } => [Some(barrier.epoch()), None],
        Command::Dismiss { run } => [Some(run.epoch()), None],
    };
    named.into_iter().flatten()
}

/// Whether this can have been done in the history `here`: it is something that the command can come to, and nothing is
/// done with what is of another history.
fn can_be_done(here: GangEpoch, command: &Command, done: &Done) -> bool {
    let is_its_own = match (command, done) {
        (Command::Enqueue { .. }, Done::Enqueued { task }) => task.epoch() == here,
        (Command::Claim { .. }, Done::Claimed)
        | (Command::Say { .. } | Command::Write { .. } | Command::Note { .. }, Done::UnderWay)
        | (Command::Finish { .. }, Done::Finished)
        | (Command::Clear { .. }, Done::Cleared)
        | (Command::Dismiss { .. }, Done::Dismissed) => true,
        _ => false,
    };
    is_its_own && named_by(command).all(|epoch| epoch == here)
}

/// Whether this can have been refused in the history `here`: the refusal names nothing but what is of that one, or of
/// one that the command names.
fn can_be_refused(here: GangEpoch, command: &Command, why: &Refusal) -> bool {
    let is_known = |epoch| epoch == here || named_by(command).any(|named| named == epoch);
    match why {
        Refusal::Ended { run } => is_known(run.epoch()),
        Refusal::OtherHistory { asked, now } => *now == here && asked != now && is_known(*asked),
        Refusal::NotLeased { task }
        | Refusal::Held { task }
        | Refusal::NotNow { task }
        | Refusal::Finished { task } => is_known(task.epoch()),
        Refusal::Quarantined { barrier } => is_known(barrier.epoch()),
        Refusal::Busy
        | Refusal::Changed
        | Refusal::NotYours
        | Refusal::Unknown
        | Refusal::Full
        | Refusal::Spent
        | Refusal::Unsupported => true,
    }
}

/// Whether the entry agrees with itself: every name in it is of its history, or of one that a refused command names.
/// All else is for the engine to see to.
fn can_be(entry: &Entry) -> bool {
    let is_here = |epoch| epoch == entry.at.epoch();
    let agrees = match &entry.change {
        Change::Joined { run } | Change::Left { run } | Change::Silent { run } => {
            is_here(run.epoch())
        }
        Change::Asked {
            ask,
            command,
            outcome,
        } => {
            let agrees = match outcome {
                Ok(done) => can_be_done(ask.by.epoch(), command, done),
                Err(why) => can_be_refused(ask.by.epoch(), command, why),
            };
            agrees && is_here(ask.by.epoch())
        }
        Change::Answered { ask, .. }
        | Change::Unanswered { ask, .. }
        | Change::Noted { ask, .. } => is_here(ask.by.epoch()),
        Change::Written { ask, how } => {
            let agrees = match how {
                WriteEnd::Unknown { barrier } => is_here(barrier.epoch()),
                WriteEnd::Landed | WriteEnd::Untouched => true,
            };
            agrees && is_here(ask.by.epoch())
        }
        Change::Found { .. } => true,
    };
    agrees && entry.at.count() > 0
}

async fn end_of<E: Engine>(
    engine: &E,
    by: Option<&Author>,
    ask: &AskId,
) -> Result<Entry, CallError<E::Error>> {
    let entry = engine.wait(by, ask).await?;
    let ended = match &entry.change {
        Change::Asked { ask, outcome, .. } => (*outcome != Ok(Done::UnderWay)).then_some(ask),
        Change::Answered { ask, .. }
        | Change::Unanswered { ask, .. }
        | Change::Written { ask, .. }
        | Change::Noted { ask, .. } => Some(ask),
        _ => None,
    };
    let is_its_end = ended == Some(ask) && can_be(&entry);
    is_its_end.then_some(entry).ok_or(CallError::WrongReply)
}

async fn next_after<E: Engine>(
    engine: &E,
    by: Option<&Author>,
    after: Revision,
) -> Result<Entry, CallError<E::Error>> {
    let entry = engine.watch(by, after).await?;
    let entry = entry.map_err(CallError::Gap)?;
    // A history has no holes.
    let next = after.count().checked_add(1);
    let next = next.map(|count| Revision::new(after.epoch(), count));
    let is_next = next == Some(entry.at) && can_be(&entry);
    // Whoever is over watches no more, so this is no reply to them.
    let is_theirs = by.is_none_or(|by| by.epoch() == entry.at.epoch());
    (is_next && is_theirs)
        .then_some(entry)
        .ok_or(CallError::WrongReply)
}

/// So far all contents are text. What is not would come from an engine that says more than this program knows.
fn text_of(contents: Contents) -> Option<String> {
    String::from_utf8(contents.into_bytes()).ok()
}

/// Defines what the operator and an agent have in common.
macro_rules! speaks {
    ($name:ident, $speaker:tt) => {
        impl<E: Engine> $name<E> {
            /// Reads a file. It is open then, so all that this one says from now on descends from it too.
            pub async fn read(&mut self, place: &str) -> Result<Page, CallError<E::Error>> {
                self.$speaker.read(place).await
            }

            /// Ends the task as completed.
            pub fn finish(&mut self, task: TaskId) -> Call<'_, E, ()> {
                self.$speaker.finish(task, TaskEnd::Completed)
            }

            /// Ends the task as failed.
            pub fn fail(&mut self, task: TaskId) -> Call<'_, E, ()> {
                self.$speaker.finish(task, TaskEnd::Failed)
            }

            /// Waits until that is over, and gives what came of it. A text in that is open then, so all that this one
            /// says from now on descends from it too.
            ///
            /// This asks for nothing. Whoever stops waiting, or has lost the connection, waits for the same again, and
            /// it gives the same for as long as the engine keeps that. After that it is [`CallError::Unheard`].
            ///
            /// It does not matter who of this [`Gang`] has asked for it. What is under way in another one is
            /// [`CallError::Elsewhere`].
            ///
            /// [`Unheard::NotYours`] is about this one, as from every call. Any other [`Unheard`] here is about that
            /// ask and whoever made it. If that was another, or an earlier start of this one, it does not say that
            /// this one is over.
            pub async fn wait<T>(&mut self, it: &UnderWay<T>) -> Result<T, CallError<E::Error>> {
                self.$speaker.wait(it).await
            }

            /// Waits for the first entry after that point, as [`Gang::watch`] does, but as this one.
            ///
            /// This one can ask for other things meanwhile. So an agent waits for work. This passes over all else, also
            /// over what is [noted](Operator::note) for it, so whoever wants both looks for both in one loop:
            ///
            /// ```
            /// use wolves::gang::{Agent, CallError, Change, Done, Engine, Revision, TaskId};
            ///
            /// async fn next_task<E: Engine>(
            ///     ada: &Agent<E>,
            ///     from: &mut Revision,
            /// ) -> Result<TaskId, CallError<E::Error>> {
            ///     loop {
            ///         let entry = ada.watch(*from).await?;
            ///         *from = entry.at;
            ///         if let Change::Asked { outcome: Ok(Done::Enqueued { task }), .. } = entry.change {
            ///             return Ok(task);
            ///         }
            ///     }
            /// }
            /// ```
            pub fn watch(
                &self,
                after: Revision,
            ) -> impl Future<Output = Result<Entry, CallError<E::Error>>> + Send + use<E> {
                let engine = self.$speaker.gang.engine.clone();
                let by = self.$speaker.by.clone();
                async move { next_after(&engine, Some(&by), after).await }
            }

            /// Opens a parcel, and takes on its lineage.
            ///
            /// The engine does not hear of this. So what this one says by any other way than these calls, such as an
            /// answer, needs the lineage of its [trail](Self::trail).
            pub fn open<T>(&mut self, parcel: Parcel<T>) -> T {
                parcel.open(&mut self.$speaker.trail)
            }

            /// Returns the lineage of all that this one has read so far.
            pub const fn trail(&self) -> &Trail {
                &self.$speaker.trail
            }
        }
    };
}

/// Speaks as the operator of a [`Gang`].
pub struct Operator<E>(Speaker<E>);

impl<E> fmt::Debug for Operator<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut shown = f.debug_struct("Operator");
        shown.field("by", &self.0.by).finish_non_exhaustive()
    }
}

speaks!(Operator, 0);

impl<E: Engine> Operator<E> {
    /// Begins to speak as the operator again: after another program has, in a history that has begun anew, or over a
    /// new line that may [not speak](Unheard::NotYours) for this one yet. What this one has read, it has still read.
    ///
    /// Two programs that both do this whenever the other has been heard go on like that for ever, as with
    /// [`Agent::rejoin`].
    pub async fn resume(&mut self) -> Result<(), CallError<E::Error>> {
        let (by, keys) = self.0.gang.begin_operator().await?;
        if (by.epoch(), keys.last) < (self.0.by.epoch(), self.0.keys.end) {
            return Err(CallError::WrongReply);
        }
        (self.0.by, self.0.keys) = (by, keys);
        Ok(())
    }

    /// Adds a task, which is free then, and returns its name.
    ///
    /// If this is lost, await the same [`Call`] again. A new one adds another task.
    ///
    /// The task is over when an entry tells of a [`Command::Finish`] of it that was done. Whoever waits for that
    /// [watches](Self::watch).
    pub fn enqueue(&mut self, title: &str) -> Call<'_, E, TaskId> {
        let title = self.0.close(TaskTitle::new(title));
        let enqueued = |_: &_, done| match done {
            Done::Enqueued { task } => Some(task),
            _ => None,
        };
        self.0
            .call(title.map(|title| (Command::Enqueue { title }, Box::new(enqueued) as Give<_>)))
    }

    /// Takes a free task for that start, with a lease on those places. See [`Agent::claim`].
    pub fn claim_for<'p>(
        &mut self,
        run: &Incarnation,
        task: TaskId,
        places: impl IntoIterator<Item = &'p str>,
    ) -> Call<'_, E, ()> {
        self.0.claim(run, task, places)
    }

    /// Says something to an agent. Whoever [waits](Self::wait) for that gets what it answers, and what that has cost,
    /// or `None` if nobody knows.
    ///
    /// ```
    /// use wolves::gang::{Agent, CallError, Engine, Operator};
    ///
    /// async fn talk<E: Engine>(
    ///     me: &mut Operator<E>,
    ///     ada: &Agent<E>,
    /// ) -> Result<(), CallError<E::Error>> {
    ///     // Where a reply can be lost, keep both and repeat them, as `Call` and `UnderWay` show.
    ///     let turn = me.say(ada.incarnation(), None, "What is wrong with the build?", 3).await?;
    ///     let (answer, spent) = me.wait(&turn).await?;
    ///     println!("{} for {spent:?}", answer.as_str());
    ///     Ok(())
    /// }
    /// ```
    ///
    /// The task is the one that this is for, and `None` if there is none. `most` is what it may cost, and that much of
    /// the budget is held until its end.
    ///
    /// If this is lost, await the same [`Call`] again. A new one says it twice, and costs twice.
    pub fn say(
        &mut self,
        to: &Incarnation,
        task: impl Into<Option<TaskId>>,
        prompt: &str,
        most: impl Into<Units>,
    ) -> Call<'_, E, UnderWay<(Answer, Option<Units>)>> {
        self.0.say(to, task.into(), prompt, most.into())
    }

    /// Has a start of an agent know something. Nobody answers, and it costs nothing. The task is as in [`Self::say`].
    ///
    /// The program finds it when it [watches](Agent::watch) as that start, from a point before it. So it asks where the
    /// history stands [now](Gang::now) before it joins, and begins to watch from there. Whoever begins later, or goes
    /// on after a [`Gap`], has jumped over all notes until then:
    ///
    /// ```
    /// use wolves::gang::{Agent, CallError, Change, Command, Engine, Prompt, Revision};
    ///
    /// async fn next_note<E: Engine>(
    ///     ada: &mut Agent<E>,
    ///     from: &mut Revision,
    /// ) -> Result<Prompt, CallError<E::Error>> {
    ///     loop {
    ///         let entry = ada.watch(*from).await?;
    ///         *from = entry.at;
    ///         if let Change::Asked { command: Command::Note { to, text, .. }, outcome: Ok(_), .. } = entry.change
    ///             && to == *ada.incarnation()
    ///         {
    ///             return Ok(ada.open(text));
    ///         }
    ///     }
    /// }
    /// ```
    ///
    /// This gives only the name, because hardly anybody has to know whether it got there. Whoever does
    /// [waits](Gang::wait) for that, and gets a [`Change::Noted`]. That can take until the start is over.
    ///
    /// If this is lost, await the same [`Call`] again. A new one notes it twice.
    pub fn note(
        &mut self,
        to: &Incarnation,
        task: impl Into<Option<TaskId>>,
        text: &str,
    ) -> Call<'_, E, AskId> {
        let (to, task) = (to.clone(), task.into());
        let text = self.0.close(Prompt::new(text));
        let its_name = |ask: &AskId, _| Some(ask.clone());
        self.0.call(text.map(|text| {
            let command = Command::Note { to, task, text };
            (command, Box::new(its_name) as Give<_>)
        }))
    }

    /// Ends a task that is not wanted any more, also one that nobody has taken.
    pub fn cancel(&mut self, task: TaskId) -> Call<'_, E, ()> {
        self.0.finish(task, TaskEnd::Cancelled)
    }

    /// Opens what the barrier shuts. Look at it before, and put right what is half done.
    pub fn clear(&mut self, barrier: Barrier) -> Call<'_, E, ()> {
        self.0.order(Ok(Command::Clear { barrier }))
    }

    /// Ends that start, and takes back all it holds.
    pub fn dismiss(&mut self, run: &Incarnation) -> Call<'_, E, ()> {
        let run = run.clone();
        self.0.order(Ok(Command::Dismiss { run }))
    }
}

/// Speaks for one start of an agent in a [`Gang`].
///
/// If a call says that the start is [over](Unheard::Ended), another has begun, or this one was silent for too long, was
/// dismissed, or has left. Nothing new that it asks is done any more. Its program stops, or
/// [joins again](Self::rejoin).
///
/// Its program also joins again if a new line may [not speak](Unheard::NotYours) for this start.
///
/// This one does not hear by itself what others say to the agent. If the agent acts on that by these calls, its program
/// finds the prompt in the history, and [opens](Self::open) it first. Else what the agent writes does not descend from
/// what it was told. The history has what was refused too, and what is said to others, and that is not for it:
///
/// ```
/// use wolves::gang::{Agent, CallError, Change, Command, Done, Engine, Prompt, Revision};
///
/// async fn next_prompt<E: Engine>(
///     ada: &mut Agent<E>,
///     from: &mut Revision,
/// ) -> Result<Prompt, CallError<E::Error>> {
///     loop {
///         let entry = ada.watch(*from).await?;
///         *from = entry.at;
///         let Change::Asked { command, outcome: Ok(Done::UnderWay), .. } = entry.change else { continue };
///         if let Command::Say { to, prompt, .. } = command
///             && to == *ada.incarnation()
///         {
///             return Ok(ada.open(prompt));
///         }
///     }
/// }
/// ```
pub struct Agent<E> {
    run: Incarnation,
    speaker: Speaker<E>,
}

impl<E> fmt::Debug for Agent<E> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut shown = f.debug_struct("Agent");
        shown.field("run", &self.run).finish_non_exhaustive()
    }
}

speaks!(Agent, speaker);

impl<E: Engine> Agent<E> {
    /// Returns the name of the start that this one speaks for. That of the [agent](Incarnation::agent) is in it.
    pub const fn incarnation(&self) -> &Incarnation {
        &self.run
    }

    /// Begins the next start of the same agent, and speaks for that. What this one has read, it has still read.
    ///
    /// If another program speaks for this agent too, each of the two would end the start of the other for ever. So
    /// whoever hears that they are [over](Unheard::Ended) looks first whether another start has begun since, which
    /// takes no start:
    ///
    /// ```
    /// use wolves::gang::{CallError, Change, Engine, Gang, Incarnation, Revision};
    ///
    /// /// `from` is where the history stood before `mine` began.
    /// async fn may_rejoin<E: Engine>(
    ///     gang: &Gang<E>,
    ///     mine: &Incarnation,
    ///     mut from: Revision,
    /// ) -> Result<bool, CallError<E::Error>> {
    ///     let now = gang.now().await?;
    ///     let mut was_silent = false;
    ///     while from < now {
    ///         let entry = gang.watch(from).await?;
    ///         from = entry.at;
    ///         match entry.change {
    ///             Change::Joined { run } if run.agent() == mine.agent() && run > *mine => return Ok(false),
    ///             Change::Silent { run } => was_silent |= run == *mine,
    ///             _ => {}
    ///         }
    ///     }
    ///     Ok(was_silent)
    /// }
    /// ```
    ///
    /// So whoever finds a later start stops, and the two do not go on for ever. Whoever was
    /// [dismissed](Command::Dismiss) stops too, because the operator does not want them.
    ///
    /// That is all it does. Another start can still begin after the look and before this, and then this ends it, and all
    /// that it held is free. The engine cannot prevent that. Where it does harm, whoever starts the programs sees to it
    /// that only one speaks for an agent.
    ///
    /// If this is dropped, lost, unheard, or a wrong reply, a start may have begun that nobody speaks for. To do this
    /// again ends it.
    ///
    /// What was [`UnderWay`] still is, if the history is the same, and this one can wait for it. But a
    /// [`watch`](Self::watch) from before was for the old start, and does not keep the new one alive.
    pub async fn rejoin(&mut self) -> Result<(), CallError<E::Error>> {
        let run = self.speaker.gang.begin_start(self.run.agent()).await?;
        if run <= self.run {
            return Err(CallError::WrongReply);
        }
        self.speaker.by = Author::Agent(run.clone());
        self.speaker.keys = Keys::after(Key::new(0));
        self.run = run;
        Ok(())
    }

    /// Takes a free task, with a lease on those places: it may write there, and nobody else. With no places it writes
    /// nothing.
    ///
    /// If somebody has the task, also this one, that is [`Refusal::NotNow`], and [`Refusal::Finished`] if it is over.
    /// [`Refusal::Held`] is about the places.
    pub fn claim<'p>(
        &mut self,
        task: TaskId,
        places: impl IntoIterator<Item = &'p str>,
    ) -> Call<'_, E, ()> {
        self.speaker.claim(&self.run, task, places)
    }

    /// Writes `text` over what `page` shows, or makes the file if it shows none. Whoever [waits](Self::wait) for that
    /// gets the page as it was when that landed, for the next write.
    ///
    /// If the file is not as the page shows it any more, nothing is written. If somebody changes the file without
    /// asking just before it is written, that holds only where the store compares as it writes, as with
    /// [`Command::Write::seen`].
    ///
    /// If this is lost, await the same [`Call`] again, and do not read the file before. The text may be there already,
    /// and whoever adds to what they have read would add it twice. If the wait is lost, wait for the same again.
    ///
    /// If this is [`Refusal::Changed`], or its end is [`CallError::Untouched`], read the file again, and write once
    /// more. If it is still as it was, the store did not take it:
    ///
    /// ```
    /// use wolves::gang::{Agent, CallError, Engine, Page, Refusal, TaskId};
    ///
    /// async fn put<E: Engine>(
    ///     ada: &mut Agent<E>,
    ///     task: TaskId,
    ///     page: &Page,
    ///     text: &str,
    /// ) -> Result<Page, CallError<E::Error>> {
    ///     // Where a reply can be lost, keep both and repeat them, as `Call` and `UnderWay` show.
    ///     let write = ada.write(task, page, text).await?;
    ///     ada.wait(&write).await
    /// }
    ///
    /// async fn note<E: Engine>(
    ///     ada: &mut Agent<E>,
    ///     task: TaskId,
    ///     line: &str,
    /// ) -> Result<(), CallError<E::Error>> {
    ///     let mut page = ada.read("notes.txt").await?;
    ///     loop {
    ///         let text = [page.text().unwrap_or_default(), line, "\n"].concat();
    ///         let why = match put(ada, task, &page, &text).await {
    ///             Err(why @ (CallError::Refused(Refusal::Changed) | CallError::Untouched)) => why,
    ///             done => return done.map(drop),
    ///         };
    ///         let now = ada.read("notes.txt").await?;
    ///         if now.revision() == page.revision() {
    ///             return Err(why);
    ///         }
    ///         page = now;
    ///     }
    /// }
    /// ```
    pub fn write(&mut self, task: TaskId, page: &Page, text: &str) -> Call<'_, E, UnderWay<Page>> {
        let is_here = page.gang == self.speaker.gang.id;
        let contents = is_here.then(|| self.speaker.close(Contents::new(text)));
        let contents = contents.unwrap_or(Err(Unsaid::OtherGang));
        self.speaker.begin(contents.map(|contents| {
            let read = landed(page, contents.clone());
            let command = Command::Write {
                task,
                place: page.place.clone(),
                seen: page.revision(),
                contents,
            };
            (command, read)
        }))
    }

    /// Says something to the agent itself. So its program has it take a turn, and [waits](Self::wait) for what it
    /// answers. The task, `most`, and what comes of it are as in [`Operator::say`].
    pub fn say(
        &mut self,
        task: impl Into<Option<TaskId>>,
        prompt: &str,
        most: impl Into<Units>,
    ) -> Call<'_, E, UnderWay<(Answer, Option<Units>)>> {
        self.speaker
            .say(&self.run, task.into(), prompt, most.into())
    }

    /// Lets the start be heard. Its program calls this often enough while it asks for nothing else. How long a start
    /// may be silent is for the engine to say.
    pub async fn beat(&self) -> Result<(), CallError<E::Error>> {
        Ok(self.speaker.gang.engine.beat(&self.run).await?)
    }

    /// Ends the start. All it holds is free.
    ///
    /// If this is dropped or lost, whoever wants to be sure does it again, and it ends no other start. Else that comes
    /// when the start has been silent for too long, and it is not silent while something still [watches](Self::watch)
    /// for it.
    pub async fn leave(&self) -> Result<(), CallError<E::Error>> {
        Ok(self.speaker.gang.engine.leave(&self.run).await?)
    }
}

/// A file as somebody has read it, or has written it. Of the text, `Debug` shows only how long it is.
///
/// Whoever got it has read its text, and nobody else has. So another one does not get the text from this, but
/// [reads](Agent::read) the file, or their trail does not know of it.
#[derive(Clone, Eq, PartialEq)]
pub struct Page {
    gang: Id,
    place: ScopePath,
    state: Option<(Revision, String)>,
}

impl Page {
    /// Returns which file it is.
    pub const fn place(&self) -> &ScopePath {
        &self.place
    }

    /// Returns which state of the file it shows, or `None` if there is no file. To see what has come since, watch from
    /// there.
    pub fn revision(&self) -> Option<Revision> {
        self.state.as_ref().map(|(at, _)| *at)
    }

    /// Returns what is in it, or `None` if there is no file.
    pub fn text(&self) -> Option<&str> {
        self.state.as_ref().map(|(_, text)| text.as_str())
    }
}

impl fmt::Debug for Page {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let state = self.state.as_ref().map(|(at, text)| (at, text.len()));
        f.debug_struct("Page")
            .field("place", &self.place)
            .field("state", &state)
            .finish()
    }
}

/// Something to ask. Nothing is asked before it is awaited. Then it waits until the engine has decided, and for nothing
/// more. What is not over by then comes as [`UnderWay`], or for a [note](Operator::note) as its name.
///
/// A [`CallError`] can say what the engine has decided. It can also say that there was nothing to send, or that nobody
/// knows what the engine did.
///
/// It stands for one ask, however often it is awaited. Whoever stops waiting, or has lost the connection, awaits the
/// same call again: it asks under the same key, and nothing is done twice. To await the call itself uses it up, so
/// whoever may have to do that awaits `&mut call`.
///
/// If its author is over by then, it still gives what came of it, for as long as the engine keeps that for whoever asks
/// again. After that it is [`CallError::Unheard`]. This says nothing about the first time, and to
/// [wait](Gang::wait) for its [name](Self::id) may still give the end.
///
/// ```
/// use wolves::gang::{Call, CallError, Engine};
///
/// async fn insist<E: Engine, T>(call: &mut Call<'_, E, T>) -> Result<T, CallError<E::Error>> {
///     loop {
///         match (&mut *call).await {
///             Err(CallError::Lost(_)) => {} // A program would pause here.
///             heard => return heard,
///         }
///     }
/// }
/// ```
///
/// Over a new line that may not speak for its author it is [`Unheard::NotYours`] each time, and it may have been done.
/// So keep its name, drop it, and begin again with [`Operator::resume`] or [`Agent::rejoin`]. Then look what came of
/// that name, as [`Unheard`] says, before you ask for the same anew.
///
/// To drop it takes nothing back. What was sent can still be taken up, until the engine has decided a later ask of the
/// same author, or that author is over. What has been taken up goes on also after that: a write that is under way can
/// still land. Whoever has to know keeps the [name](Self::id) and [waits](Gang::wait) for that.
///
/// To make the same call anew asks for it a second time. [`CallError::nothing_was_done`] says when that is no harm.
///
/// As long as there is one, its author asks for nothing else, because the engine takes up what they ask in the order of
/// their keys:
///
/// ```compile_fail,E0499
/// # use wolves::gang::{Engine, Operator};
/// async fn both<E: Engine>(me: &mut Operator<E>) {
///     let first = me.enqueue("Fix the build");
///     let second = me.enqueue("Fix the tests");
///     let _ = (second.await, first.await);
/// }
/// ```
#[must_use = "nothing is asked before it is awaited"]
pub struct Call<'a, E: Engine, T> {
    by: &'a mut Speaker<E>,
    said: Result<Said<T>, Unsaid>,
}

/// What a call asks, and by which name.
struct Said<T> {
    ask: AskId,
    command: Command,
    give: Give<T>,
}

/// Makes what a call gives of what the engine has done. That is something that the command can come to.
type Give<T> = Box<dyn Fn(&AskId, Done) -> Option<T> + Send + Sync>;

/// Why there is nothing to ask.
enum Unsaid {
    Text(TextError),
    Scope(ScopeError),
    OtherGang,
    OutOfKeys,
}

type Heard<T, E> = Result<T, CallError<<E as Engine>::Error>>;

impl<E: Engine, T> Call<'_, E, T> {
    /// Returns the name of what it asks, by which anybody can [wait](Gang::wait) for its end at the same engine. `None`
    /// if there is nothing to ask, and to await it says why.
    pub fn id(&self) -> Option<&AskId> {
        self.said.as_ref().ok().map(|said| &said.ask)
    }

    async fn hear(&self) -> Heard<T, E> {
        let Said { ask, command, give } = match &self.said {
            Ok(said) => said,
            Err(Unsaid::Text(why)) => return Err((*why).into()),
            Err(Unsaid::Scope(why)) => return Err(why.clone().into()),
            Err(Unsaid::OtherGang) => return Err(CallError::OtherGang),
            Err(Unsaid::OutOfKeys) => return Err(CallError::OutOfKeys),
        };
        let outcome = self.by.gang.engine.ask(ask, command).await?;
        let done = outcome.map_err(CallError::Refused)?;
        let is_its_own = can_be_done(ask.by.epoch(), command, &done);
        let given = is_its_own.then(|| give(ask, done)).flatten();
        given.ok_or(CallError::WrongReply)
    }
}

impl<E: Engine, T> fmt::Debug for Call<'_, E, T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Call")
            .field("ask", &self.id())
            .finish_non_exhaustive()
    }
}

/// What waits for a [`Call`].
type Hearing<'a, E, T> = Pin<Box<dyn Future<Output = Heard<T, E>> + Send + 'a>>;

impl<'a, E: Engine, T: 'a> IntoFuture for Call<'a, E, T> {
    type Output = Result<T, CallError<E::Error>>;
    type IntoFuture = Hearing<'a, E, T>;

    fn into_future(self) -> Self::IntoFuture {
        Box::pin(async move { self.hear().await })
    }
}

/// To drop this keeps the call, so that it can be awaited again.
impl<'a, E: Engine, T> IntoFuture for &'a mut Call<'_, E, T> {
    type Output = Result<T, CallError<E::Error>>;
    type IntoFuture = Hearing<'a, E, T>;

    fn into_future(self) -> Self::IntoFuture {
        Box::pin(self.hear())
    }
}

/// Something that the engine has taken on, and that may not be over yet. [`Operator::say`], [`Agent::say`], and
/// [`Agent::write`] give it.
///
/// It is a plain value and borrows nobody. So whoever has it does other things meanwhile, or lets many go on at once,
/// and [waits](Operator::wait) for each when they want its end:
///
/// ```
/// #![deny(unused_must_use)]
/// use wolves::gang::{Agent, Answer, CallError, Engine, Operator};
///
/// async fn ask_both<E: Engine>(
///     me: &mut Operator<E>,
///     [ada, bea]: [&Agent<E>; 2],
/// ) -> Result<[Answer; 2], CallError<E::Error>> {
///     let hers = me.say(ada.incarnation(), None, "What is wrong with the build?", 3).await?;
///     let theirs = me.say(bea.incarnation(), None, "What is wrong with the tests?", 3).await?;
///     // Both of them are at work now, and this one can ask for something else. If one gives no answer, the other
///     // still does. So whoever needs each of them does not end here with the first `?`.
///     Ok([me.wait(&hers).await?.0, me.wait(&theirs).await?.0])
/// }
/// ```
///
/// The compiler warns whoever drops it at once, because then nothing tells them how it ends:
///
/// ```compile_fail
/// #![deny(unused_must_use)]
/// use wolves::gang::{Agent, CallError, Engine, Operator};
///
/// async fn forget<E: Engine>(
///     me: &mut Operator<E>,
///     ada: &Agent<E>,
/// ) -> Result<(), CallError<E::Error>> {
///     me.say(ada.incarnation(), None, "What is wrong with the build?", 3).await?;
///     Ok(())
/// }
/// ```
///
/// To wait asks for nothing. So whoever has lost the connection does it again with the same value, and nothing is done
/// twice:
///
/// ```
/// use wolves::gang::{CallError, Engine, Operator, UnderWay};
///
/// async fn insist<E: Engine, T>(
///     me: &mut Operator<E>,
///     it: &UnderWay<T>,
/// ) -> Result<T, CallError<E::Error>> {
///     loop {
///         match me.wait(it).await {
///             Err(CallError::Lost(_)) => {} // A program would pause here.
///             heard => return heard,
///         }
///     }
/// }
/// ```
///
/// An engine does not keep an end for ever. Whoever waits too late hears [`Unheard::KeySpent`] or [`Unheard::Ended`].
///
/// Whoever waits asks for nothing else meanwhile, because what comes raises their trail. To wait for several at once,
/// or beside something else, wait for their [names](Self::id) with [`Gang::wait`], and then as yourself for the one
/// that is over. That is there by then, if the engine still keeps it. An agent does not [open](Agent::open) what
/// [`Gang::wait`] gives, or the engine does not know that it has read that. Nor does that let anybody be heard, so its
/// program [beats](Agent::beat) meanwhile.
///
/// An agent can [watch](Agent::watch) as itself beside that, for a [note](Operator::note) as an example. Then it is
/// heard, and needs no beat. The wait goes on meanwhile and does not begin again with each entry, or many of them could
/// keep the answer away:
///
/// ```
/// use core::pin::pin;
/// use wolves::gang::{
///     Agent, Answer, CallError, Change, Command, Done, Engine, Gang, Prompt, Revision, UnderWay, Units,
/// };
/// # use core::{future::{Future, poll_fn}, task::Poll};
/// # async fn first<A, B>(one: impl Future<Output = A>, other: impl Future<Output = B>) -> Result<A, B> {
/// #     let (mut one, mut other) = (pin!(one), pin!(other));
/// #     poll_fn(|cx| match one.as_mut().poll(cx) {
/// #         Poll::Ready(it) => Poll::Ready(Ok(it)),
/// #         Poll::Pending => other.as_mut().poll(cx).map(Err),
/// #     }).await
/// # }
///
/// async fn at_work<E: Engine>(
///     gang: &Gang<E>,
///     ada: &mut Agent<E>,
///     turn: &UnderWay<(Answer, Option<Units>)>,
///     from: &mut Revision,
///     notes: &mut Vec<Prompt>,
/// ) -> Result<Answer, CallError<E::Error>> {
///     let mut over = pin!(gang.wait(turn.id()));
///     loop {
///         // `first` stands for the `select` of a runtime.
///         let entry = match first(over.as_mut(), ada.watch(*from)).await {
///             Ok(end) => {
///                 end?;
///                 return Ok(ada.wait(turn).await?.0);
///             }
///             Err(entry) => entry?,
///         };
///         *from = entry.at;
///         let Change::Asked { command, outcome: Ok(Done::UnderWay), .. } = entry.change else { continue };
///         if let Command::Note { to, text, .. } = command
///             && to == *ada.incarnation()
///         {
///             notes.push(ada.open(text));
///         }
///     }
/// }
/// ```
///
/// It goes on when whoever asked begins again, or is over, and others of the [`Gang`] can wait for it too. But it ends
/// with the history, and to wait for it in the next one is [`Unheard::OtherHistory`]. To drop it takes nothing back.
#[must_use = "this is under way, and to wait for it tells how it ends"]
pub struct UnderWay<T> {
    gang: Id,
    ask: AskId,
    read: Read<T>,
}

/// Reads the end of something, if that can be its end. This raises the trail to what it opens.
type Read<T> = Arc<dyn Fn(Entry, &mut Trail) -> Result<T, Nothing> + Send + Sync>;

/// Why an end gives nothing.
enum Nothing {
    Untouched,
    MaybeWritten { barrier: Barrier },
    Unanswered { why: Silence, spent: Option<Units> },
    WrongReply,
}

impl<T> UnderWay<T> {
    /// Returns the name of the ask, by which anybody can [wait](Gang::wait) for it at the same engine. Another engine
    /// can have another ask of that name.
    pub const fn id(&self) -> &AskId {
        &self.ask
    }
}

impl<T> fmt::Debug for UnderWay<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("UnderWay")
            .field("ask", &self.ask)
            .finish_non_exhaustive()
    }
}

/// What an agent answers, and what that has cost.
type Turn = (Answer, Option<Units>);

fn answered(entry: Entry, trail: &mut Trail) -> Result<Turn, Nothing> {
    match entry.change {
        Change::Answered { said, .. } => Ok(said.open(trail)),
        Change::Unanswered { why, .. } => {
            let (why, spent) = why.open(trail);
            Err(Nothing::Unanswered { why, spent })
        }
        _ => Err(Nothing::WrongReply),
    }
}

/// Reads the end of a write of `contents` over what `page` shows.
fn landed(page: &Page, contents: Parcel<Contents>) -> Read<Page> {
    let (gang, place, seen) = (page.gang.clone(), page.place.clone(), page.revision());
    Arc::new(move |entry, trail| {
        let Change::Written { how, .. } = entry.change else {
            return Err(Nothing::WrongReply);
        };
        if Some(entry.at) <= seen {
            return Err(Nothing::WrongReply);
        }
        match how {
            WriteEnd::Landed => {
                let text = text_of(contents.clone().open(trail));
                Ok(Page {
                    gang: gang.clone(),
                    place: place.clone(),
                    state: Some((entry.at, text.ok_or(Nothing::WrongReply)?)),
                })
            }
            WriteEnd::Untouched => Err(Nothing::Untouched),
            WriteEnd::Unknown { barrier } => Err(Nothing::MaybeWritten { barrier }),
        }
    })
}

/// Why a call gave nothing, or why what was under way gave nothing. [`Self::nothing_was_done`] says whether one may ask
/// anew.
#[derive(Clone, Eq, PartialEq)]
#[non_exhaustive]
pub enum CallError<X> {
    /// That is no such name or text. Nothing was asked.
    Text(TextError),
    /// Those are no places to write or read. Nothing was asked.
    Scope(ScopeError),
    /// The [`Page`] comes from another [`Gang`], so it does not show what is here. Nothing was asked.
    OtherGang,
    /// What was to be waited for is [`UnderWay`] in another [`Gang`], and goes on there. Nobody was asked about it
    /// here. So this is no reason to ask for it anew.
    Elsewhere,
    /// Whoever asks this has asked 2^32 times, and goes on with [`Operator::resume`] or [`Agent::rejoin`]. Or the
    /// engine has no more keys for an operator in this history. Nothing was asked.
    OutOfKeys,
    /// The engine has refused, and nothing of what was asked for was done.
    Refused(Refusal),
    /// The engine did not take the message up. An earlier copy may have been carried out.
    Unheard(Unheard),
    /// Nothing was written. See [`WriteEnd::Untouched`].
    Untouched,
    /// The file may be half written. See [`WriteEnd::Unknown`].
    MaybeWritten {
        /// What shuts the file.
        barrier: Barrier,
    },
    /// There is no answer. What was said may have been heard, unless this is [`Silence::NotSent`].
    Unanswered {
        /// What became of it.
        why: Silence,
        /// What it cost, or `None` if nobody knows.
        spent: Option<Units>,
    },
    /// The history cannot be followed from there. No call gives the present state yet, so [`Gang::now`] says where to
    /// go on, but not what was missed.
    Gap(Gap),
    /// What came is no reply to what was asked. The engine may be a later one that says more than this program knows.
    /// Then to [watch](Gang::watch) from the same point gives this again, and to go on one entry later misses that one.
    WrongReply,
    /// The connection gave up. Await the same [`Call`] again to ask under the same key, or wait again for the same that
    /// is [`UnderWay`].
    ///
    /// Why it did is the [source](core::error::Error::source) of this. Neither `Debug` nor `Display` shows that, since
    /// it can have anything in it, such as an address with a password. A report that prints every source does show it,
    /// so a connection had better keep such things out of its errors.
    Lost(X),
}

impl<X> CallError<X> {
    /// Returns `true` when nothing of what was asked for was done, and nothing will be. So whoever still wants it can
    /// ask anew.
    ///
    /// `false` does not promise that, and whoever asks anew may get it twice. After [`Self::Lost`] they await the same
    /// [`Call`] again, or wait again for the same that is [`UnderWay`]. After [`Self::Unheard`] or [`Self::WrongReply`]
    /// they look first what came of it, as [`Unheard`] says. After [`Self::MaybeWritten`] somebody looks at the file.
    pub const fn nothing_was_done(&self) -> bool {
        match self {
            Self::Text(_)
            | Self::Scope(_)
            | Self::OtherGang
            | Self::OutOfKeys
            | Self::Refused(_)
            | Self::Untouched => true,
            Self::Elsewhere
            | Self::Unheard(_)
            | Self::MaybeWritten { .. }
            | Self::Unanswered { .. }
            | Self::Gap(_)
            | Self::WrongReply
            | Self::Lost(_) => false,
        }
    }
}

impl<X> From<Nothing> for CallError<X> {
    fn from(why: Nothing) -> Self {
        match why {
            Nothing::Untouched => Self::Untouched,
            Nothing::MaybeWritten { barrier } => Self::MaybeWritten { barrier },
            Nothing::Unanswered { why, spent } => Self::Unanswered { why, spent },
            Nothing::WrongReply => Self::WrongReply,
        }
    }
}

impl<X> From<TextError> for CallError<X> {
    fn from(why: TextError) -> Self {
        Self::Text(why)
    }
}

impl<X> From<ScopeError> for CallError<X> {
    fn from(why: ScopeError) -> Self {
        Self::Scope(why)
    }
}

impl<X> From<Missed<X>> for CallError<X> {
    fn from(why: Missed<X>) -> Self {
        match why {
            Missed::Lost(why) => Self::Lost(why),
            Missed::Unheard(why) => Self::Unheard(why),
        }
    }
}

impl<X> fmt::Debug for CallError<X> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (name, field): (_, &dyn fmt::Debug) = match self {
            Self::Text(why) => ("Text", why),
            Self::Scope(why) => ("Scope", why),
            Self::OtherGang => return f.write_str("OtherGang"),
            Self::Elsewhere => return f.write_str("Elsewhere"),
            Self::OutOfKeys => return f.write_str("OutOfKeys"),
            Self::Refused(why) => ("Refused", why),
            Self::Unheard(why) => ("Unheard", why),
            Self::Untouched => return f.write_str("Untouched"),
            Self::MaybeWritten { barrier } => {
                let mut shown = f.debug_struct("MaybeWritten");
                return shown.field("barrier", barrier).finish();
            }
            // The history keeps both closed.
            Self::Unanswered { .. } => {
                return f.debug_struct("Unanswered").finish_non_exhaustive();
            }
            Self::Gap(gap) => ("Gap", gap),
            Self::WrongReply => return f.write_str("WrongReply"),
            Self::Lost(_) => return f.write_str("Lost(..)"),
        };
        f.debug_tuple(name).field(field).finish()
    }
}

impl<X> fmt::Display for CallError<X> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Text(why) => why.fmt(f),
            Self::Scope(why) => why.fmt(f),
            Self::OtherGang => f.write_str("the page is of another gang"),
            Self::Elsewhere => f.write_str("this is under way in another gang"),
            Self::OutOfKeys => f.write_str("there is no key left to ask under, so begin again"),
            Self::Refused(why) => why.fmt(f),
            Self::Unheard(why) => why.fmt(f),
            Self::Untouched => {
                f.write_str("nothing was written, so read the file again before the next try")
            }
            Self::MaybeWritten { barrier } => write!(
                f,
                "the file may be half written, and {barrier} shuts it until the operator has looked"
            ),
            Self::Unanswered { .. } => f.write_str("there is no answer"),
            Self::Gap(gap) => gap.fmt(f),
            Self::WrongReply => f.write_str("the engine replied to something else"),
            Self::Lost(_) => {
                f.write_str("the connection gave up, and nobody knows what came of it")
            }
        }
    }
}

impl<X: core::error::Error + 'static> core::error::Error for CallError<X> {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match self {
            Self::Lost(why) => Some(why),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn g22_a_program_has_2_to_the_32_keys_and_no_more() {
        for before in [0, 7, u64::MAX - (1 << 32)] {
            let mut keys = Keys::after(Key::new(before));
            assert_eq!(keys.next(), Some(Key::new(before + 1)));
            keys.last = before + (1 << 32) - 1;
            assert_eq!(keys.next(), Some(Key::new(before + (1 << 32))));
            assert_eq!([keys.next(), keys.next()], [None; 2]);
        }
    }
}
