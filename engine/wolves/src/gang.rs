//! Words for steering a gang of agents: who acts, what they ask for, what came of it, and why not.
//!
//! An engine such as `wolfgang` runs the agents, and people and programs steer it. These are the words in the messages
//! between them. An [`Author`] asks for a [`Command`] under a [`Key`], and gets its [`Outcome`], or hears that the
//! message went [`Unheard`]. Whoever watches sees what happens, as one [`Entry`] after the other.
//!
//! Most programs begin with `Gang`, which has a method for each thing to ask, and need few of the other words. It
//! needs atomic pointers, and the words do not, so only they are there on a target without.
//!
//! They are plain values. The engine decides, and it alone knows which start of an agent is current and which task it
//! holds. Nothing here stands for that knowledge, so none of it is a proof.
//!
//! Names show in `Debug` and in messages. What somebody wrote, in a [`TaskTitle`], a [`Prompt`], an [`Answer`], or
//! [`Contents`], does not. It comes in a [`Parcel`], because whoever reads it takes on what it descends from.
//!
//! ```
//! use wolves::gang::{Incarnation, Unheard};
//!
//! // Ada's program has joined again. The worker from before may not know it yet, and has the same name.
//! let old: Incarnation = "E1:ada:g1".parse()?;
//! let new: Incarnation = "E1:ada:g2".parse()?;
//! assert_eq!(old.agent(), new.agent());
//! assert_ne!(old, new);
//!
//! // So the engine can listen to the one and not to the other.
//! let unheard = Unheard::Ended { run: old };
//! assert_eq!(unheard.to_string(), "start E1:ada:g1 is over");
//! assert!(unheard.is_over());
//! # Ok::<(), wolves::gang::TextError>(())
//! ```

use alloc::{borrow::ToOwned, string::String, vec::Vec};
use core::{fmt, num::NonZeroU64, str::FromStr};

use crate::{
    capability::{MAX_PRINCIPAL_ID_BYTES, MAX_TOOL_ARG_BYTES, PrincipalId},
    lineage::Parcel,
    scope::{ScopePath, ScopeSet},
};

// This needs `Arc`, which small chips do not have. The words need nothing.
#[cfg(target_has_atomic = "ptr")]
mod call;

#[cfg(target_has_atomic = "ptr")]
pub use call::{Agent, Call, CallError, Engine, Gang, Missed, Operator, Page, UnderWay};

/// What is wrong with what was to be a name, a title, a prompt, an answer, or the contents of a file. It never holds
/// that text.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum TextError {
    /// Nothing in it shows.
    Blank,
    /// It has more bytes than it may have.
    TooLong {
        /// How many it has.
        len: usize,
        /// How many it may have.
        max: usize,
    },
    /// It has a control character or a separator of lines, and has to be one line.
    NotOneLine,
    /// It has an invisible character that reorders a text or hides in it.
    HiddenCharacter,
    /// Its bytes are not UTF-8.
    NotUtf8,
    /// It is not a name of this kind, in the one way to write it.
    NotAName {
        /// One that is.
        like: &'static str,
    },
}

impl fmt::Display for TextError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Blank => f.write_str("nothing in the text shows"),
            Self::TooLong { len, max } => write!(f, "{len} bytes are more than the {max} allowed"),
            Self::NotOneLine => f.write_str("the text is not one line without control characters"),
            Self::HiddenCharacter => {
                f.write_str("the text has an invisible character that reorders or hides text")
            }
            Self::NotUtf8 => f.write_str("the bytes are not UTF-8"),
            Self::NotAName { like } => write!(f, "this is not a name like {like}"),
        }
    }
}

impl core::error::Error for TextError {}

/// Name of an agent: 1 to 128 bytes of `[a-z0-9._-]`, of which the first is a letter or a digit.
///
/// It is the [`PrincipalId`] of the agent's [`PolicyGrant`](crate::policy::PolicyGrant), with a narrower grammar. No
/// two names differ only in letter case. None is `.` or `..`, and none has the `/`, `:`, or `@` of a path or
/// an address.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct AgentId(PrincipalId);

impl AgentId {
    /// Validates `raw`.
    pub fn new(raw: impl AsRef<str>) -> Result<Self, TextError> {
        let raw = raw.as_ref();
        fits(raw.len(), MAX_PRINCIPAL_ID_BYTES)?;
        let is_plain = |byte: u8| byte.is_ascii_lowercase() || byte.is_ascii_digit();
        let is_name = raw.bytes().next().is_some_and(is_plain)
            && raw
                .bytes()
                .all(|byte| is_plain(byte) || b"._-".contains(&byte));
        // Every such name is one of a principal too.
        let principal = PrincipalId::new(raw).ok().filter(|_| is_name);
        principal
            .map(Self)
            .ok_or(TextError::NotAName { like: "ada" })
    }

    /// Returns the validated text.
    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }

    /// Returns the agent as the principal of its grant.
    pub const fn principal(&self) -> &PrincipalId {
        &self.0
    }
}

impl fmt::Display for AgentId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl FromStr for AgentId {
    type Err = TextError;

    /// Validates it, as [`Self::new`] does.
    fn from_str(raw: &str) -> Result<Self, TextError> {
        Self::new(raw)
    }
}

impl From<AgentId> for PrincipalId {
    fn from(agent: AgentId) -> Self {
        agent.0
    }
}

fn fits(len: usize, max: usize) -> Result<(), TextError> {
    if len > max {
        return Err(TextError::TooLong { len, max });
    }
    Ok(())
}

/// How many digits the greatest number has.
const MAX_DIGITS: usize = 20;

/// Reads a number in the one way to write it: digits, and no zero before them.
fn number(raw: &str) -> Option<u64> {
    let is_plain = raw.len() <= MAX_DIGITS && !raw.starts_with(['0', '+']);
    if raw == "0" || is_plain {
        raw.parse().ok()
    } else {
        None
    }
}

/// Splits a name at its first colon, if it is no longer than the longest one of its kind.
fn parts(raw: &str, longest: usize) -> Option<(&str, &str)> {
    if raw.len() > longest {
        return None;
    }
    raw.split_once(':')
}

/// Reads a number from 1 on after `prefix`.
fn numbered(raw: &str, prefix: &str) -> Option<NonZeroU64> {
    raw.strip_prefix(prefix)
        .and_then(number)
        .and_then(NonZeroU64::new)
}

/// One life of the gang, shown as `E1`.
///
/// Each has a history of its own. An engine that starts over may count from 1 again, and the epoch keeps what it
/// counts then apart from what it counted before. It is greater than all before it.
///
/// In a history with an old number, whoever goes on from before could end the task of somebody else by its name, and
/// neither they nor the engine would notice. So an engine keeps the number where it is not lost with the history, and
/// begins none before it has one that is surely greater. No person knows that, and two can begin in the same second.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct GangEpoch(NonZeroU64);

impl GangEpoch {
    /// Names the one with this number.
    pub const fn new(number: NonZeroU64) -> Self {
        Self(number)
    }

    /// Returns its number.
    pub const fn number(self) -> NonZeroU64 {
        self.0
    }
}

impl From<NonZeroU64> for GangEpoch {
    fn from(number: NonZeroU64) -> Self {
        Self(number)
    }
}

impl From<GangEpoch> for NonZeroU64 {
    fn from(epoch: GangEpoch) -> Self {
        epoch.0
    }
}

impl fmt::Display for GangEpoch {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "E{}", self.0)
    }
}

impl FromStr for GangEpoch {
    type Err = TextError;

    /// Reads what `Display` shows, and nothing else.
    fn from_str(raw: &str) -> Result<Self, TextError> {
        let read = numbered(raw, "E").map(Self);
        read.ok_or(TextError::NotAName { like: "E1" })
    }
}

/// Defines names of what an engine counts in one life of the gang, each a type of its own so that none is taken for
/// another.
macro_rules! counted {
    ($($(#[$doc:meta])+ $name:ident, $prefix:literal;)+) => {$(
        $(#[$doc])+
        #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
        pub struct $name {
            epoch: GangEpoch,
            number: NonZeroU64,
        }

        impl $name {
            /// Names one: which it is in that life of the gang.
            pub const fn new(epoch: GangEpoch, number: NonZeroU64) -> Self {
                Self { epoch, number }
            }

            /// Returns the life of the gang that it belongs to.
            pub const fn epoch(self) -> GangEpoch {
                self.epoch
            }

            /// Returns its number.
            pub const fn number(self) -> NonZeroU64 {
                self.number
            }
        }

        impl fmt::Display for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, concat!("{}:", $prefix, "{}"), self.epoch, self.number)
            }
        }

        impl FromStr for $name {
            type Err = TextError;

            /// Reads what `Display` shows, and nothing else.
            fn from_str(raw: &str) -> Result<Self, TextError> {
                let read = || {
                    let longest = concat!("E:", $prefix).len() + 2 * MAX_DIGITS;
                    let (epoch, number) = parts(raw, longest)?;
                    Some(Self::new(epoch.parse().ok()?, numbered(number, $prefix)?))
                };
                let like = concat!("E1:", $prefix, "1");
                read().ok_or(TextError::NotAName { like })
            }
        }
    )+};
}

counted! {
    /// A task, shown as `E1:T1`.
    ///
    /// The epoch is in it because an engine that starts over may count from 1 again. Else whoever goes on in the next
    /// history could end or claim the task of somebody else by the number that they still have.
    TaskId, "T";
    /// What shuts a place where a write may be half done, shown as `E1:B1`.
    ///
    /// Nobody claims or writes there until the operator has looked, and has opened it with [`Command::Clear`]. An
    /// engine that starts over does not know what it had under way, so it begins with a barrier over every place.
    ///
    /// It is a name and no proof, like an [`Incarnation`]. The epoch is in it, so that an old one does not open a new
    /// one.
    Barrier, "B";
}

/// One start of one agent, shown as `E1:ada:g1`.
///
/// A worker that was cut off may still be at work while another runs under the same name. A lease table that
/// goes by the name alone, as [`LeaseTable`](crate::scope::LeaseTable) does, cannot tell the two apart. With
/// this, an engine can.
///
/// It is a name and no proof. Anyone can write one down, and the engine compares it with the start that is
/// current.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Incarnation {
    epoch: GangEpoch,
    agent: AgentId,
    generation: NonZeroU64,
}

impl Incarnation {
    /// Names a start of `agent` by its number in that life of the gang.
    pub const fn new(epoch: GangEpoch, agent: AgentId, generation: NonZeroU64) -> Self {
        Self {
            epoch,
            agent,
            generation,
        }
    }

    /// Returns the life of the gang that the start belongs to.
    pub const fn epoch(&self) -> GangEpoch {
        self.epoch
    }

    /// Returns whose start it is.
    pub const fn agent(&self) -> &AgentId {
        &self.agent
    }

    /// Returns its number. A later start of the agent has a higher one, and there may be none with a number in between.
    pub const fn generation(&self) -> NonZeroU64 {
        self.generation
    }
}

impl fmt::Display for Incarnation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}:g{}", self.epoch, self.agent, self.generation)
    }
}

impl FromStr for Incarnation {
    type Err = TextError;

    /// Reads what `Display` shows, and nothing else.
    fn from_str(raw: &str) -> Result<Self, TextError> {
        let read = || {
            let longest = "E::g".len() + 2 * MAX_DIGITS + MAX_PRINCIPAL_ID_BYTES;
            let (epoch, rest) = parts(raw, longest)?;
            let (agent, generation) = rest.split_once(':')?;
            let (epoch, agent) = (epoch.parse().ok()?, AgentId::new(agent).ok()?);
            Some(Self::new(epoch, agent, numbered(generation, "g")?))
        };
        let like = "E1:ada:g1";
        read().ok_or(TextError::NotAName { like })
    }
}

/// A point in the history of the gang, shown as `E1:42`: how many entries there are up to it.
///
/// 0 is before the first entry.
///
/// It also stands for the state that a file was in then, as a read tells it, or the [`Change::Written`] of a write that
/// landed. It never stands for two states of one file.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Revision {
    // Compared in this order.
    epoch: GangEpoch,
    count: u64,
}

impl Revision {
    /// Names the point after `count` entries.
    pub const fn new(epoch: GangEpoch, count: u64) -> Self {
        Self { epoch, count }
    }

    /// Returns the life of the gang that the history belongs to.
    pub const fn epoch(self) -> GangEpoch {
        self.epoch
    }

    /// Returns how many entries there are up to here.
    pub const fn count(self) -> u64 {
        self.count
    }
}

impl fmt::Display for Revision {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}:{}", self.epoch, self.count)
    }
}

impl FromStr for Revision {
    type Err = TextError;

    /// Reads what `Display` shows, and nothing else.
    fn from_str(raw: &str) -> Result<Self, TextError> {
        let read = || {
            let (epoch, count) = parts(raw, "E:".len() + 2 * MAX_DIGITS)?;
            Some(Self::new(epoch.parse().ok()?, number(count)?))
        };
        read().ok_or(TextError::NotAName { like: "E1:0" })
    }
}

/// Who asks, shown as `E1:operator`, or as the start.
///
/// Anyone can write this down too. The engine has to know from elsewhere, such as the connection, that it is so.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
#[non_exhaustive]
pub enum Author {
    /// The person or program that steers the gang. Whoever speaks as the operator counts as one, with one sequence of
    /// keys.
    Operator {
        /// Which history they mean. A command that arrives late, in the next one, must not be carried out there, and
        /// one such as [`Command::Enqueue`] names nothing else that would tell.
        epoch: GangEpoch,
    },
    /// An agent, by the start that asks.
    Agent(Incarnation),
}

impl Author {
    /// Returns the life of the gang that the author speaks of.
    pub const fn epoch(&self) -> GangEpoch {
        match self {
            Self::Operator { epoch } => *epoch,
            Self::Agent(run) => run.epoch(),
        }
    }
}

impl fmt::Display for Author {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Operator { epoch } => write!(f, "{epoch}:operator"),
            Self::Agent(run) => run.fmt(f),
        }
    }
}

/// Which of its commands an [`Author`] means.
///
/// A reply can get lost, so whoever misses one asks again under the same key. That is the same ask, and nothing is
/// done twice.
///
/// The author chooses it. Each start has a sequence of its own, and so has the operator in each [`GangEpoch`]. A
/// key is used once, whatever comes of it, and the next one is higher.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Key(u64);

impl Key {
    /// Names the command with this number.
    pub const fn new(number: u64) -> Self {
        Self(number)
    }

    /// Returns the number.
    pub const fn get(self) -> u64 {
        self.0
    }
}

impl fmt::Display for Key {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

/// One ask among all that there were, shown as `E1:ada:g1#7` or `E1:operator#7`.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct AskId {
    /// Who asked.
    pub by: Author,
    /// Under which key.
    pub key: Key,
}

impl fmt::Display for AskId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}#{}", self.by, self.key)
    }
}

/// An amount of what the engine counts, such as millionths of a dollar. The engine says what one is.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Units(u64);

impl Units {
    /// Names this many.
    pub const fn new(number: u64) -> Self {
        Self(number)
    }

    /// Returns how many there are.
    pub const fn get(self) -> u64 {
        self.0
    }
}

impl From<u64> for Units {
    fn from(number: u64) -> Self {
        Self(number)
    }
}

impl From<Units> for u64 {
    fn from(units: Units) -> Self {
        units.0
    }
}

impl fmt::Display for Units {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.fmt(f)
    }
}

/// Defines what somebody writes, kept byte for byte. `Debug` shows only how long it is.
macro_rules! texts {
    ($($(#[$doc:meta])+ $name:ident, $max:expr, $check:expr;)+) => {$(
        $(#[$doc])+
        #[derive(Clone, Eq, Hash, PartialEq)]
        pub struct $name(String);

        impl $name {
            /// How many bytes it may have.
            pub const MAX_BYTES: usize = $max;

            /// Validates `raw` and copies it. `TryFrom<String>` takes it as it is.
            pub fn new(raw: impl AsRef<str>) -> Result<Self, TextError> {
                let raw = raw.as_ref();
                Self::check(raw)?;
                Ok(Self(raw.to_owned()))
            }

            fn check(raw: &str) -> Result<(), TextError> {
                fits(raw.len(), Self::MAX_BYTES)?;
                $check(raw)
            }

            /// Returns the text.
            pub fn as_str(&self) -> &str {
                &self.0
            }

            /// Returns the text by value.
            pub fn into_string(self) -> String {
                self.0
            }
        }

        impl AsRef<[u8]> for $name {
            fn as_ref(&self) -> &[u8] {
                self.0.as_bytes()
            }
        }

        impl TryFrom<String> for $name {
            type Error = TextError;

            fn try_from(raw: String) -> Result<Self, TextError> {
                Self::check(&raw)?;
                Ok(Self(raw))
            }
        }

        impl fmt::Debug for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, concat!(stringify!($name), "({} bytes)"), self.0.len())
            }
        }
    )+};
}

texts! {
    /// What a task is called: one line, and something in it shows.
    ///
    /// Others read it in a list, so it may have no control character, no line or paragraph separator of Unicode, and
    /// nothing invisible that reorders a text or hides in it. That is `Default_Ignorable_Code_Point` of Unicode,
    /// which has all of `Bidi_Control` in it. Only U+200C, U+200D, and variation selectors are allowed, because Persian
    /// and emoji need them.
    TaskTitle, 256, title;
    /// What is said to an agent. Something in it shows.
    Prompt, 4_096, shows;
    /// What an agent said in return, possibly nothing.
    Answer, 128 * 1024, |_| Ok(());
}

/// Refuses a text in which nothing shows: only white space, control characters, `Default_Ignorable_Code_Point` of
/// Unicode, and U+2800, the empty pattern of Braille.
fn shows(raw: &str) -> Result<(), TextError> {
    let is_empty =
        |c: char| c.is_whitespace() || c.is_control() || c == '\u{2800}' || is_ignorable(c);
    if raw.chars().all(is_empty) {
        return Err(TextError::Blank);
    }
    Ok(())
}

fn title(raw: &str) -> Result<(), TextError> {
    shows(raw)?;
    if raw.contains(|c: char| c.is_control() || matches!(c, '\u{2028}' | '\u{2029}')) {
        return Err(TextError::NotOneLine);
    }
    if raw.contains(|c| is_ignorable(c) && !is_joiner_or_selector(c)) {
        return Err(TextError::HiddenCharacter);
    }
    Ok(())
}

/// Whether `c` only changes how its neighbors look: U+200C, U+200D, and `Variation_Selector` of Unicode.
const fn is_joiner_or_selector(c: char) -> bool {
    matches!(
        c,
        // Mongolian has selectors of its own.
        '\u{180b}'..='\u{180d}' | '\u{180f}' | '\u{200c}' | '\u{200d}'
            | '\u{fe00}'..='\u{fe0f}' | '\u{e0100}'..='\u{e01ef}'
    )
}

/// `Default_Ignorable_Code_Point` of Unicode.
const fn is_ignorable(c: char) -> bool {
    matches!(
        c,
        '\u{ad}' | '\u{34f}' | '\u{61c}' | '\u{115f}'..='\u{1160}' | '\u{17b4}'..='\u{17b5}'
            | '\u{180b}'..='\u{180f}' | '\u{200b}'..='\u{200f}' | '\u{202a}'..='\u{202e}'
            | '\u{2060}'..='\u{206f}' | '\u{3164}' | '\u{fe00}'..='\u{fe0f}' | '\u{feff}' | '\u{ffa0}'
            | '\u{fff0}'..='\u{fff8}' | '\u{1bca0}'..='\u{1bca3}' | '\u{1d173}'..='\u{1d17a}'
            | '\u{e0000}'..='\u{e0fff}'
    )
}

/// All that a file is to have in it, possibly nothing, kept byte for byte. `Debug` shows only how many bytes.
///
/// It has to be UTF-8, because the stores that engines write to take nothing else yet. So the writer hears that at
/// once, and not from an engine, whose reply everybody sees. A later version may take any bytes, so this gives bytes
/// and no `str`.
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct Contents(Vec<u8>);

impl Contents {
    /// How many bytes it may have: as many as one argument of a tool.
    pub const MAX_BYTES: usize = MAX_TOOL_ARG_BYTES;

    /// Validates `raw` and copies it. `TryFrom<Vec<u8>>` takes it as it is.
    pub fn new(raw: impl AsRef<[u8]>) -> Result<Self, TextError> {
        let raw = raw.as_ref();
        Self::check(raw)?;
        Ok(Self(raw.to_owned()))
    }

    fn check(raw: &[u8]) -> Result<(), TextError> {
        fits(raw.len(), Self::MAX_BYTES)?;
        core::str::from_utf8(raw).map_err(|_| TextError::NotUtf8)?;
        Ok(())
    }

    /// Returns the bytes by value.
    pub fn into_bytes(self) -> Vec<u8> {
        self.0
    }
}

impl AsRef<[u8]> for Contents {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl TryFrom<Vec<u8>> for Contents {
    type Error = TextError;

    fn try_from(raw: Vec<u8>) -> Result<Self, TextError> {
        Self::check(&raw)?;
        Ok(Self(raw))
    }
}

impl fmt::Debug for Contents {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Contents({} bytes)", self.0.len())
    }
}

/// How a task ended.
///
/// There may be more ways than these.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[non_exhaustive]
pub enum TaskEnd {
    /// What it asked for is there.
    Completed,
    /// It was tried, and what it asked for is not there.
    Failed,
    /// Nobody wants it any more.
    Cancelled,
}

/// How a write ended.
///
/// There is no fourth way, and whoever is told has to act on each.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum WriteEnd {
    /// All of it is there. The entry that tells this is the last change of the file.
    Landed,
    /// Nothing of it is there, and what was there has stayed. Somebody had changed the file before, or the store did
    /// not take the write, for example because its disk is full.
    ///
    /// Whoever still wants it reads the file again, and asks under a new key. If the read gives the same revision as
    /// before, it was the store that did not take the write. It may take the next one, or none until somebody has made
    /// room. If there was no file and is none now, that is most likely so too.
    Untouched,
    /// It may be half done.
    Unknown {
        /// What shuts the file.
        barrier: Barrier,
    },
}

/// How what the operator had noted for a start ended.
///
/// There may be more ways than these.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[non_exhaustive]
pub enum NoteEnd {
    /// The engine gave this very entry to that start, because it watched as itself, and the start then watched from
    /// there or from later on. A point that lies ahead, or is of another history, does not count. Whether the agent
    /// goes by it is another thing.
    ///
    /// An engine can see no more than that. If the reply with the entry got lost, and the start went on from a later
    /// place, it has jumped over the note all the same. So whoever loses a reply watches from the same place again.
    Given,
    /// The start is over, and nobody knows that it had the note. That is no proof that it had not.
    Unknown,
}

/// What is asked of the engine.
///
/// It has no `==`. Any question about a closed text can be turned into a command, by [`Parcel::map`], and whoever
/// compares that with a guess has the answer, and no trail rose:
///
/// ```compile_fail,E0369
/// fn guessed(closed: wolves::gang::Command, guess: wolves::gang::Command) -> bool {
///     closed == guess
/// }
/// ```
///
/// An engine decides without opening any text: two commands that differ only in it get the same outcome, because every
/// watcher sees that, and no lineage comes with it. A text was checked when it was made, so nothing about it makes a
/// command [`Refusal::Full`] or anything else.
///
/// Every part has a greatest length, so an engine knows how much one can say: at most [`Contents::MAX_BYTES`], and less
/// than an eighth of that in names, paths, and lineages. That is no limit on memory. A text keeps the buffer that it
/// was made from, which can have room for more, so an engine that keeps commands from its own process copies them.
#[derive(Clone, Debug)]
#[non_exhaustive]
pub enum Command {
    /// Add a task, which is free then.
    Enqueue {
        /// What it is called.
        title: Parcel<TaskTitle>,
    },
    /// Take a free task, with a lease on `scopes`: whoever holds the task may write there, and nobody else. The lease
    /// ends with the task or with the start.
    ///
    /// An agent claims for its own start only, and the operator for any.
    Claim {
        /// The start that gets the task, and no later one, which would not know of it.
        run: Incarnation,
        /// Which task.
        task: TaskId,
        /// Where the agent may write, or [`ScopeSet::EMPTY`] if the task needs no write.
        scopes: ScopeSet,
    },
    /// Write a file. The engine does that, and its end comes as [`Change::Written`].
    Write {
        /// The task that it is for. The start that asks holds it, with a lease that covers the file. The operator holds
        /// none, so they do not write.
        task: TaskId,
        /// Which file. Paths that differ only in letter case are one file here, because on many disks they are. The
        /// lease has to cover it as it is spelled.
        place: ScopePath,
        /// Which state of it the writer has read, as the read told together with the contents. `None` says that nothing
        /// is there, and not that the writer does not know.
        ///
        /// If the file is in another state, it is not written. So nobody writes over what they have not read, and of
        /// two that have read the same only one lands. If somebody changes the file without asking just before it is
        /// written, that holds only where the store compares as it writes.
        seen: Option<Revision>,
        /// What is to be there.
        contents: Parcel<Contents>,
    },
    /// End a task for good, and its lease with it. A write that is under way goes on.
    Finish {
        /// Which task.
        task: TaskId,
        /// How it ended.
        how: TaskEnd,
    },
    /// Open what a barrier shuts. The operator has looked at it before, and has put right by hand what was half done.
    Clear {
        /// Which barrier.
        barrier: Barrier,
    },
    /// Say this to that start of the agent and to no other. The next one may know nothing of what was said before.
    Say {
        /// Who is to hear it.
        to: Incarnation,
        /// The task that it is for. `to` has to hold it now, and still when the answer comes. `None` if it is for no
        /// task.
        task: Option<TaskId>,
        /// What is said.
        prompt: Parcel<Prompt>,
        /// What it may cost at the most. The engine holds that much of the budget until it tells the end.
        ///
        /// Everybody sees it. Whoever sets it by the length of a text tells that length.
        most: Units,
    },
    /// Have that start of the agent know this. It answers nothing, and this costs nothing. Only the operator can ask
    /// for it.
    ///
    /// Nobody brings it. The program of the agent finds this very entry when it watches as itself from a point before
    /// it, if the engine still keeps it then. As long as the history goes on, it ends as [`Change::Noted`], at the
    /// latest when that start is over.
    ///
    /// From when it is under way it counts as read, like a prompt, so all that the agent answers later descends from
    /// it. It does not let the start be heard.
    Note {
        /// Who is to know it.
        to: Incarnation,
        /// The task that it is for. `to` has to hold it now. `None` if it is for no task.
        task: Option<TaskId>,
        /// What it says.
        text: Parcel<Prompt>,
    },
    /// End that start, and take back all it holds. A write that is under way goes on.
    ///
    /// This is how a lease is revoked. The start goes and not only its lease, because a worker that lost its
    /// lease may still be at work. The agent's program begins the next start itself, by joining again.
    Dismiss {
        /// The start to end.
        run: Incarnation,
    },
}

/// What was done.
#[derive(Clone, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum Done {
    /// The task is there.
    Enqueued {
        /// Which task it is from now on.
        task: TaskId,
    },
    /// The task is taken, and what the claim named is leased.
    Claimed,
    /// The engine has taken it on, and its end will be told, by [`Change::Answered`], [`Change::Unanswered`],
    /// [`Change::Written`], or [`Change::Noted`].
    ///
    /// This is no reason to carry it out. A copy of the command gets this as well. Whoever carries it out goes by its
    /// entry.
    UnderWay,
    /// The task is over.
    Finished,
    /// The place is open.
    Cleared,
    /// The start is over.
    Dismissed,
}

/// What came of a [`Command`]. It is certain and never changes: whoever has it knows what was done, or that nothing
/// was. Exactly one [`Change::Asked`] has it.
pub type Outcome = Result<Done, Refusal>;

/// Why it was not done. Nothing of what was asked for was done, and the key is used up all the same.
#[derive(Clone, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum Refusal {
    /// The start that was named is over. One that has not begun yet is [`Self::Unknown`].
    Ended {
        /// The start that was named.
        run: Incarnation,
    },
    /// The start, the task, or the barrier that was named is of another life of the gang.
    OtherHistory {
        /// The one that was named.
        asked: GangEpoch,
        /// The one that is current.
        now: GangEpoch,
    },
    /// Whoever asked holds the task, and its lease does not cover the place.
    NotLeased {
        /// The task that was named.
        task: TaskId,
    },
    /// Part of it is leased for another task.
    Held {
        /// Which task. The history has who took it.
        task: TaskId,
    },
    /// A write there may be half done, and the operator has to look. A claim is refused too, before anybody begins to
    /// work on what they could not write.
    Quarantined {
        /// What shuts the place, until [`Command::Clear`] opens it.
        barrier: Barrier,
    },
    /// A write there is under way.
    Busy,
    /// The engine does not know the file in the state that was named. It has changed, or the engine has forgotten it,
    /// since it keeps only so many. In both cases the writer has to read it again.
    Changed,
    /// Not for whoever asked: another's start or task, a place that they may not read, or only the operator's.
    NotYours,
    /// There is no such start, task, or barrier, or not yet, or the barrier is cleared.
    Unknown,
    /// The task is not in a state for it. A claim needs one that is free, and all else one that is held, a
    /// [`Command::Say`] or a [`Command::Note`] by whom it is for. But the operator may also end a free one, such as
    /// one added by mistake, if not as [`TaskEnd::Completed`].
    NotNow {
        /// Which task.
        task: TaskId,
    },
    /// The task is over, however it ended. A worker that hears this can stop.
    Finished {
        /// Which task.
        task: TaskId,
    },
    /// No room for more. That goes by how many there are, or by the longest text there can be, and never by the text at
    /// hand.
    Full,
    /// More than is left of the budget.
    ///
    /// The engine takes back what a [`Command::Say`] did not use, so this tells roughly how much the others used.
    Spent,
    /// The engine cannot do this. It does not know the command or a part of it, or it never writes in that place, for
    /// example because its store keeps the name for itself.
    Unsupported,
}

impl Refusal {
    /// Returns `true` when what the command stood on is gone for good: a start, a task, or a history.
    ///
    /// The same command of the same author then never succeeds, under any key. So an engine must not say this of a
    /// start that may still come. Nor is a history over that is later than the current one.
    ///
    /// `false` says that it is not known to be so, and promises nothing. The same command may succeed under a new
    /// key. So where both the start and the task are in the way, an engine says the one that is gone for good, or
    /// whoever asked waits for what never comes.
    pub const fn is_over(&self) -> bool {
        match self {
            Self::Ended { .. } | Self::Finished { .. } => true,
            Self::OtherHistory { asked, now } => asked.number().get() < now.number().get(),
            Self::NotLeased { .. }
            | Self::Held { .. }
            | Self::Quarantined { .. }
            | Self::Busy
            | Self::Changed
            | Self::NotYours
            | Self::Unknown
            | Self::NotNow { .. }
            | Self::Full
            | Self::Spent
            | Self::Unsupported => false,
        }
    }
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Ended { run } => write!(f, "start {run} is over"),
            Self::OtherHistory { asked, now } => {
                write!(
                    f,
                    "this names something of {asked}, and the gang is in {now}"
                )
            }
            Self::NotLeased { task } => write!(f, "the lease of {task} does not cover that place"),
            Self::Held { task } => write!(f, "part of it is leased for {task}"),
            Self::Quarantined { barrier } => write!(
                f,
                "a write there may be half done, and {barrier} shuts it until the operator has looked"
            ),
            Self::Busy => f.write_str("a write there is under way"),
            Self::Changed => {
                f.write_str("the file may have changed since it was read, so read it again")
            }
            Self::NotYours => f.write_str("this is not for whoever asked"),
            Self::Unknown => f.write_str("no such start, task, or barrier"),
            Self::NotNow { task } => write!(f, "{task} is not in a state for this"),
            Self::Finished { task } => write!(f, "{task} is over"),
            Self::Full => f.write_str("no room for more"),
            Self::Spent => f.write_str("this may cost more than is left of the budget"),
            Self::Unsupported => f.write_str("the engine cannot do this"),
        }
    }
}

impl core::error::Error for Refusal {}

/// Why the engine did not take a message up. Nothing was done because of it, and the history has no entry for it.
///
/// That is no [`Outcome`]. An earlier copy of the message may have been carried out, and this does not say. So nobody
/// asks for the same under a new key before they have looked, or it is done twice.
///
/// The history tells, if they can follow it from before they first asked. If it has the [`Change::Asked`] with this
/// [`AskId`], that has the outcome. If it has none, or one for another command, nothing was done. If it has a [`Gap`],
/// the present state may tell. If neither does, it stays unknown, and a person decides.
///
/// But an earlier copy may still be on its way, and be taken up later. That is so after [`Self::Unknown`], and an
/// [`Self::OtherHistory`] where the current one is the earlier, which say that this one came too early, after
/// [`Self::Unused`], which says that none has come, and after [`Self::NotYours`], which says nothing of any other. So
/// whoever still wants it asks again under the same key, and under no other. If they cannot, they look only when no
/// copy is taken up any more: their start or their history is over, or a higher key of theirs was used.
#[derive(Clone, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub enum Unheard {
    /// The start that asks is over. An engine that still keeps what came of the first copy says that instead.
    Ended {
        /// That start.
        run: Incarnation,
    },
    /// Whoever asks speaks of another life of the gang.
    OtherHistory {
        /// The one that they mean.
        asked: GangEpoch,
        /// The one that is current.
        now: GangEpoch,
    },
    /// The start that asks is not there yet. So nothing that it asked was done, and none of its keys is used.
    Unknown {
        /// That start.
        run: Incarnation,
    },
    /// Whoever sent this may not do so, or not for the author that it names. The key is not used by it.
    ///
    /// An engine can give a start, or the keys of an operator, to one line alone. Whoever goes on with them over
    /// another one hears this each time, and it does not say whether they are over. So they join again with
    /// `Agent::rejoin`, or go on with `Operator::resume`. Whoever hears it from these too, or again right after them,
    /// may not do that here, and stops.
    NotYours,
    /// The key stands for another command, or for the same one with another text.
    ///
    /// Only the author hears this. Whoever uses a key again that stands for a text they have not read raises their
    /// trail to its lineage before they hear it.
    KeyReused {
        /// The key that was given.
        key: Key,
    },
    /// The author has used this key or a higher one, and the engine does not keep what came of it.
    KeySpent {
        /// The key that was given.
        key: Key,
        /// The highest one that was used.
        highest: Key,
    },
    /// Nothing has come under this key so far, so there is no end to wait for. It may still be on its way.
    Unused {
        /// The key that was given.
        key: Key,
    },
}

impl Unheard {
    /// Returns `true` when whoever asks is over: the start, or the history that they speak of. Nothing new that they
    /// ask is done any more, under any key. What came of the rest, an engine may still tell.
    pub const fn is_over(&self) -> bool {
        match self {
            Self::Ended { .. } => true,
            Self::OtherHistory { asked, now } => asked.number().get() < now.number().get(),
            Self::Unknown { .. }
            | Self::NotYours
            | Self::KeyReused { .. }
            | Self::KeySpent { .. }
            | Self::Unused { .. } => false,
        }
    }
}

impl fmt::Display for Unheard {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Ended { run } => write!(f, "start {run} is over"),
            Self::OtherHistory { asked, now } => {
                write!(f, "this was asked of {asked}, and the gang is in {now}")
            }
            Self::Unknown { run } => write!(f, "there is no start {run} yet"),
            Self::NotYours => f.write_str("whoever sent this may not do so, or not for its author"),
            Self::KeyReused { key } => write!(f, "key {key} stands for another command"),
            Self::KeySpent { key, highest } => write!(
                f,
                "key {key} is spent, and the highest one used is {highest}"
            ),
            Self::Unused { key } => write!(f, "nothing has come under key {key} yet"),
        }
    }
}

impl core::error::Error for Unheard {}

/// Why there is no answer.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
#[non_exhaustive]
pub enum Silence {
    /// It was refused before it left.
    NotSent,
    /// It left, and no answer came.
    Failed,
    /// An answer came that could not be read, or that was longer than an [`Answer`] may be. An engine does not cut it,
    /// because nobody would see that a part is missing.
    Unusable,
    /// An answer came when the start was over, or did not hold the task any more. It is dropped, and its cost is not.
    Late,
}

/// What happened in the gang, whether somebody asked for it or not.
///
/// It has no `==`, as a [`Command`] has none:
///
/// ```compile_fail,E0369
/// fn guessed(closed: wolves::gang::Change, guess: wolves::gang::Change) -> bool {
///     closed == guess
/// }
/// ```
#[derive(Clone, Debug)]
#[non_exhaustive]
pub enum Change {
    /// The program of an agent began a start. The one that was current until then is over.
    Joined {
        /// The start that is current now.
        run: Incarnation,
    },
    /// A start ended itself.
    Left {
        /// Which start.
        run: Incarnation,
    },
    /// Nothing was heard of a start for too long, so the engine ended it.
    Silent {
        /// Which start.
        run: Incarnation,
    },
    /// Somebody asked for something. To ask again under the same key is not another entry.
    Asked {
        /// Who asked, and under which key.
        ask: AskId,
        /// For what.
        command: Command,
        /// What came of it.
        outcome: Outcome,
    },
    /// An agent answered. This ends a [`Command::Say`].
    Answered {
        /// The one that it ends.
        ask: AskId,
        /// What it said, and what that cost, or `None` if nobody knows. Then the engine counts all that it might have
        /// cost.
        ///
        /// This has the lineage of the prompt and of all that the agent had read. The cost is in here too, because it
        /// tells how long the texts are.
        said: Parcel<(Answer, Option<Units>)>,
    },
    /// No answer will come. This ends a [`Command::Say`].
    Unanswered {
        /// The one that it ends.
        ask: AskId,
        /// What became of it, and what it cost, as in [`Self::Answered`].
        ///
        /// This has the lineage that an answer would have had. It is the same whatever the reason is, because everybody
        /// sees a lineage, and one of the prompt alone would tell that it was not sent.
        why: Parcel<(Silence, Option<Units>)>,
    },
    /// This ends a [`Command::Write`].
    Written {
        /// The one that it ends.
        ask: AskId,
        /// How.
        how: WriteEnd,
    },
    /// This ends a [`Command::Note`]. The text stays where it is, in the entry that asked for it.
    Noted {
        /// The one that it ends.
        ask: AskId,
        /// How.
        how: NoteEnd,
    },
    /// The engine found a file in a state that it did not know. Mostly somebody has changed it without asking, or a
    /// write that may be half done has.
    ///
    /// An engine looks when somebody reads or writes the file. So as long as there is no such entry, nobody knows that
    /// it has not changed.
    ///
    /// It can also be a file that the store has left next to one that it was writing, with what somebody else had just
    /// put there. No entry says to which write it belongs. So before a [`Command::Clear`] the operator looks for these.
    Found {
        /// Which file. It may be gone.
        place: ScopePath,
    },
}

/// What happened, and where it stands in the history.
///
/// This is what a watcher sees. An engine may keep more for itself, and cannot come back from entries alone. A
/// [`Revision`] counts entries and nothing else, so a watcher never sees a hole.
///
/// It has no `==`, as a [`Command`] has none:
///
/// ```compile_fail,E0369
/// fn guessed(closed: wolves::gang::Entry, guess: wolves::gang::Entry) -> bool {
///     closed == guess
/// }
/// ```
///
/// There may be more in it later, such as the time of day. So an engine makes one with [`Self::new`].
#[derive(Clone, Debug)]
#[non_exhaustive]
pub struct Entry {
    /// The point right after it, so the first one is at 1.
    pub at: Revision,
    /// What happened.
    pub change: Change,
}

impl Entry {
    /// Makes the entry that stands at that point, with what happened.
    pub const fn new(at: Revision, change: Change) -> Self {
        Self { at, change }
    }
}

/// The history cannot be followed from the point that was named.
///
/// Not all entries after it are kept, or it is of another history, or it lies ahead. Whoever gets this reads the
/// present state, because they missed what led to it, and goes on from the revision that comes with that state.
///
/// There may be more in it later, such as the first point from where one can go on. So an engine makes one with
/// [`Self::new`].
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
#[non_exhaustive]
pub struct Gap;

impl Gap {
    /// Says only that there is one.
    pub const fn new() -> Self {
        Self
    }
}

impl fmt::Display for Gap {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(
            "the history cannot be followed from that point: read the present state, and go on from the revision that \
             comes with it",
        )
    }
}

impl core::error::Error for Gap {}

#[cfg(test)]
mod tests {
    use alloc::{format, string::ToString, vec, vec::Vec};
    use core::fmt::{Debug, Display};

    use proptest::{collection, prelude::*, sample::select};

    use super::*;
    use crate::lineage::Lineage;

    fn at<T: From<NonZeroU64>>(number: u64) -> T {
        NonZeroU64::new(number).unwrap().into()
    }

    fn task(epoch: u64, number: u64) -> TaskId {
        TaskId::new(at(epoch), at(number))
    }

    fn agent(name: &str) -> AgentId {
        AgentId::new(name).unwrap()
    }

    fn start(name: &str, generation: u64) -> Incarnation {
        Incarnation::new(at(1), agent(name), at(generation))
    }

    const NOT_AN_AGENT: TextError = TextError::NotAName { like: "ada" };

    #[test]
    fn the_name_of_an_agent_is_no_path_and_no_address() {
        for raw in [
            "",
            ".",
            "..",
            "-rf",
            "_a",
            "/etc/passwd",
            "Ada",
            "\u{e9}mile",
            "aDa",
            "a/b",
            "a\\b",
            "ada@host",
            "c:x",
            "ada ",
            "ada\n",
            "a\0",
            "zo\u{eb}",
            "ada#7",
        ] {
            assert_eq!(AgentId::new(raw), Err(NOT_AN_AGENT), "{raw:?}");
            assert_eq!(raw.parse::<AgentId>(), Err(NOT_AN_AGENT), "{raw:?}");
        }
        for raw in ["a", "0", "ada", "7-of-9", "a_b.c", "a..", "a-"] {
            assert_eq!(agent(raw).as_str(), raw);
            assert_eq!(agent(raw).to_string(), raw);
        }
        let longest = "a".repeat(128);
        assert_eq!(agent(&longest).as_str(), longest);
        // The length is looked at first, so that nobody makes it read more.
        for long in ["a".repeat(129), "/".repeat(129)] {
            let error = TextError::TooLong { len: 129, max: 128 };
            assert_eq!(long.parse::<AgentId>(), Err(error));
            assert_eq!(AgentId::new(long), Err(error));
        }
    }

    #[test]
    fn every_byte_is_allowed_exactly_where_the_grammar_says() {
        for byte in 0..=u8::MAX {
            let symbol = char::from(byte);
            let plain = matches!(symbol, 'a'..='z' | '0'..='9');
            let leading = AgentId::new(symbol.to_string());
            let later = AgentId::new(format!("a{symbol}"));
            assert_eq!(leading.is_ok(), plain, "{symbol:?}");
            let inside = plain || matches!(symbol, '.' | '_' | '-');
            assert_eq!(later.is_ok(), inside, "{symbol:?}");
        }
    }

    #[test]
    fn a_name_shows_what_it_names() {
        let (epoch, ada) = (at(3), Author::Agent(start("ada", 2)));
        let ask = |by, key| {
            AskId {
                by,
                key: Key::new(key),
            }
            .to_string()
        };
        let shown = [
            task(3, 1).to_string(),
            at::<GangEpoch>(u64::MAX).to_string(),
            Barrier::new(epoch, at(4)).to_string(),
            Revision::new(epoch, 0).to_string(),
            ada.to_string(),
            ask(ada, 0),
            ask(Author::Operator { epoch }, 7),
            Units::new(5).to_string(),
        ];
        let greatest = "E18446744073709551615";
        let first = ["E3:T1", greatest, "E3:B4", "E3:0"];
        assert_eq!(shown[..4], first);
        let rest = ["E1:ada:g2", "E1:ada:g2#0", "E3:operator#7", "5"];
        assert_eq!(shown[4..], rest);
        assert_eq!(at::<GangEpoch>(u64::MAX).number(), NonZeroU64::MAX);
        assert_eq!(NonZeroU64::from(at::<GangEpoch>(9)).get(), 9);
        assert_eq!(u64::from(Units::from(0)), 0);
        assert!(task(1, 9) < task(1, 10) && task(1, 10) < task(2, 9));
    }

    #[test]
    fn the_longest_name_of_each_kind_is_read() {
        fn read<T: FromStr<Err = TextError> + fmt::Display>(longest: &str) {
            assert_eq!(longest.parse::<T>().unwrap().to_string(), longest);
            assert!((longest.to_owned() + "1").parse::<T>().is_err());
        }
        let (most, agent) = (u64::MAX, "a".repeat(128));
        read::<TaskId>(&format!("E{most}:T{most}"));
        read::<GangEpoch>(&format!("E{most}"));
        read::<Barrier>(&format!("E{most}:B{most}"));
        read::<Revision>(&format!("E{most}:{most}"));
        read::<Incarnation>(&format!("E{most}:{agent}:g{most}"));
    }

    #[test]
    fn a_name_has_one_spelling() {
        fn refused<T: FromStr<Err = TextError> + Debug>(like: &'static str, others: &[&str]) {
            assert!(like.parse::<T>().is_ok());
            // Around the name, before each number, and in the place of one.
            let mut wrong = vec![
                String::new(),
                like.to_owned() + &"0".repeat(200),
                like.replace(|c: char| c.is_ascii_digit(), &"0".repeat(1_000)),
                like.replace(|c: char| c.is_ascii_digit(), &"1".repeat(21)),
                "E".repeat(1_000) + like,
                format!(" {like}"),
                format!("{like} "),
                like.to_lowercase() + "x",
            ];
            for (at, digit) in like.char_indices().filter(|(_, c)| c.is_ascii_digit()) {
                let (before, after) = (&like[..at], &like[at + 1..]);
                for other in ["0", "+", "-", " ", "_"] {
                    wrong.push(format!("{before}{other}{digit}{after}"));
                }
                for other in ["", "x", "\u{661}", "18446744073709551616"] {
                    wrong.push(format!("{before}{other}{after}"));
                }
            }
            wrong.extend(others.iter().map(|&other| other.to_owned()));
            for raw in wrong {
                let error = raw.parse::<T>().unwrap_err();
                assert_eq!(error, TextError::NotAName { like }, "{raw:?}");
            }
        }
        refused::<TaskId>(
            "E1:T1",
            &[
                "E1:T0", "E0:T1", "E1:t1", "E1:B1", "E1:1", "E1", "T1", "E1:T1:T1",
            ],
        );
        refused::<GangEpoch>("E1", &["E0", "e1", "E1:"]);
        refused::<Barrier>(
            "E1:B1",
            &[
                "E1:B0", "E0:B1", "E1:1", "E1:W1", "E1", "B1", "E1:B1:B1", "E1;B1",
            ],
        );
        refused::<Revision>("E1:0", &["E0:0", "E1:W1", "E1:", "E1", "E1:0:0"]);
        refused::<Incarnation>(
            "E1:ada:g1",
            &[
                "E1:ada:g0",
                "E0:ada:g1",
                "E1:Ada:g1",
                "E1::g1",
                "E1:g1",
                "E1:ada",
                "E1:ada:1",
                "E1:a:b:g1",
                "ada",
            ],
        );
    }

    #[test]
    fn a_prompt_is_counted_in_bytes_and_kept_as_it_is() {
        let raw = "\u{feff}  do this\r\n\tthen that\0 \n";
        assert_eq!(Prompt::new(raw).unwrap().as_str(), raw);
        assert_eq!(Prompt::new(raw).unwrap().into_string(), raw);

        let longest = "\u{e9}".repeat(2_048);
        assert_eq!(Prompt::new(&longest).unwrap().as_str(), longest);
        let too_long = TextError::TooLong {
            len: 4_097,
            max: 4_096,
        };
        assert_eq!(Prompt::new(longest + "x"), Err(too_long));
        assert_eq!(Prompt::new(" ".repeat(4_096)), Err(TextError::Blank));
        assert_eq!(Prompt::new(" ".repeat(4_097)), Err(too_long));
    }

    #[test]
    fn a_text_in_which_nothing_shows_is_blank_as_a_title_and_as_a_prompt() {
        for blank in [
            "",
            " ",
            "\r\n\t",
            "\u{a0}\u{2003}\u{3000}\u{2028}",
            "\0\u{1b}",
            "\u{2800} ",
            "\u{200d}",
            " \u{fe0f}\u{200c}\n",
            "\u{200b}\u{feff}",
            "\u{e0041}\u{202e}",
            "\u{3164}",
        ] {
            assert_eq!(Prompt::new(blank), Err(TextError::Blank), "{blank:?}");
            assert_eq!(TaskTitle::new(blank), Err(TextError::Blank), "{blank:?}");
            assert_eq!(Answer::new(blank).unwrap().as_str(), blank);
            let shows = blank.to_owned() + ".";
            assert_eq!(Prompt::new(&shows).unwrap().as_str(), shows);
        }
    }

    #[test]
    fn a_title_is_one_line() {
        use TextError::{HiddenCharacter, NotOneLine, TooLong};
        let longest = "\u{e9}".repeat(128);
        // The last but one has the joiner of Persian, and the one before it a joiner and a selector of emoji.
        for raw in [
            " fix the build ",
            "a\u{a0}b",
            "\u{1f3f3}\u{fe0f}\u{200d}\u{1f308}",
            "\u{645}\u{6cc}\u{200c}\u{62e}\u{648}\u{627}\u{647}\u{645}",
            &longest,
        ] {
            assert_eq!(TaskTitle::new(raw).unwrap().as_str(), raw);
            assert_eq!(TaskTitle::new(raw).unwrap().into_string(), raw);
        }
        for (raw, error) in [
            ("a\n", NotOneLine),
            ("\ta", NotOneLine),
            ("a\0b", NotOneLine),
            ("\u{1b}[2Ja", NotOneLine),
            ("a\u{7f}", NotOneLine),
            ("a\u{85}b", NotOneLine),
            ("a\u{2028}b", NotOneLine),
            ("a\u{2029}b", NotOneLine),
            ("a\u{202e}b", HiddenCharacter),
            ("a\u{200b}", HiddenCharacter),
            ("a\u{200b}\n", NotOneLine),
            (&(longest.clone() + "\n"), TooLong { len: 257, max: 256 }),
        ] {
            assert_eq!(TaskTitle::new(raw), Err(error), "{raw:?}");
        }
    }

    /// Goes through all of Unicode, so nothing next to a range slips in or out with it.
    #[test]
    fn a_character_is_in_a_title_exactly_if_it_shows_or_is_needed() {
        let lines = [0..=0x1f, 0x7f..=0x9f, 0x2028..=0x2029];
        // `Default_Ignorable_Code_Point` as Unicode lists it, with the joiners and selectors cut out.
        let hidden = [
            0xad..=0xad,
            0x34f..=0x34f,
            0x61c..=0x61c,
            0x115f..=0x1160,
            0x17b4..=0x17b5,
            0x180e..=0x180e,
            0x200b..=0x200b,
            0x200e..=0x200f,
            0x202a..=0x202e,
            0x2060..=0x206f,
            0x3164..=0x3164,
            0xfeff..=0xfeff,
            0xffa0..=0xffa0,
            0xfff0..=0xfff8,
            0x1bca0..=0x1bca3,
            0x1d173..=0x1d17a,
            0xe0000..=0xe00ff,
            0xe01f0..=0xe0fff,
        ];
        // Joiners, and then selectors.
        let needed = [
            0x200c..=0x200d,
            0x180b..=0x180d,
            0x180f..=0x180f,
            0xfe00..=0xfe0f,
            0xe0100..=0xe01ef,
        ];
        for c in '\0'..=char::MAX {
            let is_in = |ranges: &[core::ops::RangeInclusive<u32>]| {
                ranges.iter().any(|range| range.contains(&u32::from(c)))
            };
            let error = if is_in(&lines) {
                Some(TextError::NotOneLine)
            } else if is_in(&hidden) {
                Some(TextError::HiddenCharacter)
            } else {
                None
            };
            assert_eq!(TaskTitle::new(format!("a{c}b")).err(), error, "{c:?}");
            let shows = error.is_none() && !c.is_whitespace() && c != '\u{2800}' && !is_in(&needed);
            let error = (!shows).then_some(TextError::Blank);
            assert_eq!(TaskTitle::new(format!(" {c}")).err(), error, "{c:?}");
            assert_eq!(Prompt::new(format!(" {c}")).err(), error, "{c:?}");
        }
    }

    #[test]
    fn a_text_that_is_given_away_is_not_copied() {
        let mut raw = String::with_capacity(100);
        raw.push_str("fix the build");
        let place = raw.as_ptr();
        let title = TaskTitle::try_from(raw).unwrap();
        let prompt = Prompt::try_from(title.into_string()).unwrap();
        let answer = Answer::try_from(prompt.into_string()).unwrap();
        let contents = Contents::try_from(answer.into_string().into_bytes()).unwrap();
        assert_eq!(contents.as_ref().as_ptr(), place);
        let bytes = contents.into_bytes();
        assert_eq!(bytes.as_ptr(), place);

        let two_lines = TaskTitle::try_from("a\nb".to_owned());
        assert_eq!(two_lines, Err(TextError::NotOneLine));
        assert_eq!(Prompt::try_from(String::new()), Err(TextError::Blank));
        let long = Answer::try_from("x".repeat(Answer::MAX_BYTES + 1));
        assert!(matches!(long, Err(TextError::TooLong { .. })));
        let long = Contents::try_from(vec![0; Contents::MAX_BYTES + 1]);
        assert!(matches!(long, Err(TextError::TooLong { .. })));
    }

    #[test]
    fn contents_are_any_text_and_may_be_none() {
        let longest = "\u{e9}".repeat(524_288).into_bytes();
        for raw in [&[][..], b"\0\xef\xbb\xbf\r\n ", &longest] {
            assert_eq!(Contents::new(raw).unwrap().as_ref(), raw);
            assert_eq!(Contents::new(raw).unwrap().into_bytes(), raw);
        }
        // Cut off, too long for what it says, half of a surrogate, and beyond Unicode.
        for raw in [
            &longest[1..],
            &longest[..longest.len() - 1],
            b"a\xff",
            b"\xc0\xaf",
            b"\xed\xa0\x80",
            b"\xf4\x90\x80\x80",
        ] {
            assert_eq!(Contents::new(raw), Err(TextError::NotUtf8));
            assert_eq!(Contents::try_from(raw.to_owned()), Err(TextError::NotUtf8));
        }
        // The length is looked at first, so that nobody makes it read more.
        let (len, max) = (1_048_577, 1_048_576);
        let error = TextError::TooLong { len, max };
        for last in [0, 0xff] {
            let raw = [&longest[..], &[last]].concat();
            assert_eq!(Contents::new(&raw), Err(error));
            assert_eq!(Contents::try_from(raw), Err(error));
        }
    }

    #[test]
    fn a_text_gives_its_bytes() {
        let raw = "f\u{fc}r alle";
        let title = TaskTitle::new(raw).unwrap();
        let prompt = Prompt::new(raw).unwrap();
        let answer = Answer::new(raw).unwrap();
        let contents = Contents::new(raw).unwrap();
        let bytes: [&[u8]; 4] = [
            title.as_ref(),
            prompt.as_ref(),
            answer.as_ref(),
            contents.as_ref(),
        ];
        assert_eq!(bytes, [raw.as_bytes(); 4]);
    }

    #[test]
    fn a_refused_text_is_not_in_the_error() {
        let long = "sk-proj-".repeat(20_000);
        for (error, text) in [
            (
                AgentId::new("SK-proj-a").unwrap_err(),
                "this is not a name like ada",
            ),
            (
                "sk-proj-a".parse::<Barrier>().unwrap_err(),
                "this is not a name like E1:B1",
            ),
            (
                AgentId::new(&long).unwrap_err(),
                "160000 bytes are more than the 128 allowed",
            ),
            (
                TaskTitle::new(&long).unwrap_err(),
                "160000 bytes are more than the 256 allowed",
            ),
            (
                Prompt::new(&long).unwrap_err(),
                "160000 bytes are more than the 4096 allowed",
            ),
            (
                Answer::new(&long).unwrap_err(),
                "160000 bytes are more than the 131072 allowed",
            ),
            (Prompt::new("").unwrap_err(), "nothing in the text shows"),
            (
                TaskTitle::new("sk-proj-a\nsk-proj-b").unwrap_err(),
                "the text is not one line without control characters",
            ),
            (
                TaskTitle::new("sk-proj-a\u{202e}b-jorp-ks").unwrap_err(),
                "the text has an invisible character that reorders or hides text",
            ),
            (
                Contents::new(b"sk-proj-a\xff").unwrap_err(),
                "the bytes are not UTF-8",
            ),
        ] {
            assert_eq!(error.to_string(), text);
            assert!(!format!("{error:?}").contains("proj"), "{error:?}");
        }
    }

    #[test]
    fn an_answer_may_be_empty_and_is_never_cut() {
        for raw in ["", " \n", "\u{feff}done\r\n\0"] {
            assert_eq!(Answer::new(raw).unwrap().as_str(), raw);
            assert_eq!(Answer::new(raw).unwrap().into_string(), raw);
        }
        let longest = "\u{e9}".repeat(65_536);
        assert_eq!(Answer::new(&longest).unwrap().as_str(), longest);
        let (len, max) = (131_073, 131_072);
        let error = TextError::TooLong { len, max };
        assert_eq!(Answer::new(longest + "x"), Err(error));
    }

    #[test]
    fn a_text_shows_only_its_length_and_in_a_parcel_not_even_that() {
        let title = TaskTitle::new("sk-proj-a").unwrap();
        let prompt = Prompt::new("sk-proj-ab").unwrap();
        let answer = Answer::new("sk-proj-abc").unwrap();
        let contents = Contents::new("sk-proj-abcd").unwrap();
        assert_eq!(
            format!("{title:?} {prompt:?} {answer:?} {contents:?}"),
            "TaskTitle(9 bytes) Prompt(10 bytes) Answer(11 bytes) Contents(12 bytes)"
        );
        let title = Parcel::new(Lineage::PRISTINE, title);
        assert_eq!(
            format!("{:?}", Command::Enqueue { title }),
            "Enqueue { title: Parcel(public, trusted, 0 source(s)) }"
        );

        // Nor does it show why there is no answer and what it cost, but the lineage it does. So that must not depend on
        // them.
        let unanswered = |lineage: Lineage, why, spent: Option<u64>| {
            let (by, key) = (Author::Agent(start("ada", 1)), Key::new(1));
            let why = Parcel::new(lineage, (why, spent.map(Units::new)));
            let ask = AskId { by, key };
            format!("{:?}", Change::Unanswered { ask, why })
        };
        let shown = [
            (Silence::NotSent, Some(0)),
            (Silence::Failed, None),
            (Silence::Unusable, Some(7)),
            (Silence::Late, Some(u64::MAX)),
        ]
        .map(|(why, spent)| unanswered(Lineage::TOP, why, spent));
        assert!(shown.iter().all(|other| *other == shown[0]), "{shown:?}");
        let other = unanswered(Lineage::PRISTINE, Silence::NotSent, Some(0));
        assert_ne!(other, shown[0]);
    }

    /// It is returned by value for every message.
    #[test]
    fn what_an_engine_replies_is_small() {
        assert!(size_of::<Result<Outcome, Unheard>>() <= 64);
    }

    #[test]
    fn whoever_misses_a_part_of_the_history_hears_where_to_go_on() {
        assert_eq!(
            Gap::new().to_string(),
            "the history cannot be followed from that point: \
             read the present state, and go on from the revision that comes with it"
        );
    }

    #[test]
    fn g4_only_a_start_a_task_or_a_history_is_over() {
        let (run, task) = (start("ada", 2), task(1, 3));
        let [first, second]: [GangEpoch; 2] = [1, 2].map(at);
        let barrier = Barrier::new(first, at(2));
        for (refusal, over, text) in [
            (
                Refusal::Ended { run: run.clone() },
                true,
                "start E1:ada:g2 is over",
            ),
            (
                Refusal::OtherHistory {
                    asked: first,
                    now: second,
                },
                true,
                "this names something of E1, and the gang is in E2",
            ),
            (
                Refusal::OtherHistory {
                    asked: second,
                    now: first,
                },
                false,
                "this names something of E2, and the gang is in E1",
            ),
            (
                Refusal::NotLeased { task },
                false,
                "the lease of E1:T3 does not cover that place",
            ),
            (
                Refusal::Held { task },
                false,
                "part of it is leased for E1:T3",
            ),
            (
                Refusal::Quarantined { barrier },
                false,
                "a write there may be half done, and E1:B2 shuts it until the operator has looked",
            ),
            (Refusal::Busy, false, "a write there is under way"),
            (
                Refusal::Changed,
                false,
                "the file may have changed since it was read, so read it again",
            ),
            (Refusal::NotYours, false, "this is not for whoever asked"),
            (Refusal::Unknown, false, "no such start, task, or barrier"),
            (
                Refusal::NotNow { task },
                false,
                "E1:T3 is not in a state for this",
            ),
            (Refusal::Finished { task }, true, "E1:T3 is over"),
            (Refusal::Full, false, "no room for more"),
            (
                Refusal::Spent,
                false,
                "this may cost more than is left of the budget",
            ),
            (Refusal::Unsupported, false, "the engine cannot do this"),
        ] {
            assert_eq!(refusal.is_over(), over, "{text}");
            assert_eq!(refusal.to_string(), text);
        }
        let (key, highest) = (Key::new(5), Key::new(9));
        for (unheard, over, text) in [
            (
                Unheard::Ended { run: run.clone() },
                true,
                "start E1:ada:g2 is over",
            ),
            (
                Unheard::OtherHistory {
                    asked: first,
                    now: second,
                },
                true,
                "this was asked of E1, and the gang is in E2",
            ),
            (
                Unheard::OtherHistory {
                    asked: second,
                    now: first,
                },
                false,
                "this was asked of E2, and the gang is in E1",
            ),
            (
                Unheard::Unknown { run },
                false,
                "there is no start E1:ada:g2 yet",
            ),
            (
                Unheard::NotYours,
                false,
                "whoever sent this may not do so, or not for its author",
            ),
            (
                Unheard::KeyReused { key },
                false,
                "key 5 stands for another command",
            ),
            (
                Unheard::KeySpent { key, highest },
                false,
                "key 5 is spent, and the highest one used is 9",
            ),
            (
                Unheard::Unused { key },
                false,
                "nothing has come under key 5 yet",
            ),
        ] {
            assert_eq!(unheard.is_over(), over, "{text}");
            assert_eq!(unheard.to_string(), text);
        }
        // Nor is a history over that is still the current one, even if an engine says this by mistake.
        let (asked, now) = (first, first);
        assert!(!Refusal::OtherHistory { asked, now }.is_over());
        assert!(!Unheard::OtherHistory { asked, now }.is_over());
    }

    /// The two grammars, written without a look at how either is decided.
    fn is_principal(raw: &str) -> bool {
        let symbols = "ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789._:@/-";
        (1..=128).contains(&raw.chars().count()) && raw.chars().all(|c| symbols.contains(c))
    }

    fn is_agent(raw: &str) -> bool {
        let foreign = |c: char| c.is_uppercase() || ":@/".contains(c);
        is_principal(raw) && !raw.contains(foreign) && !raw.starts_with(['.', '_', '-'])
    }

    /// Any text, text of either alphabet about as long as allowed, and a name with one symbol changed.
    fn names() -> impl Strategy<Value = String> {
        let lengths = || select(vec![0, 1, 2, 127, 128, 129, 130]);
        let of = |symbols: &'static str| {
            let symbols: Vec<char> = symbols.chars().collect();
            lengths().prop_flat_map(move |length| {
                collection::vec(select(symbols.clone()), length)
                    .prop_map(|chosen| chosen.into_iter().collect::<String>())
            })
        };
        prop_oneof![
            any::<String>(),
            of("abyz0189._-"),
            of("aAzZ09._-:@/"),
            "[a-z0-9][a-z0-9._-]{0,127}",
            ("[a-z0-9]{0,8}", any::<char>(), "[a-z0-9]{0,8}")
                .prop_map(|(before, odd, after)| format!("{before}{odd}{after}")),
        ]
    }

    /// Any text, blank text, and text about as long as one of the limits, whose symbols have one to four bytes.
    fn texts() -> impl Strategy<Value = String> {
        let symbols = select(vec!["x", "\u{e9}", "\u{2003}", "\u{1f43a}", " "]);
        prop_oneof![
            any::<String>(),
            "[ \t\r\n\u{a0}\u{2003}]{0,8}",
            "[ \u{200c}\u{200d}\u{fe0f}\u{200b}\0]{0,4}",
            "[a\n\u{200d}\u{ad}\u{202e}\u{200b}\u{e0041}]{0,4}",
            (
                symbols,
                select(vec![250, 4_090, 131_066]),
                0..=10_usize,
                "[a \n]{0,3}"
            )
                .prop_map(|(symbol, near, more, rest)| symbol
                    .repeat((near + more) / symbol.len())
                    + &rest),
        ]
    }

    fn starts() -> impl Strategy<Value = (u64, &'static str, u64)> {
        (1..3_u64, select(vec!["ada", "bea"]), 1..3_u64)
    }

    /// Numbers that differ by little, among them the greatest.
    fn numbers() -> impl Strategy<Value = u64> {
        prop_oneof![1..4_u64, u64::MAX - 2..=u64::MAX]
    }

    /// Reads what was shown, and shows what was read.
    fn both_ways<T>(name: &T, near: &str) -> Result<(), TestCaseError>
    where
        T: FromStr<Err = TextError> + Display + Debug + PartialEq,
    {
        let read = name.to_string().parse::<T>();
        prop_assert_eq!(read.as_ref(), Ok(name));
        if let Ok(read) = near.parse::<T>() {
            prop_assert_eq!(read.to_string(), near);
        }
        Ok(())
    }

    proptest! {
        #[test]
        fn g1_an_agent_is_a_principal_of_the_same_name(raw in names()) {
            let principal = PrincipalId::new(&raw);
            prop_assert_eq!(principal.is_ok(), is_principal(&raw));
            let agent = AgentId::new(&raw);
            prop_assert_eq!(raw.parse::<AgentId>(), agent.clone());
            prop_assert_eq!(agent.is_ok(), is_agent(&raw));
            if let Ok(agent) = agent {
                prop_assert_eq!(agent.as_str(), &raw);
                prop_assert_eq!(Some(agent.principal()), principal.as_ref().ok());
                prop_assert_eq!(Ok(PrincipalId::from(agent)), principal);
            }
        }

        #[test]
        fn g2_a_start_is_its_epoch_agent_and_generation(a in starts(), b in starts()) {
            let name = |(epoch, name, generation)| {
                Incarnation::new(at(epoch), agent(name), at(generation))
            };
            let (one, other) = (name(a), name(b));
            prop_assert_eq!(one == other, a == b);
            prop_assert_eq!(one.cmp(&other), a.cmp(&b));
            let parts = (one.epoch().number().get(), one.agent().as_str(), one.generation().get());
            prop_assert_eq!(parts, a);
        }

        #[test]
        fn g3_a_text_is_kept_byte_for_byte_or_refused(raw in texts()) {
            let too_long = |max| TextError::TooLong { len: raw.len(), max };
            let is_control = |c| matches!(c, '\0'..='\x1f' | '\x7f'..='\u{9f}');
            let is_blank = raw.chars().all(|c| {
                c.is_whitespace() || is_control(c) || c == '\u{2800}' || is_ignorable(c)
            });
            let expected = if raw.len() > 4_096 {
                Err(too_long(4_096))
            } else if is_blank {
                Err(TextError::Blank)
            } else {
                Ok(raw.clone())
            };
            let prompt = Prompt::new(&raw);
            let kept = prompt.as_ref().map(|prompt| prompt.as_str().to_owned());
            prop_assert_eq!(kept.map_err(|error| *error), expected.clone());
            prop_assert_eq!(prompt.map(Prompt::into_string), expected.clone());
            prop_assert_eq!(Prompt::try_from(raw.clone()).map(Prompt::into_string), expected);

            let expected = if raw.len() > 256 {
                Err(too_long(256))
            } else if is_blank {
                Err(TextError::Blank)
            } else if raw.chars().any(|c| is_control(c) || matches!(c, '\u{2028}' | '\u{2029}')) {
                Err(TextError::NotOneLine)
            } else if raw.contains(|c| is_ignorable(c) && !is_joiner_or_selector(c)) {
                Err(TextError::HiddenCharacter)
            } else {
                Ok(raw.clone())
            };
            prop_assert_eq!(TaskTitle::new(&raw).map(TaskTitle::into_string), expected);

            let expected = if raw.len() > 131_072 {
                Err(too_long(131_072))
            } else {
                Ok(raw.clone())
            };
            prop_assert_eq!(Answer::new(&raw).map(Answer::into_string), expected);

            let contents = Contents::new(&raw).map(Contents::into_bytes);
            prop_assert_eq!(contents, Ok(raw.into_bytes()));
        }

        #[test]
        fn g3_contents_are_what_a_string_can_be(
            raw in prop_oneof![
                collection::vec(any::<u8>(), 0..8),
                // Any of these next to each other, so that some fit and some do not.
                collection::vec(select(b"a\xc3\xa9\xe2\x82\xac\xf0\x9f\x90\xba".to_vec()), 0..8),
                texts().prop_map(String::into_bytes),
            ],
        ) {
            let text = String::from_utf8(raw.clone()).map_err(|_| TextError::NotUtf8);
            let expected = text.map(String::into_bytes);
            prop_assert_eq!(Contents::new(&raw).map(Contents::into_bytes), expected.clone());
            prop_assert_eq!(Contents::try_from(raw).map(Contents::into_bytes), expected);
        }

        /// What is shown is the same for every text of that length, so it tells nothing else about it.
        #[test]
        fn g5_what_was_written_does_not_show(raw in texts()) {
            fn all(word: impl fmt::Debug) -> String {
                format!("{word:?} {word:#?}")
            }
            fn closed<T: Clone>(text: &T) -> Parcel<T> {
                Parcel::new(Lineage::TOP, text.clone())
            }
            let run = start("ada", 1);
            let ask = AskId { by: Author::Agent(run.clone()), key: Key::new(1) };
            let entry = |change| all(Entry::new(Revision::new(run.epoch(), 1), change));
            // The command by itself, and in an entry.
            let asked = |command: Command| {
                let (ask, outcome) = (ask.clone(), Err(Refusal::Busy));
                all(&command) + &entry(Change::Asked { ask, command, outcome })
            };
            let shown = |text: &str| {
                let title = TaskTitle::new(text).map(|title| {
                    all(&title) + &asked(Command::Enqueue { title: closed(&title) })
                });
                let prompt = Prompt::new(text).map(|prompt| {
                    let (to, task, most) = (run.clone(), None, Units::new(1));
                    let note = Command::Note { to: to.clone(), task, text: closed(&prompt) };
                    let say = Command::Say { to, task, prompt: closed(&prompt), most };
                    all(&prompt) + &asked(say) + &asked(note)
                });
                let answer = Answer::new(text).map(|answer| {
                    let spent = Some(Units::new(answer.as_str().len() as u64));
                    let (ask, said) = (ask.clone(), closed(&(answer.clone(), spent)));
                    all(&answer) + &entry(Change::Answered { ask, said })
                });
                let contents = Contents::new(text).map(|shown| {
                    let place = ScopePath::new("src/lib.rs").unwrap();
                    let (task, seen, contents) = (task(1, 1), None, closed(&shown));
                    all(&shown) + &asked(Command::Write { task, place, seen, contents })
                });
                all((title, prompt, answer, contents))
            };
            // Why a text is refused does show, so the other one has the same thing wrong with it.
            let (first, rest) = match TaskTitle::new(&raw) {
                _ if Prompt::new(&raw) == Err(TextError::Blank) => ("", " "),
                Err(TextError::NotOneLine) => ("x", "\0"),
                Err(TextError::HiddenCharacter) => ("\u{ad}", "x"),
                _ => ("", "x"),
            };
            let other = first.to_owned() + &rest.repeat(raw.len() - first.len());
            prop_assert_eq!(shown(&raw), shown(&other));
        }

        #[test]
        fn g9_a_revision_is_ordered_by_epoch_first(a in (numbers(), numbers()), b in (numbers(), numbers())) {
            // It may be 0.
            let (a, b) = ((a.0, a.1 - 1), (b.0, b.1 - 1));
            let revision = |(epoch, count)| Revision::new(at(epoch), count);
            prop_assert_eq!(revision(a).cmp(&revision(b)), a.cmp(&b));
            prop_assert_eq!((revision(a).epoch().number().get(), revision(a).count()), a);
        }

        #[test]
        fn g10_a_name_is_read_as_it_is_shown_and_in_no_other_way(
            (epoch, number) in (numbers(), numbers()),
            name in "[a-z0-9][a-z0-9._-]{0,127}",
            near in "E[01+ ]{0,3}(:(T|B|g|)[01+ ]{0,3}|:[aA:]{0,2}:g[01+ ]{0,2})?",
        ) {
            both_ways(&TaskId::new(at(epoch), at(number)), &near)?;
            both_ways(&at::<GangEpoch>(epoch), &near)?;
            both_ways(&Barrier::new(at(epoch), at(number)), &near)?;
            both_ways(&Revision::new(at(epoch), number - 1), &near)?;
            both_ways(&Incarnation::new(at(epoch), agent(&name), at(number)), &near)?;
        }
    }
}
