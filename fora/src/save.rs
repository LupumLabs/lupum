//! What a station holds that its disk may not, and the only way from there to the network.
//!
//! A write mints an identity, and a crash that forgets the write lets it be minted again. So no frame
//! may speak for what is not on disk. [`Saving`] lends out the bytes to write and borrows the station
//! until they are written, and only [`Saving::done`] gives the station's news to ship. [`Saved`]
//! speaks for the whole board, and there is none while anything is unsaved.

use alloc::collections::BTreeSet;
use alloc::sync::Arc;
use alloc::vec::Vec;
use core::fmt;
use core::num::NonZeroU32;
use core::sync::atomic::{AtomicBool, Ordering};

use minerva::metis::Dot;
use rhapsody::domain::{DotRuns, Told};

use crate::beacon::Beacon;
use crate::board::Board;
use crate::causal::Preview;
use crate::delta::Delta;
use crate::journal;
use crate::limits::Refusal;

/// The dots whose standing changed since the last save, and what the next news says.
///
/// Records stay on the board, and a dot that died costs at most a span. So this stays within what the
/// ceilings of the board allow, even if nothing is ever saved.
pub(crate) struct Unsaved {
    /// What became live or gone, whoever made it so.
    changed: DotRuns,
    /// Those of them that are live.
    live: BTreeSet<Dot>,
    /// What the next news says: what this station changed itself, and the mail that its new read marks
    /// leave out because it is gone here, whoever retired it.
    news: DotRuns,
    /// Entries will not do: the files may end in part of one, or were never synced.
    is_whole_due: bool,
    /// Cached beacon for the current saved board state, cleared on any causal mutation.
    cached_beacon: Option<Beacon>,
    /// Set once a caller requests a beacon so subsequent `Saving::done` calls refresh
    /// `cached_beacon` automatically without charging write-only stations.
    warm_beacon: AtomicBool,
}

impl Clone for Unsaved {
    fn clone(&self) -> Self {
        Self {
            changed: self.changed.clone(),
            live: self.live.clone(),
            news: self.news.clone(),
            is_whole_due: self.is_whole_due,
            cached_beacon: self.cached_beacon.clone(),
            warm_beacon: AtomicBool::new(self.warm_beacon.load(Ordering::Relaxed)),
        }
    }
}

impl fmt::Debug for Unsaved {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Unsaved")
            .field("changed", &self.changed)
            .field("live", &self.live)
            .field("news", &self.news)
            .field("is_whole_due", &self.is_whole_due)
            .field("has_cached_beacon", &self.cached_beacon.is_some())
            .finish()
    }
}

impl PartialEq for Unsaved {
    fn eq(&self, other: &Self) -> bool {
        self.changed == other.changed
            && self.live == other.live
            && self.news == other.news
            && self.is_whole_due == other.is_whole_due
    }
}

impl Eq for Unsaved {}

impl Unsaved {
    /// For a station just opened, whose files prove nothing yet.
    pub(crate) fn new() -> Self {
        Self {
            is_whole_due: true,
            ..Self::nothing()
        }
    }

    fn nothing() -> Self {
        Self {
            changed: DotRuns::new(),
            live: BTreeSet::new(),
            news: DotRuns::new(),
            is_whole_due: false,
            cached_beacon: None,
            warm_beacon: AtomicBool::new(false),
        }
    }

    /// Takes note of a change that is about to be made here. Work follows the change alone.
    pub(crate) fn heard(&mut self, change: &Preview<'_>) {
        let mut mutated = !change.learned().is_empty();
        self.changed.extend(change.learned());
        for (dot, _) in change.removed() {
            mutated = true;
            self.changed.insert(dot.into());
            let _ = self.live.remove(&dot);
        }
        for (dot, _) in change.added() {
            mutated = true;
            let _ = self.live.insert(dot);
        }
        if mutated {
            self.cached_beacon = None;
        }
    }

    /// Puts mail that is `gone` here in the news, beside the read mark just written that leaves it out.
    pub(crate) fn tell(&mut self, gone: &DotRuns) {
        self.news.extend(gone);
        self.trim();
    }

    /// As [`heard`](Self::heard), of a change that this station makes itself.
    pub(crate) fn wrote(&mut self, change: &Preview<'_>) {
        self.heard(change);
        self.news.extend(change.learned());
        for (dot, _) in change.removed() {
            self.news.insert(dot.into());
        }
        self.trim();
    }

    /// No ceiling counts the pieces where stations retire a mailbox by turns. So past this only records
    /// are told, and the next answer brings the removals. At most one piece for each live dot is left, so
    /// the next time is hundreds of pieces away, and they pay for it.
    fn trim(&mut self) {
        const FEW: usize = 1_024;
        if self.news.run_count() > 2 * self.live.len() + FEW {
            let live = self.live.iter().copied();
            self.news = live.filter(|dot| self.news.contains(*dot)).collect();
        }
    }

    /// What `board` says now of `dots`. Each of them has changed or is gone.
    fn told(&self, dots: &DotRuns, board: &Board) -> Delta {
        let board_id = board.board_id();
        if dots.is_empty() {
            return Delta::empty(board_id);
        }
        let live = self.live.iter().filter(|dot| dots.contains(**dot));
        let record = |&dot| Some((dot, Told::Live(Arc::clone(board.record(dot)?))));
        let claims = live.filter_map(record).collect();
        Delta::from_parts(board_id, dots.clone(), claims).under(board.horizon())
    }

    /// See [`Station::save`](crate::Station::save).
    pub(crate) fn save<'a>(&'a mut self, board: &'a Board) -> Save<'a> {
        if self.is_whole_due {
            return Save::Snapshot(self.snapshot(board));
        }
        if self.changed.is_empty() {
            return Save::Nothing;
        }
        // Before anyone has the bytes, since whoever takes them may never come back to tell.
        self.is_whole_due = true;
        Save::Entry(Saving {
            bytes: journal::entry(&self.told(&self.changed, board)),
            board,
            unsaved: self,
        })
    }

    /// See [`Station::snapshot`](crate::Station::snapshot).
    pub(crate) fn snapshot<'a>(&'a mut self, board: &'a Board) -> Saving<'a> {
        self.is_whole_due = true;
        Saving {
            bytes: board.snapshot(),
            board,
            unsaved: self,
        }
    }

    /// See [`Station::saved`](crate::Station::saved).
    pub(crate) fn saved<'a>(&'a self, id: NonZeroU32, board: &'a Board) -> Option<Saved<'a>> {
        (!self.is_whole_due && self.changed.is_empty()).then_some(Saved {
            id,
            board,
            unsaved: self,
        })
    }

    /// See [`Station::beacon`](crate::Station::beacon).
    pub(crate) fn beacon(&mut self, board: &Board) -> Option<&Beacon> {
        if self.is_whole_due || !self.changed.is_empty() {
            return None;
        }
        self.warm_beacon.store(true, Ordering::Relaxed);
        Some(self.cached_beacon.get_or_insert_with(|| board.beacon()))
    }
}

/// What it takes to put on disk all that a station holds. [`Station::save`](crate::Station::save) says
/// which.
///
/// ```
/// use fora::{Delta, Save, Station};
///
/// /// The files of one station.
/// trait Disk {
///     fn is_outgrown_by(&self, more: usize) -> bool;
///     fn append(&mut self, entry: &[u8]) -> std::io::Result<()>;
///     fn replace(&mut self, snapshot: &[u8]) -> std::io::Result<()>;
/// }
///
/// /// Returns the news to ship.
/// fn save(station: &mut Station, disk: &mut impl Disk) -> std::io::Result<Delta> {
///     let whole = match station.save() {
///         Save::Nothing => return Ok(Delta::empty(station.board_id())),
///         Save::Entry(entry) if !disk.is_outgrown_by(entry.bytes().len()) => {
///             disk.append(entry.bytes())?;
///             return Ok(entry.done());
///         }
///         Save::Entry(entry) => entry.into_snapshot(),
///         Save::Snapshot(whole) => whole,
///     };
///     disk.replace(whole.bytes())?;
///     Ok(whole.done())
/// }
/// ```
#[derive(Debug)]
#[must_use = "after a save that was taken and not `done`, only a snapshot will do"]
pub enum Save<'a> {
    /// The disk has it all, and there is no news.
    Nothing,
    /// All that is unsaved, to append to the [`Journal`](crate::Journal).
    Entry(Saving<'a>),
    /// The whole board, to replace the last snapshot. Empty the journal after that, and only then call
    /// [`done`](Saving::done). Nothing less will do, since the files may end in part of an entry, or were
    /// never synced.
    Snapshot(Saving<'a>),
}

/// Bytes on their way to disk. Their station can do nothing else meanwhile.
///
/// Write them, sync them, and call [`done`](Self::done). If that fails, drop this. What the station
/// wrote then stands in memory and leaves with the next save that works, so do not repeat it. As the
/// files may hold any part of the bytes, that save will be a [`snapshot`](Save::Snapshot), even where
/// this was dropped by a panic or was never dropped at all.
///
/// Nothing can be written that the bytes would lack:
///
/// ```compile_fail,E0499
/// # use fora::{Draft, Refusal, Station};
/// fn too_late(station: &mut Station, draft: Draft) -> Result<(), Refusal> {
///     let saving = station.snapshot();
///     station.send(0, draft)?; // not in `saving.bytes()`
///     let _news = saving.done();
///     Ok(())
/// }
/// ```
#[must_use = "write and sync these bytes, then call `done`"]
pub struct Saving<'a> {
    bytes: Vec<u8>,
    board: &'a Board,
    unsaved: &'a mut Unsaved,
}

/// Neither the bytes nor the board, which hold everyone's mail.
impl fmt::Debug for Saving<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let mut saving = f.debug_struct("Saving");
        saving.field("len", &self.bytes.len());
        saving.finish_non_exhaustive()
    }
}

impl Saving<'_> {
    /// What to write, and never empty.
    ///
    /// It is for the disk alone. An entry holds a frame that a peer would take, so let nothing of it
    /// leave before [`done`](Self::done).
    #[must_use]
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    /// The whole board in place of an entry, for a journal that has outgrown its snapshot. Write it as a
    /// [`Save::Snapshot`].
    pub fn into_snapshot(self) -> Self {
        Self {
            bytes: self.board.snapshot(),
            ..self
        }
    }

    /// Promises that the bytes would outlast a power cut. Returns the news, ready to ship: all that
    /// this station wrote or removed since the last time.
    ///
    /// Of what it only heard, one thing is among it: the end of mail that a new read mark leaves out. So
    /// where the news arrives whole, what was read stays read. Where more than a thousand scattered
    /// removals wait for one save, any or all of them can be left to the next [answer](Saved::owed) to a
    /// beacon.
    ///
    /// The crate cannot check the promise. A host that keeps nothing can give it at once, if it never
    /// uses its station id again.
    pub fn done(self) -> Delta {
        let news = self.unsaved.told(&self.unsaved.news, self.board);
        let warm = self.unsaved.warm_beacon.load(Ordering::Relaxed);
        let cached = if warm {
            self.unsaved
                .cached_beacon
                .take()
                .or_else(|| Some(self.board.beacon()))
        } else {
            None
        };
        *self.unsaved = Unsaved {
            cached_beacon: cached,
            warm_beacon: AtomicBool::new(warm),
            ..Unsaved::nothing()
        };
        news
    }
}

/// A board all of which is on disk, and what it has to say to peers.
#[derive(Clone, Copy)]
pub struct Saved<'a> {
    id: NonZeroU32,
    board: &'a Board,
    unsaved: &'a Unsaved,
}

/// Not the board, as for [`Saving`].
impl fmt::Debug for Saved<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Saved").finish_non_exhaustive()
    }
}

impl Saved<'_> {
    /// Summarizes the board so a peer can compute what is missing via [`owed`](Self::owed).
    ///
    /// Always fits within [`Limits::max_frame_bytes`](crate::Limits::max_frame_bytes), whatever the
    /// board holds. The more gaps there are, the less a beacon can say of what was seen, and the more
    /// a peer whose board differs repeats of what lies near the difference.
    ///
    /// Reuses the cached beacon in O(1) when unchanged since the last save. For zero-clone borrow
    /// reuse across quiet ticks, prefer [`Station::beacon`](crate::Station::beacon).
    #[must_use]
    pub fn beacon(&self) -> Beacon {
        if let Some(cached) = &self.unsaved.cached_beacon {
            return cached.clone();
        }
        self.unsaved.warm_beacon.store(true, Ordering::Relaxed);
        self.board.beacon()
    }

    /// Computes everything the beacon's sender needs to reach at least this board's state.
    ///
    /// Absorbing every frame of the returned delta repairs any loss in a single round trip. What the
    /// peer refuses at one of its [`Limits`](crate::Limits) it is owed again. Returns an empty delta
    /// when both boards already agree.
    ///
    /// # Errors
    ///
    /// Returns [`Refusal::WrongBoard`] if `peer` belongs to a different board.
    pub fn owed(&self, peer: &Beacon) -> Result<Delta, Refusal> {
        self.board.owed(peer)
    }

    /// Computes everything the beacon's sender is missing among writes authored by this station
    /// alone.
    ///
    /// Every live claim, withheld conflict probe, and retired run in the returned delta belongs
    /// strictly to this station's ID. Use this when answering a hub or peer that enforces a
    /// direct-origin (non-relay) policy: edge peers and hubs converge in either sync order without
    /// leaking foreign withheld probes, foreign retirements, or foreign live records.
    ///
    /// # Errors
    ///
    /// Returns [`Refusal::WrongBoard`] if `peer` belongs to a different board.
    pub fn owed_authored(&self, peer: &Beacon) -> Result<Delta, Refusal> {
        self.board.owed_authored(self.id, peer)
    }
}

#[cfg(test)]
mod tests {
    use alloc::vec;

    use super::*;
    use crate::{Address, BoardId, Draft, Limits, MessageId, Station, Topic};

    fn send(peer: &mut Station) -> (Dot, Delta) {
        let draft = Draft {
            to: Address::new("inbox").unwrap(),
            from: Address::new("tester").unwrap(),
            topic: Topic::new("t").unwrap(),
            kind: 0,
            reply: None,
            body: vec![],
        };
        let id = peer.send(0, draft).unwrap().id;
        (id.dot(), news(peer))
    }

    fn news(peer: &mut Station) -> Delta {
        let Save::Entry(entry) = peer.save() else {
            panic!("no entry");
        };
        entry.done()
    }

    fn retire(peer: &mut Station, dot: Dot) -> Delta {
        peer.retire([MessageId(dot)]).unwrap();
        news(peer)
    }

    #[test]
    fn a_message_that_comes_and_goes_leaves_no_more_than_a_span() {
        let mut peer =
            Station::new(BoardId::ZERO, 2.try_into().unwrap(), &Limits::default()).unwrap();
        let _ = peer.snapshot().done();
        let mut board = Board::new(BoardId::ZERO, &Limits::default()).unwrap();
        let mut unsaved = Unsaved::nothing();
        for _ in 0..100 {
            let (dot, sent) = send(&mut peer);
            let _ = board.absorb(&sent, |change| unsaved.heard(change)).unwrap();
            assert_eq!(unsaved.live, BTreeSet::from([dot]));
            let ack = retire(&mut peer, dot);
            let _ = board.absorb(&ack, |change| unsaved.heard(change)).unwrap();
            assert!(unsaved.live.is_empty() && unsaved.news.is_empty());
            assert_eq!(unsaved.changed.run_count(), 1);
        }
    }

    /// Two boards retire a mailbox by turns, one message each, and nothing is saved.
    #[test]
    fn what_a_station_wrote_stays_in_few_pieces_and_is_rarely_trimmed() {
        let limits = Limits {
            max_messages_per_box: 7_000,
            max_read_runs: 7_000,
            max_total_messages: 7_000,
            ..Limits::default()
        };
        let mut peer = Station::new(BoardId::ZERO, 2.try_into().unwrap(), &limits).unwrap();
        let _ = peer.snapshot().done();
        let mut board = Board::new(BoardId::ZERO, &limits).unwrap();
        let mut unsaved = Unsaved::nothing();
        let sent: Vec<_> = (0..7_000).map(|_| send(&mut peer)).collect();
        for (_, delta) in &sent {
            let _ = board.absorb(delta, |_| {}).unwrap();
        }
        let (mut most, mut trims) = (0, 0);
        for pair in sent.chunks(2) {
            let before = unsaved.news.run_count();
            board
                .retire([pair[0].0], |change| unsaved.wrote(change))
                .unwrap();
            let after = unsaved.news.run_count();
            trims += usize::from(after < before);
            most = most.max(after);
            let ack = retire(&mut peer, pair[1].0);
            let _ = board.absorb(&ack, |change| unsaved.heard(change)).unwrap();
        }
        // It retired 3500.
        assert_eq!((unsaved.changed.run_count(), most, trims), (1, 1_024, 3));
    }

    #[test]
    fn beacon_cache_warms_invalidates_and_preserves_station_equality() {
        let mut a = Station::new(BoardId::ZERO, 1.try_into().unwrap(), &Limits::default()).unwrap();
        let mut a2 =
            Station::new(BoardId::ZERO, 1.try_into().unwrap(), &Limits::default()).unwrap();
        let mut b = Station::new(BoardId::ZERO, 2.try_into().unwrap(), &Limits::default()).unwrap();
        assert!(a.beacon().is_none(), "unsaved station yields no beacon");

        let _ = a.snapshot().done();
        let _ = a2.snapshot().done();
        let _ = b.snapshot().done();
        let first = a.beacon().expect("saved").clone();
        assert_eq!(a, a2, "beacon cache must not affect Station equality");
        assert_eq!(a.saved().unwrap().beacon(), first);

        // Sending invalidates cache and hides beacon until saved.
        let (dot, delta) = send(&mut a);
        let after_send = a.beacon().expect("saved after send").clone();
        assert_ne!(after_send, first);
        assert_eq!(after_send, a.board().beacon());

        // Aborted batch must not invalidate the cached beacon.
        {
            let mut batch = a.batch();
            batch.retire([MessageId(dot)]).unwrap();
        }
        assert_eq!(a.beacon().expect("still saved"), &after_send);

        // Absorbing the same delta into b warms and matches a's beacon after save.
        let _ = b.absorb(0, &delta).unwrap();
        assert!(b.beacon().is_none());
        let _ = news(&mut b);
        assert_eq!(b.beacon().unwrap(), &after_send);

        // Re-absorbing a duplicate delta leaves the cached beacon intact.
        let _ = b.absorb(0, &delta).unwrap();
        assert_eq!(b.beacon().unwrap(), &after_send);
    }
}
