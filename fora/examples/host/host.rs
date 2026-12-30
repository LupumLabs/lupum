//! The host itself.

use std::collections::BTreeMap;
use std::error::Error;
use std::hash::{BuildHasher, BuildHasherDefault, DefaultHasher, Hash};
use std::io::{self, ErrorKind, Read, Write};
use std::mem;
use std::net::SocketAddr;
use std::num::{NonZeroU32, NonZeroU64, NonZeroUsize};
use std::path::{Path, PathBuf};
#[cfg(not(test))]
use std::{
    fs::{self, File, OpenOptions},
    net::UdpSocket,
    os::unix::fs::FileExt,
};

use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};
use fora::{
    Absorbed, Address, Batch, Beacon, BoardId, Delta, Dot, Draft, Frame, Glance, Journal, Limits,
    MessageId, Refusal, Save, Station, Subject,
};

// For the tests alone, which cut the power of a disk of their own. A copy can leave it out.
#[cfg(test)]
use crate::sim::{self as fs, File, OpenOptions, UdpSocket};

pub type Outcome<T> = Result<T, Box<dyn Error>>;

/// Bytes of delta frames in one answer, or one frame if that is longer. Envelopes and a beacon come on
/// top. A larger answer ends a long repair in fewer beats, but takes more memory, and more of it is lost
/// where a peer's socket is full.
pub const ANSWER: usize = 1 << 16;

/// Peers that hear each beacon. All who hear it may answer, and with more or less the same, so in a large
/// fleet the more hear it, the more is said for nothing.
pub const HEARERS: usize = 4;

/// A station's snapshot on disk, and a journal of what followed it. One process at a time holds it.
pub struct Disk {
    folder: PathBuf,
    /// Bytes in the snapshot.
    snapshot: u64,
    /// Bytes of whole, synced entries in the journal. What lies past them is debris.
    journal: u64,
    /// What the last run on this folder was numbered, or 0 before the first.
    run: u64,
    /// Two writers under one station id would mint the same identity.
    _held: File,
}

impl Disk {
    /// Claims a new folder for a station that has never run.
    fn create(folder: &Path) -> io::Result<Self> {
        fs::create_dir(folder)?;
        // First of all: a station that shipped must not lose its folder, and be enrolled again.
        File::open(folder.join(".."))?.sync_all()?;
        Self::open(folder)
    }

    pub fn open(folder: &Path) -> io::Result<Self> {
        let held = OpenOptions::new()
            .create(true)
            .truncate(false)
            .write(true)
            .open(folder.join("lock"))?;
        held.try_lock()?;
        Ok(Self {
            folder: folder.to_owned(),
            snapshot: 0,
            journal: 0,
            run: 0,
            _held: held,
        })
    }

    /// The snapshot and the journal. Either file missing is an error: it held writes. So is a missing
    /// number, without which peers would take this station's datagrams for old ones.
    fn load(&mut self) -> io::Result<(Vec<u8>, Vec<u8>)> {
        let read = |name| fs::read(self.folder.join(name));
        let run = read("run")?;
        let run = run.try_into().map_err(|_| ErrorKind::InvalidData)?;
        self.run = u64::from_be_bytes(run);
        Ok((read("board")?, read("journal")?))
    }

    /// Numbers a new run above every one before, and returns the number once it is there to stay.
    ///
    /// It takes the time if that is higher. A folder restored from a backup holds an old number, and
    /// peers must still hear its station, or none would tell it what it has lost.
    fn begin(&mut self, now: u64) -> io::Result<u64> {
        let next = self.run.checked_add(1).ok_or(ErrorKind::InvalidData)?;
        self.run = next.max(now);
        self.put("run", &self.run.to_be_bytes())?;
        Ok(self.run)
    }

    /// Writes down what the disk does not hold yet. Returns the station's news, which may leave now
    /// and not before.
    ///
    /// After an error the station asks for a snapshot until one is saved. A passer-by may have read what
    /// failed, so it must not be cut off, and nothing may follow it.
    fn save(&mut self, station: &mut Station) -> io::Result<Delta> {
        let whole = match station.save() {
            Save::Nothing => return Ok(Delta::empty(station.board_id())),
            Save::Entry(entry) if !self.is_outgrown_by(entry.bytes().len()) => {
                self.append(entry.bytes())?;
                return Ok(entry.done());
            }
            Save::Entry(entry) => entry.into_snapshot(),
            Save::Snapshot(whole) => whole,
        };
        self.replace(whole.bytes())?;
        Ok(whole.done())
    }

    fn append(&mut self, entry: &[u8]) -> io::Result<()> {
        let path = self.folder.join("journal");
        let file = OpenOptions::new().write(true).open(path)?;
        file.write_all_at(entry, self.journal)?;
        file.sync_all()?;
        self.journal += entry.len() as u64;
        Ok(())
    }

    /// Whether the journal has no room for `more` bytes, and a new snapshot is due.
    ///
    /// The journal may grow as long as the snapshot, so in the long run each byte is written about
    /// twice. A small board gets more room, since a snapshot costs more syncs than an entry.
    fn is_outgrown_by(&self, more: usize) -> bool {
        self.journal + more as u64 > self.snapshot.max(1 << 16)
    }

    /// Replaces the snapshot, then the journal by an empty one. A crash in between leaves the old
    /// journal beside the new snapshot, but replaying that changes nothing.
    fn replace(&mut self, snapshot: &[u8]) -> io::Result<()> {
        self.put("board", snapshot)?;
        self.put("journal", &[])?;
        self.snapshot = snapshot.len() as u64;
        self.journal = 0;
        Ok(())
    }

    /// Puts a new file in place of an old one. A crash leaves the one or the other, never a mixture,
    /// and whoever is reading the old one can read it to its end.
    fn put(&self, name: &str, bytes: &[u8]) -> io::Result<()> {
        let staged = self.folder.join(format!("{name}.next"));
        let mut file = File::create(&staged)?;
        file.write_all(bytes)?;
        file.sync_all()?;
        fs::rename(&staged, self.folder.join(name))?;
        File::open(&self.folder)?.sync_all()
    }
}

/// What a station's folder holds, for a process that only passes by. The station may be running.
///
/// This opens two files to read and does nothing else, not even lock. `max_bytes` bounds each. A
/// longer one is an error: a journal cut there would pass for one that a crash cut short, and the
/// newest mail would be missing in silence.
///
/// A [`Glance`] borrows what was read, so `see` takes from it what is to be kept.
pub fn glance<T>(
    board: BoardId,
    folder: &Path,
    max_bytes: u64,
    see: impl FnOnce(&Glance<'_>) -> T,
) -> Outcome<T> {
    let read = |name: &str| read_within(File::open(folder.join(name))?, max_bytes);
    look(board, read, see)
}

/// The file can grow meanwhile, so this measures what it reads, and not the file.
pub fn read_within(file: impl Read, max_bytes: u64) -> io::Result<Vec<u8>> {
    let mut bytes = Vec::new();
    let mut file = file.take(max_bytes.saturating_add(1));
    if file.read_to_end(&mut bytes)? as u64 > max_bytes {
        return Err(ErrorKind::FileTooLarge.into());
    }
    Ok(bytes)
}

/// As [`glance`], by any way to read a file by its name.
///
/// No byte changes in a file that someone is reading. The station only adds to it, or puts a new one
/// in its place.
pub fn look<T>(
    board: BoardId,
    mut read: impl FnMut(&str) -> io::Result<Vec<u8>>,
    see: impl FnOnce(&Glance<'_>) -> T,
) -> Outcome<T> {
    // In this order, as `Glance::new` asks.
    let journal = read("journal")?;
    let snapshot = read("board")?;
    let glance = Glance::new(board, &snapshot, &Journal::read(&journal)?)?;
    Ok(see(&glance))
}

#[derive(Clone)]
pub struct Peer {
    pub key: VerifyingKey,
    /// Answers go here, never to a datagram's source, so a replay cannot aim them elsewhere.
    pub at: SocketAddr,
    /// Whether a beacon of its has been looked at since the last beat.
    is_heard: bool,
    /// Where its next answer starts, if not at what was written here. A restart may forget this.
    next: Option<Dot>,
    /// A restart may forget this too, see [`Ring`].
    numbers: Window,
}

impl Peer {
    pub fn new(key: VerifyingKey, at: SocketAddr) -> Self {
        Self {
            key,
            at,
            is_heard: false,
            next: None,
            numbers: Window::default(),
        }
    }
}

/// The highest number heard, and which of the [`SIZE`](Self::SIZE) up to it were.
///
/// Datagrams overtake each other, so a lower number may be new. One further back than that counts as
/// heard. If it was not, the datagram is lost, as any may be.
#[derive(Clone, Default)]
pub struct Window {
    top: u128,
    /// The lowest bit is for the top.
    heard: u128,
}

impl Window {
    pub const SIZE: u128 = 128;

    pub fn has(&self, number: u128) -> bool {
        match self.top.checked_sub(number) {
            None => false,
            Some(back) => back >= Self::SIZE || self.heard >> back & 1 == 1,
        }
    }

    pub fn note(&mut self, number: u128) {
        if let Some(ahead @ 1..) = number.checked_sub(self.top) {
            let is_near = ahead < Self::SIZE;
            self.heard = if is_near { self.heard << ahead } else { 0 };
            self.top = number;
        }
        let back = self.top - number;
        if back < Self::SIZE {
            self.heard |= 1 << back;
        }
    }
}

/// Who may speak on one board, and proof of who did.
///
/// A datagram is `station (4) | number (16) | signature (64) | frame`. The signature covers a purpose,
/// the board, who sent it to whom, the number, and the frame, so it holds for no other board and no
/// other two stations.
///
/// A station's numbers only grow, over a restart too, so whoever heard a datagram drops a replay of it.
/// A host that restarts has forgotten what it heard. Until a peer speaks again, its old datagrams pass,
/// each once. This does no harm to a board: absorbing twice changes nothing, answers are paced and go
/// only to the peer's own address, and keeping the window in memory avoids disk syncs on quiet beats.
///
/// This proves which peer sent a frame, not who wrote what is in it. Peers relay for each other,
/// and any of them may retire anything, so enroll only stations trusted with the whole board.
#[derive(Clone)]
pub struct Ring {
    pub board: [u8; 16],
    pub station: NonZeroU32,
    pub key: SigningKey,
    pub peers: BTreeMap<u32, Peer>,
}

impl Ring {
    /// What the envelope adds to a frame.
    pub const OVERHEAD: usize = 4 + 16 + Signature::BYTE_SIZE;

    fn covered(&self, from: u32, to: u32, number: u128, frame: &[u8]) -> Vec<u8> {
        let purpose = b"fora example host 1";
        let (from, to) = (from.to_be_bytes(), to.to_be_bytes());
        let number = number.to_be_bytes();
        [purpose, &self.board[..], &from, &to, &number, frame].concat()
    }

    pub fn seal(&self, to: u32, number: u128, frame: &[u8]) -> Vec<u8> {
        let from = self.station.get();
        let signature = self.key.sign(&self.covered(from, to, number, frame));
        let (from, number) = (from.to_be_bytes(), number.to_be_bytes());
        [&from[..], &number, &signature.to_bytes(), frame].concat()
    }

    /// The enrolled peer who sent this here, and the frame, if it is new and the signature holds.
    fn open<'a>(&mut self, datagram: &'a [u8]) -> Option<(u32, &'a [u8])> {
        let (from, rest) = datagram.split_first_chunk()?;
        let (number, rest) = rest.split_first_chunk()?;
        let (signature, frame) = rest.split_first_chunk()?;
        let from = u32::from_be_bytes(*from);
        let number = u128::from_be_bytes(*number);
        // First, since a flood of replays should not cost a signature each.
        if self.peers.get(&from)?.numbers.has(number) {
            return None;
        }
        let covered = self.covered(from, self.station.get(), number, frame);
        let signature = Signature::from_bytes(signature);
        let peer = self.peers.get_mut(&from)?;
        peer.key.verify_strict(&covered, &signature).ok()?;
        // Not before, or anyone could shut a peer out by a high number in its name.
        peer.numbers.note(number);
        Some((from, frame))
    }
}

/// What one datagram came to.
#[derive(Debug, Default, Eq, PartialEq)]
pub struct Heard {
    pub arrived: Vec<MessageId>,
    pub retired: Vec<MessageId>,
    /// Independent parts refused, to be offered again by a later beacon.
    pub refused: usize,
}

impl Heard {
    fn note(&mut self, absorbed: Absorbed) {
        self.arrived.extend(absorbed.arrived);
        self.retired.extend(absorbed.retired);
    }
}

pub struct Host {
    pub station: Station,
    disk: Disk,
    pub ring: Ring,
    pub socket: UdpSocket,
    /// That of the last datagram. The upper half numbers this run of the host, and the lower half
    /// counts what it sent.
    number: u128,
    /// How many there were. A restart may forget this.
    beats: u64,
}

impl Host {
    /// Starts a station whose id no peer has ever heard, in a folder that is not there yet.
    ///
    /// The folder's parent must be there to stay. Whoever makes it syncs the folder that holds it,
    /// or a power cut can take the parent, the station, and the proof that its id is used.
    pub fn enroll(
        now: u64,
        folder: &Path,
        ring: Ring,
        socket: UdpSocket,
        limits: Limits,
    ) -> Outcome<Self> {
        // First, so that limits it refuses leave no folder in the way of the next try.
        let station = Station::new(BoardId::from_bytes(ring.board), ring.station, &limits)?;
        Self::run(now, station, Disk::create(folder)?, ring, socket)
    }

    /// Starts an enrolled station again.
    ///
    /// # Errors
    ///
    /// Also when one of its files is gone or damaged. Starting with less than it had would mint
    /// identities its peers already hold, so enroll it under a fresh id instead.
    pub fn reopen(
        now: u64,
        folder: &Path,
        ring: Ring,
        socket: UdpSocket,
        limits: Limits,
    ) -> Outcome<Self> {
        let mut disk = Disk::open(folder)?;
        let (snapshot, journal) = disk.load()?;
        let journal = Journal::read(&journal)?;
        let station = Station::recover(
            BoardId::from_bytes(ring.board),
            ring.station,
            &snapshot,
            &journal,
            &limits,
        )?;
        Self::run(now, station, disk, ring, socket)
    }

    /// The station has yet to be saved, so this saves a snapshot before anything can leave.
    fn run(
        now: u64,
        station: Station,
        mut disk: Disk,
        ring: Ring,
        socket: UdpSocket,
    ) -> Outcome<Self> {
        let number = u128::from(disk.begin(now)?) << 64;
        let mut host = Self {
            station,
            disk,
            ring,
            socket,
            number,
            beats: 0,
        };
        host.save()?;
        host.socket.set_nonblocking(true)?;
        Ok(host)
    }

    /// Writes down what the disk does not hold yet, and then tells every peer what was written here.
    /// Call it before a clean stop.
    ///
    /// While the disk fails, nothing leaves: neither a beacon nor an answer can be had from a station
    /// that has not saved.
    pub fn save(&mut self) -> io::Result<()> {
        let news = self.disk.save(&mut self.station)?;
        let frames = news.frames(self.station.board().limits());
        for peer in self.peers() {
            self.ship(peer, &frames);
        }
        Ok(())
    }

    fn peers(&self) -> Vec<u32> {
        self.ring.peers.keys().copied().collect()
    }

    /// Puts a frame in an envelope for one peer, under the next number.
    pub fn seal(&mut self, to: u32, frame: &[u8]) -> Vec<u8> {
        self.number += 1;
        self.ring.seal(to, self.number, frame)
    }

    /// Any error here is loss, which the next beacon repairs. It must not keep the other peers from
    /// hearing, nor make a saved write look like one that failed. A service would log it: a datagram
    /// too long for the network fails every time.
    fn ship(&mut self, to: u32, frames: &[Vec<u8>]) {
        let at = self.ring.peers[&to].at;
        for frame in frames {
            let datagram = self.seal(to, frame);
            let _ = self.socket.send_to(&datagram, at);
        }
    }

    /// Makes local writes that belong together, saves them as one entry, and tells every peer.
    ///
    /// # Errors
    ///
    /// After a [`Refusal`] none of them stands. Any other error is of the disk, and then they all stand
    /// in memory and leave after the next save that works. Do not repeat them.
    pub fn write<T>(
        &mut self,
        act: impl FnOnce(&mut Batch<'_>) -> Result<T, Refusal>,
    ) -> Outcome<T> {
        let mut batch = self.station.batch();
        let value = act(&mut batch)?;
        batch.commit();
        self.save()?;
        Ok(value)
    }

    /// As [`write`](Self::write), and needs no batch, as one write stands or falls by itself.
    pub fn send(&mut self, now: u64, draft: Draft) -> Outcome<MessageId> {
        let sent = self.station.send(now, draft)?;
        self.save()?;
        Ok(sent.id)
    }

    /// Drops labels on `finished` subjects, and what `departed` readers had read, as one delta.
    /// Returns how many it dropped.
    ///
    /// The board names them all, so this needs no ledger, even after a restart. It cannot say which
    /// are finished: a thread that is empty here may only be late, and dropping its label drops it
    /// everywhere. Call it when `Board::label_count` or `Board::read_mark_count` nears its ceiling.
    pub fn sweep(
        &mut self,
        finished: impl Fn(&Subject) -> bool,
        departed: impl Fn(&Address) -> bool,
    ) -> Outcome<usize> {
        let board = self.station.board();
        let labels: Vec<_> = board
            .tagged_subjects()
            .filter(|(_, subject, _)| finished(subject))
            .map(|(owner, subject, label)| (owner.clone(), subject.clone(), label.clone()))
            .collect();
        let marks: Vec<_> = board
            .readers()
            .filter(|(reader, _)| departed(reader))
            .map(|(reader, mailbox)| (reader.clone(), mailbox.clone()))
            .collect();
        self.write(|batch| {
            for (owner, subject, label) in &labels {
                batch.unlabel(owner, subject, label)?;
            }
            for (reader, mailbox) in &marks {
                batch.forget_read(reader, mailbox)?;
            }
            Ok(labels.len() + marks.len())
        })
    }

    /// Tells [`HEARERS`] peers what this board holds, others each time. Call it every second or so, by a
    /// steady clock.
    ///
    /// That is enough, since a beacon asks as much as it tells: whoever hears it sends what is missing
    /// here. What a peer is missing comes by its own beacons.
    pub fn beat(&mut self) -> io::Result<()> {
        self.beats = self.beats.wrapping_add(1);
        for peer in self.ring.peers.values_mut() {
            peer.is_heard = false;
        }
        self.save()?;
        let saved = self.station.saved().expect("saved just now");
        let beacon = [saved.beacon().encode()];
        let mut hearers = self.peers();
        self.shuffle(&mut hearers);
        for peer in hearers.into_iter().take(HEARERS) {
            self.ship(peer, &beacon);
        }
        Ok(())
    }

    /// Puts them in an order that looks random, and is another one at each beat and each station.
    fn shuffle<T: Hash>(&self, things: &mut [T]) {
        let order = BuildHasherDefault::<DefaultHasher>::default();
        let beat = (self.ring.station, self.beats);
        things.sort_by_cached_key(|thing| order.hash_one((beat, thing)));
    }

    /// The next datagram waiting, if any.
    pub fn poll(&self) -> io::Result<Option<Vec<u8>>> {
        let mut buffer =
            vec![0; self.station.board().limits().max_frame_bytes + Ring::OVERHEAD + 1];
        match self.socket.recv_from(&mut buffer) {
            Ok((len, _)) => {
                buffer.truncate(len);
                Ok(Some(buffer))
            }
            Err(error) if is_loss(&error) => Ok(None),
            Err(error) => Err(error),
        }
    }

    /// Handles one datagram. Anything not from a peer, or that came before, or not a frame known here,
    /// is dropped in silence.
    ///
    /// News is saved with the next write or beat. A crash before that forgets it, and peers send it
    /// again.
    ///
    /// # Errors
    ///
    /// [`Refusal::Unminted`] means this station's state was rolled back. Stop, and enroll it again
    /// under a fresh id: it could mint an identity its peers already hold.
    pub fn receive(&mut self, now: u64, datagram: &[u8]) -> Outcome<Heard> {
        let Some((from, frame)) = self.ring.open(datagram) else {
            return Ok(Heard::default());
        };
        match Frame::decode(
            self.station.board_id(),
            frame,
            self.station.board().limits(),
        ) {
            Ok(Frame::Delta(delta)) => Ok(self.absorb(now, &delta)?),
            Ok(Frame::Beacon(beacon)) => {
                self.answer(from, &beacon)?;
                Ok(Heard::default())
            }
            Ok(_) | Err(_) => Ok(Heard::default()),
        }
    }

    /// Absorbs what it can. One bad record, or one full mailbox, must not hold back the rest.
    fn absorb(&mut self, now: u64, delta: &Delta) -> Result<Heard, Refusal> {
        let mut heard = Heard::default();
        match self.station.absorb(now, delta) {
            Ok(absorbed) => heard.note(absorbed),
            Err(refusal @ Refusal::Unminted(_)) => return Err(refusal),
            Err(_) => {
                for atom in delta.atoms() {
                    match self.station.absorb(now, &atom) {
                        Ok(absorbed) => heard.note(absorbed),
                        Err(_) => heard.refused += 1,
                    }
                }
            }
        }
        Ok(heard)
    }

    /// Sends a peer what it lacks, and asks for what this board may lack.
    ///
    /// At most [`ANSWER`] bytes of it, from where the last answer ended. What is lost comes again when
    /// the answers have gone round, and in another order: a full socket keeps the first of a burst and
    /// loses the rest, which in one order could be the same frames for good.
    ///
    /// It starts at what was written here, not at the first dot of all. Several peers may answer the same
    /// beacon, and would otherwise all begin with the same frames.
    ///
    /// It compares one beacon a beat from each peer, and drops the others. Boards that each refuse
    /// part of the other would otherwise answer forever, and a peer that says too much would cost a
    /// comparison each time, if not a repair. Beats count here, not time, so no clock can be turned to
    /// get around it.
    fn answer(&mut self, from: u32, beacon: &Beacon) -> io::Result<()> {
        let Some(peer) = self.ring.peers.get_mut(&from) else {
            return Ok(());
        };
        // Also if the disk fails now. Another beacon must not make it try again.
        if mem::replace(&mut peer.is_heard, true) {
            return Ok(());
        }
        let start = peer.next;
        self.save()?;
        let saved = self.station.saved().expect("saved just now");
        let limits = self.station.board().limits();
        let most = NonZeroUsize::new(ANSWER / limits.max_frame_bytes).unwrap_or(NonZeroUsize::MIN);
        let own = MessageId::new(self.ring.station, NonZeroU64::MIN).dot();
        let start = start.unwrap_or(own);
        let Ok(owed) = saved.owed(beacon) else {
            return Ok(());
        };
        let (mut frames, next) = owed.frames_from(Some(start), most, limits);
        if self.station.board().is_behind(beacon).unwrap_or(false) {
            frames.push(saved.beacon().encode());
        }
        self.shuffle(&mut frames);
        self.ship(from, &frames);
        let peer = self.ring.peers.entry(from);
        let _ = peer.and_modify(|peer| peer.next = next);
        Ok(())
    }
}

/// Whether a socket error only means that a datagram did not get through, or none is waiting.
fn is_loss(error: &io::Error) -> bool {
    matches!(
        error.kind(),
        ErrorKind::WouldBlock | ErrorKind::ConnectionRefused | ErrorKind::Interrupted
    ) || error.raw_os_error() == Some(ENOBUFS)
}

const ENOBUFS: i32 = if cfg!(target_os = "linux") { 105 } else { 55 };
