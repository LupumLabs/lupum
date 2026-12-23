//! The host itself.

use std::collections::BTreeMap;
use std::error::Error;
use std::io::{self, ErrorKind, Read, Write};
use std::net::SocketAddr;
use std::num::NonZeroU32;
use std::path::{Path, PathBuf};
#[cfg(not(test))]
use std::{
    fs::{self, File, OpenOptions},
    net::UdpSocket,
    os::unix::fs::FileExt,
};

use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};
use fora::{
    Absorbed, Address, Beacon, Delta, DotSet, Draft, Frame, Glance, Journal, Kairos, Limits,
    MessageId, Refusal, Station, Subject,
};

// For the tests alone, which cut the power of a disk of their own. A copy can leave it out.
#[cfg(test)]
use crate::sim::{self as fs, File, OpenOptions, UdpSocket};

pub type Outcome<T> = Result<T, Box<dyn Error>>;

/// A station's snapshot on disk, and a journal of what followed it. One process at a time holds it.
pub struct Disk {
    folder: PathBuf,
    /// Bytes in the snapshot.
    snapshot: u64,
    /// Bytes of whole, synced entries in the journal. What lies past them is debris.
    journal: u64,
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
            _held: held,
        })
    }

    /// The snapshot and the journal. Either file missing is an error: it held writes.
    fn load(&self) -> io::Result<(Vec<u8>, Vec<u8>)> {
        let read = |name| fs::read(self.folder.join(name));
        Ok((read("board")?, read("journal")?))
    }

    /// Adds entries to the journal.
    ///
    /// After an error, [`replace`](Self::replace) the files before any other append. A passer-by may
    /// have read what failed, so it must not be cut off, and nothing may follow it.
    fn append(&mut self, entries: &[u8]) -> io::Result<()> {
        let path = self.folder.join("journal");
        let file = OpenOptions::new().write(true).open(path)?;
        file.write_all_at(entries, self.journal)?;
        file.sync_all()?;
        self.journal += entries.len() as u64;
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
    ///
    /// After an error, call this again before any append: which files stand is not known.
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
pub fn glance(folder: &Path, max_bytes: u64) -> Outcome<Glance> {
    look(|name| read_within(File::open(folder.join(name))?, max_bytes))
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
pub fn look(mut read: impl FnMut(&str) -> io::Result<Vec<u8>>) -> Outcome<Glance> {
    // In this order, as `Glance::new` asks.
    let journal = read("journal")?;
    let snapshot = read("board")?;
    Ok(Glance::new(&snapshot, &Journal::read(&journal)?)?)
}

#[derive(Clone)]
pub struct Peer {
    pub key: VerifyingKey,
    /// Answers go here, never to a datagram's source, so a replay cannot aim them elsewhere.
    pub at: SocketAddr,
    /// Whether it has had its answer since the last beat.
    pub answered: bool,
}

/// Who may speak on one board, and proof of who did.
///
/// A datagram is `station (4) | signature (64) | frame`. The signature covers a purpose, the
/// board, the station, and the frame, so it holds for no other board and no other sender. Replays
/// need no guard: absorbing twice changes nothing, and answers are paced.
///
/// This proves which peer sent a frame, not who wrote what is in it. Peers relay for each other,
/// and any of them may retire anything, so enrol only stations trusted with the whole board.
#[derive(Clone)]
pub struct Ring {
    pub board: [u8; 16],
    pub station: NonZeroU32,
    pub key: SigningKey,
    pub peers: BTreeMap<u32, Peer>,
}

impl Ring {
    /// What the envelope adds to a frame.
    pub const OVERHEAD: usize = 4 + Signature::BYTE_SIZE;

    fn covered(&self, station: [u8; 4], frame: &[u8]) -> Vec<u8> {
        [b"fora example host 1", &self.board[..], &station, frame].concat()
    }

    pub fn seal(&self, frame: &[u8]) -> Vec<u8> {
        let station = self.station.get().to_be_bytes();
        let signature = self.key.sign(&self.covered(station, frame));
        [&station[..], &signature.to_bytes(), frame].concat()
    }

    /// The enrolled peer who sent this, and the frame, if the signature holds.
    fn open<'a>(&self, datagram: &'a [u8]) -> Option<(u32, &'a [u8])> {
        let (&station, rest) = datagram.split_first_chunk()?;
        let (signature, frame) = rest.split_first_chunk()?;
        let from = u32::from_be_bytes(station);
        let covered = self.covered(station, frame);
        let signature = Signature::from_bytes(signature);
        let key = &self.peers.get(&from)?.key;
        key.verify_strict(&covered, &signature).ok()?;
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
    /// Entries the disk does not hold yet, in the order the board took the changes.
    pub pending: Vec<u8>,
    /// Entries will not do: they have outgrown a snapshot, or one is missing.
    pub snapshot_due: bool,
}

impl Host {
    /// Starts a station whose id no peer has ever heard, in a folder that is not there yet.
    ///
    /// The folder's parent must be there to stay. Whoever makes it syncs the folder that holds it,
    /// or a power cut can take the parent, the station, and the proof that its id is used.
    pub fn enrol(folder: &Path, ring: Ring, socket: UdpSocket, limits: Limits) -> Outcome<Self> {
        // First, so that limits it refuses leave no folder in the way of the next try.
        let station = Station::new(ring.station, limits)?;
        let mut disk = Disk::create(folder)?;
        disk.replace(&station.board().snapshot())?;
        Self::run(station, disk, ring, socket)
    }

    /// Starts an enrolled station again.
    ///
    /// # Errors
    ///
    /// Also when its snapshot or journal is gone or damaged. Starting with less than it had would
    /// mint identities its peers already hold, so enrol it under a fresh id instead.
    pub fn reopen(folder: &Path, ring: Ring, socket: UdpSocket, limits: Limits) -> Outcome<Self> {
        let mut disk = Disk::open(folder)?;
        let (snapshot, journal) = disk.load()?;
        let journal = Journal::read(&journal)?;
        let station = Station::recover(ring.station, limits, &snapshot, &journal)?;
        // The last process may have left either file unsynced, and syncing it now would not tell.
        // Nothing may build on them before all is written anew.
        disk.replace(&station.board().snapshot())?;
        Self::run(station, disk, ring, socket)
    }

    fn run(station: Station, disk: Disk, ring: Ring, socket: UdpSocket) -> Outcome<Self> {
        socket.set_nonblocking(true)?;
        Ok(Self {
            station,
            disk,
            ring,
            socket,
            pending: Vec::new(),
            snapshot_due: false,
        })
    }

    /// Writes down what the disk does not hold yet. Call it before a clean stop.
    pub fn save(&mut self) -> io::Result<()> {
        if self.snapshot_due {
            self.disk.replace(&self.station.board().snapshot())?;
        } else if !self.pending.is_empty() {
            // Unless this works.
            self.snapshot_due = true;
            self.disk.append(&self.pending)?;
        }
        self.pending.clear();
        self.snapshot_due = false;
        Ok(())
    }

    /// Queues a change for the journal, as one entry of any length. While the disk refuses, the
    /// queue stays bounded: past the point where a snapshot costs less, it is dropped for one.
    fn note(&mut self, delta: &Delta) {
        self.pending.extend(Journal::entry(delta));
        if self.disk.is_outgrown_by(self.pending.len()) {
            self.pending.clear();
            self.snapshot_due = true;
        }
    }

    /// A board changed exactly if this did. Whatever arrives is seen for good, so a board that has
    /// seen nothing new can only have lost records.
    fn gist(&self) -> (DotSet, Kairos, usize) {
        let board = self.station.board();
        let records = board.len() + board.label_count() + board.read_mark_count();
        (board.seen().clone(), board.horizon(), records)
    }

    /// The only way out. Saving comes first for every frame, answers included: a peer must never
    /// hold a write this station could forget and mint again.
    fn ship(&mut self, to: u32, frames: &[Vec<u8>]) -> io::Result<()> {
        self.save()?;
        let Some(peer) = self.ring.peers.get(&to) else {
            return Ok(());
        };
        for frame in frames {
            // Any error here is loss, which the next beacon repairs. It must not keep the other
            // peers from hearing, nor make a saved write look like one that failed. A service would
            // log it: a datagram too long for the network fails every time.
            let _ = self.socket.send_to(&self.ring.seal(frame), peer.at);
        }
        Ok(())
    }

    /// Makes a local write, or a batch joined into one delta, saves it, and tells every peer.
    /// `act` must hand back all it wrote: the journal and the peers learn of nothing else.
    ///
    /// If the disk fails, the write stands in memory and leaves after the next save that works.
    /// Do not repeat it. If a batch is refused halfway, what it had written stands too, and peers
    /// learn of it from the next beacon.
    pub fn write<T>(
        &mut self,
        act: impl FnOnce(&mut Station) -> Result<(T, Delta), Refusal>,
    ) -> Outcome<T> {
        let before = self.gist();
        let acted = act(&mut self.station);
        let told = matches!(&acted, Ok((_, delta)) if !delta.is_empty());
        self.snapshot_due |= !told && self.gist() != before;
        let (value, delta) = acted?;
        self.note(&delta);
        let frames = delta.frames(self.station.board().limits());
        self.save()?;
        for peer in self.peers() {
            self.ship(peer, &frames)?;
        }
        Ok(value)
    }

    pub fn send(&mut self, now: u64, draft: Draft) -> Outcome<MessageId> {
        self.write(|station| {
            let sent = station.send(now, draft)?;
            Ok((sent.id, sent.delta))
        })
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
        self.write(|station| {
            let mut dropped = Vec::new();
            for (owner, subject, label) in &labels {
                dropped.push(station.unlabel(owner, subject, label)?);
            }
            for (reader, mailbox) in &marks {
                dropped.push(station.forget_read(reader, mailbox)?);
            }
            Ok((dropped.len(), Delta::join(dropped)?))
        })
    }

    fn peers(&self) -> Vec<u32> {
        self.ring.peers.keys().copied().collect()
    }

    /// Tells every peer what this board holds. Call it every second or so, by a steady clock.
    pub fn beat(&mut self) -> io::Result<()> {
        for peer in self.ring.peers.values_mut() {
            peer.answered = false;
        }
        let beacon = self.station.board().beacon().encode();
        for peer in self.peers() {
            self.ship(peer, std::slice::from_ref(&beacon))?;
        }
        self.save()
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

    /// Handles one datagram. Anything not from a peer, or not a frame known here, is dropped in
    /// silence.
    ///
    /// News is saved with the next write or beat. A crash before that forgets it, and peers send it
    /// again.
    ///
    /// # Errors
    ///
    /// [`Refusal::Unminted`] means this station's state was rolled back. Stop, and enrol it again
    /// under a fresh id: it could mint an identity its peers already hold.
    pub fn receive(&mut self, now: u64, datagram: &[u8]) -> Outcome<Heard> {
        let Some((from, frame)) = self.ring.open(datagram) else {
            return Ok(Heard::default());
        };
        match Frame::decode(frame, self.station.board().limits()) {
            Ok(Frame::Delta(delta)) => Ok(self.absorb(now, &delta)?),
            Ok(Frame::Beacon(beacon)) => {
                self.answer(from, &beacon)?;
                Ok(Heard::default())
            }
            Ok(_) | Err(_) => Ok(Heard::default()),
        }
    }

    /// Absorbs what it can. One bad record, or one full mailbox, must not hold back the rest.
    ///
    /// The journal gets what was taken as it was taken. Atoms stay apart and in order, since one can
    /// settle a conflict for the next, and their join would still clash. A replay buys no disk writes.
    fn absorb(&mut self, now: u64, delta: &Delta) -> Result<Heard, Refusal> {
        let before = self.gist();
        let mut heard = Heard::default();
        let mut taken = Vec::new();
        let mut rolled_back = None;
        if let Ok(absorbed) = self.station.absorb(now, delta) {
            heard.note(absorbed);
            taken.push(delta.clone());
        } else {
            for atom in delta.atoms() {
                match self.station.absorb(now, &atom) {
                    Ok(absorbed) => {
                        heard.note(absorbed);
                        taken.push(atom);
                    }
                    Err(refusal @ Refusal::Unminted(_)) => {
                        rolled_back = Some(refusal);
                        break;
                    }
                    Err(_) => heard.refused += 1,
                }
            }
        }
        if self.gist() != before {
            taken.iter().for_each(|delta| self.note(delta));
        }
        rolled_back.map_or(Ok(heard), Err)
    }

    /// Sends a peer what it lacks, and asks for what this board may lack.
    ///
    /// At most once a beat per peer. Boards that each refuse part of the other would otherwise
    /// answer forever, and a replayed beacon would cost a repair each time. Beats count here, not
    /// time, so no clock can be turned to get around it.
    fn answer(&mut self, from: u32, beacon: &Beacon) -> io::Result<()> {
        let board = self.station.board();
        let Some(peer) = self.ring.peers.get_mut(&from).filter(|peer| !peer.answered) else {
            return Ok(());
        };
        let mut frames = board.owed(beacon).frames(board.limits());
        if board.lags(beacon) {
            frames.push(board.beacon().encode());
        }
        // Agreement costs nothing, not even a save.
        if frames.is_empty() {
            return Ok(());
        }
        peer.answered = true;
        self.ship(from, &frames)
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
