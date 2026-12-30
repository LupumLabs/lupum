//! What `host.rs` takes for `std` under test: the real thing, or, for one folder that is not real,
//! a [`Drive`] whose power can be cut.
//!
//! A drive keeps apart what a process sees and what is sure to outlast a power cut. A long write is
//! torn in a few places only. Left out: damage to what was synced, a sync that lies, a rename that
//! is half there, bytes that change back under a running system after a failed sync, the folders
//! above the parent, files removed by hand, and two processes at once. So there is no lock here.

use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::io::{self, ErrorKind, Read, Write};
use std::os::unix::fs::FileExt;
use std::path::Path;
use std::rc::Rc;
use std::{fs, net};

use crate::host::Ring;

/// The folder that is not real.
pub const FOLDER: &str = "/simulated/1";

/// Something on a disk that changes.
pub trait Thing: Clone + Ord {
    type Change: Clone;

    fn after(&self, change: &Self::Change) -> Self;

    /// What may be left of a change, besides all and nothing.
    fn torn(&self, _: &Self::Change) -> Vec<Self> {
        Vec::new()
    }
}

/// Files by name. One gets a name, and loses another in the same stroke.
type Names = BTreeMap<String, usize>;

impl Thing for Names {
    type Change = (Option<String>, String, usize);

    fn after(&self, (from, to, file): &Self::Change) -> Self {
        let mut names = self.clone();
        names.retain(|name, _| Some(name) != from.as_ref());
        let _ = names.insert(to.clone(), *file);
        names
    }
}

impl Thing for Vec<u8> {
    type Change = (usize, Vec<u8>);

    fn after(&self, (at, bytes): &Self::Change) -> Self {
        let mut all = self.clone();
        all.resize(all.len().max(at + bytes.len()), 0);
        all[*at..at + bytes.len()].copy_from_slice(bytes);
        all
    }

    /// The start alone; or a greater length too, and then either end, with zeros or garbage where
    /// nothing arrived. The start is cut at every byte of a journal entry's head, which tells a torn
    /// entry from a damaged one.
    fn torn(&self, (at, bytes): &Self::Change) -> Vec<Self> {
        let len = bytes.len();
        let mut torn: Vec<_> = (0..len.min(24)).map(|cut| bytes[..cut].to_vec()).collect();
        for cut in [0, 1, 7, 8, 16, 23, 24, len / 2, len.saturating_sub(1)] {
            let (head, tail) = bytes.split_at(cut.min(len));
            torn.push(head.to_vec());
            for filler in [0, 0xa5] {
                let filled = |len| vec![filler; len];
                torn.push([head, &filled(tail.len() / 2)].concat());
                torn.push([head, &filled(tail.len())].concat());
                torn.push([&filled(head.len()), tail].concat());
            }
        }
        let after = |bytes| self.after(&(*at, bytes));
        torn.into_iter().map(after).collect()
    }
}

#[derive(Clone, Copy, PartialEq)]
enum Fate {
    /// Not synced. Only the handle that made the change can do that, and hear of its loss.
    Waits(usize),
    /// The sync failed. The change may be there or not, and no later sync tells.
    Unknown,
    Sure,
}

/// A thing as every process sees it, and what became of its changes since it was sure.
#[derive(Clone, Default)]
pub struct Kept<T: Thing> {
    pub seen: T,
    sure: T,
    since: Vec<(T::Change, Fate)>,
}

impl<T: Thing> Kept<T> {
    fn new(sure: T) -> Self {
        let (seen, since) = (sure.clone(), Vec::new());
        Self { seen, sure, since }
    }

    fn change(&mut self, change: T::Change, handle: usize) {
        self.seen = self.seen.after(&change);
        self.since.push((change, Fate::Waits(handle)));
    }

    fn sync(&mut self, handle: usize, is_done: bool) {
        for (_, fate) in &mut self.since {
            if *fate == Fate::Waits(handle) {
                *fate = if is_done { Fate::Sure } else { Fate::Unknown };
            }
        }
        // A loss stops to matter once later changes cover it.
        let mut left = self.after_a_cut();
        if left.len() == 1 {
            *self = Self::new(left.pop_first().unwrap());
        }
    }

    /// Whatever is not sure may be there, in part or whole, with or without the rest.
    fn after_a_cut(&self) -> BTreeSet<T> {
        let mut left = BTreeSet::from([self.sure.clone()]);
        for (change, fate) in &self.since {
            for thing in std::mem::take(&mut left) {
                let _ = left.insert(thing.after(change));
                if *fate != Fate::Sure {
                    left.extend(thing.torn(change));
                    let _ = left.insert(thing);
                }
            }
        }
        left
    }
}

#[derive(Clone, Default)]
pub struct Drive {
    /// Holds the station's folder, once there is one.
    parent: Kept<Names>,
    pub names: Kept<Names>,
    pub files: Vec<Kept<Vec<u8>>>,
    handles: usize,
}

/// Names are changed by no handle.
const NOBODY: usize = 0;

/// The files that anyone reads, if there is a folder.
pub type Found = Option<BTreeMap<String, Vec<u8>>>;

fn is_staged(name: &str) -> bool {
    name.ends_with(".next")
}

impl Drive {
    pub fn holding(found: &Found) -> Self {
        let mut drive = Self::default();
        if let Some(files) = found {
            drive.parent = Kept::new(Names::from([("1".into(), 0)]));
            drive.names = Kept::new(files.keys().cloned().zip(0..).collect());
            drive.files = files.values().cloned().map(Kept::new).collect();
        }
        drive
    }

    fn file(&self, name: &str) -> io::Result<usize> {
        let file = self.names.seen.get(name).copied();
        file.ok_or_else(|| ErrorKind::NotFound.into())
    }

    pub fn after_a_cut(&self) -> BTreeSet<Found> {
        let mut all = BTreeSet::new();
        for parent in self.parent.after_a_cut() {
            if parent.is_empty() {
                let _ = all.insert(None);
                continue;
            }
            for names in self.names.after_a_cut() {
                let mut disks = vec![BTreeMap::new()];
                for (name, file) in names.into_iter().filter(|(name, _)| !is_staged(name)) {
                    let mut next = Vec::new();
                    for bytes in self.files[file].after_a_cut() {
                        next.extend(disks.iter().cloned().map(|mut disk| {
                            let _ = disk.insert(name.clone(), bytes.clone());
                            disk
                        }));
                    }
                    disks = next;
                }
                all.extend(disks.into_iter().map(Some));
            }
        }
        all
    }

    /// What a cut left, in a few words, beside what a process saw.
    pub fn describe(&self, found: &Found) -> String {
        let mut words = String::from("POWER CUT, which leaves");
        for (name, bytes) in found.iter().flatten() {
            let seen = self.file(name).map(|file| &self.files[file].seen);
            let seen = seen.map_or(&[][..], |seen| seen);
            let as_seen = if seen.starts_with(bytes) {
                ""
            } else {
                ", not as seen"
            };
            words += &format!(" {name} ({} bytes of {}{as_seen})", bytes.len(), seen.len());
        }
        words + if found.is_some() { "" } else { " no folder" }
    }
}

/// How things stand between two operations.
#[derive(Clone, Default)]
pub struct Moment {
    pub drive: Drive,
    /// The steps and operations up to here.
    pub trace: Vec<Rc<str>>,
    /// The boards the host may have had by now, oldest first.
    pub had: Vec<Rc<[u8]>>,
    /// How many of them must not be lost: a call returned, or a frame left.
    pub vouched: usize,
    /// How many times a datagram left, the number of the last, and each frame that did.
    pub sent: usize,
    pub number: u128,
    pub left: BTreeSet<Rc<[u8]>>,
}

impl Moment {
    pub fn broken(&self, why: &str) -> ! {
        panic!("BROKEN: {why}\n{}", self.trace.join("\n"))
    }
}

/// A disk, and all that is asked of it.
#[derive(Default)]
pub struct World {
    pub now: Moment,
    pub moments: Vec<Moment>,
    /// In how many ways each operation so far can fail.
    pub ways: Vec<usize>,
    /// Operations that fail, and in which way.
    pub fail: BTreeMap<usize, usize>,
    /// The moments at which one did.
    pub failed: Vec<usize>,
    /// How many of the operations were of the network, whether or not the datagram left.
    pub sends: usize,
}

pub type Shared = Rc<RefCell<World>>;

thread_local! {
    /// Where [`FOLDER`] is, for the host that this thread runs now.
    pub static WORLD: RefCell<Shared> = RefCell::default();
}

/// How much is done of an operation, in halves, that fails in one way or another.
const DONE: [usize; 3] = [0, 2, 1];

impl World {
    pub fn note(&mut self, line: &str) {
        self.now.trace.push(line.into());
        self.moments.push(self.now.clone());
    }

    /// Does one operation, or the part of it that is done before it fails.
    fn call(
        &mut self,
        what: &str,
        ways: usize,
        act: impl FnOnce(&mut Moment, usize),
    ) -> io::Result<()> {
        let way = self.fail.get(&self.ways.len()).copied();
        self.ways.push(ways);
        let Some(way) = way else {
            act(&mut self.now, 2);
            self.note(&format!("  {what}"));
            return Ok(());
        };
        let halves = DONE[way % ways];
        self.failed.push(self.moments.len());
        act(&mut self.now, halves);
        self.note(&format!("  {what}: FAILS, {halves}/2 done"));
        Err(io::Error::other("this one fails"))
    }
}

/// The world, and the name there, if the path is not a real one.
fn simulated(path: &Path) -> Option<(Shared, &str)> {
    let name = path.strip_prefix(FOLDER).ok()?.to_str()?;
    Some((WORLD.with_borrow(Rc::clone), name))
}

pub fn create_dir(path: &Path) -> io::Result<()> {
    let Some((world, _)) = simulated(path) else {
        return fs::create_dir(path);
    };
    let world = &mut *world.borrow_mut();
    if !world.now.drive.parent.seen.is_empty() {
        return Err(ErrorKind::AlreadyExists.into());
    }
    world.call("create the folder", 2, |now, halves| {
        if halves == 2 {
            now.drive.parent.change((None, "1".into(), 0), NOBODY);
        }
    })
}

pub fn read(path: impl AsRef<Path>) -> io::Result<Vec<u8>> {
    let Some((world, name)) = simulated(path.as_ref()) else {
        return fs::read(path);
    };
    let world = &mut *world.borrow_mut();
    let file = world.now.drive.file(name)?;
    world.call(&format!("read {name}"), 1, |_, _| {})?;
    Ok(world.now.drive.files[file].seen.clone())
}

pub fn rename(from: impl AsRef<Path>, to: impl AsRef<Path>) -> io::Result<()> {
    let (Some((world, old)), Some((_, new))) = (simulated(from.as_ref()), simulated(to.as_ref()))
    else {
        return fs::rename(from, to);
    };
    let world = &mut *world.borrow_mut();
    let file = world.now.drive.file(old)?;
    world.call(&format!("rename {old} to {new}"), 2, |now, halves| {
        if halves == 2 {
            let change = (Some(old.into()), new.into(), file);
            now.drive.names.change(change, NOBODY);
        }
    })
}

pub struct OpenOptions {
    real: fs::OpenOptions,
    is_emptied: bool,
}

impl OpenOptions {
    pub fn new() -> Self {
        let real = fs::OpenOptions::new();
        Self {
            real,
            is_emptied: false,
        }
    }

    pub fn create(&mut self, is_set: bool) -> &mut Self {
        let _ = self.real.create(is_set);
        self
    }

    pub fn truncate(&mut self, is_set: bool) -> &mut Self {
        let _ = self.real.truncate(is_set);
        self.is_emptied = is_set;
        self
    }

    pub fn write(&mut self, is_set: bool) -> &mut Self {
        let _ = self.real.write(is_set);
        self
    }

    pub fn open(&self, path: impl AsRef<Path>) -> io::Result<File> {
        match simulated(path.as_ref()) {
            Some((world, name)) => Handle::open(&world, name, self.is_emptied).map(File::Simulated),
            None => self.real.open(path).map(File::Real),
        }
    }
}

pub enum File {
    Real(fs::File),
    Simulated(Handle),
}

/// A file open for writing, or a folder open to be synced.
pub struct Handle {
    world: Shared,
    name: String,
    file: Option<usize>,
    id: usize,
}

impl Handle {
    /// An old file is emptied under whoever reads it. Nobody reads a staged one: a new one will do.
    fn open(world: &Shared, name: &str, is_emptied: bool) -> io::Result<Self> {
        let now = &mut *world.borrow_mut();
        let is_file = !["", "..", "lock"].contains(&name);
        if is_file && is_emptied {
            now.call(&format!("create {name}"), 2, |now, halves| {
                if !is_staged(name) && now.drive.file(name).is_ok() {
                    now.broken(&format!("{name} is emptied under a reader"));
                }
                if halves == 2 {
                    let change = (None, name.into(), now.drive.files.len());
                    now.drive.names.change(change, NOBODY);
                    now.drive.files.push(Kept::default());
                }
            })?;
        } else if is_file {
            now.call(&format!("open {name}"), 1, |_, _| {})?;
        }
        let drive = &mut now.now.drive;
        let file = is_file.then(|| drive.file(name)).transpose()?;
        drive.handles += 1;
        let (world, name, id) = (world.clone(), name.into(), drive.handles);
        Ok(Self {
            world,
            name,
            file,
            id,
        })
    }

    fn write_all_at(&self, bytes: &[u8], at: usize) -> io::Result<()> {
        // The real one asks the system for nothing then.
        if bytes.is_empty() {
            return Ok(());
        }
        let (name, id) = (&self.name, self.file.unwrap());
        let what = format!("write {} bytes to {name} at {at}", bytes.len());
        self.world.borrow_mut().call(&what, 3, |now, halves| {
            let part = bytes[..bytes.len() * halves / 2].to_vec();
            let file = &mut now.drive.files[id];
            let before = file.seen.clone();
            file.change((at, part), self.id);
            let is_longer = file.seen.starts_with(&before);
            // Whoever reads a file found it by its name.
            let mut names = now.drive.names.seen.iter();
            if !is_longer && names.any(|(name, file)| *file == id && !is_staged(name)) {
                now.broken(&format!("a byte of {name} changes under a reader"));
            }
        })
    }

    fn sync_all(&self) -> io::Result<()> {
        let what = match &*self.name {
            "" => "sync the folder",
            ".." => "sync its parent",
            name => &format!("sync {name}"),
        };
        self.world.borrow_mut().call(what, 1, |now, halves| {
            let (drive, is_done) = (&mut now.drive, halves == 2);
            match self.file {
                Some(file) => drive.files[file].sync(self.id, is_done),
                None if self.name.is_empty() => drive.names.sync(NOBODY, is_done),
                None => drive.parent.sync(NOBODY, is_done),
            }
        })
    }
}

impl File {
    pub fn open(path: impl AsRef<Path>) -> io::Result<Self> {
        match simulated(path.as_ref()) {
            Some((world, name)) => Handle::open(&world, name, false).map(Self::Simulated),
            None => fs::File::open(path).map(Self::Real),
        }
    }

    pub fn create(path: impl AsRef<Path>) -> io::Result<Self> {
        let mut options = OpenOptions::new();
        options.write(true).create(true).truncate(true).open(path)
    }

    pub fn try_lock(&self) -> Result<(), fs::TryLockError> {
        match self {
            Self::Real(file) => file.try_lock(),
            Self::Simulated(_) => Ok(()),
        }
    }

    pub fn write_all_at(&self, bytes: &[u8], at: u64) -> io::Result<()> {
        match self {
            Self::Real(file) => file.write_all_at(bytes, at),
            Self::Simulated(file) => file.write_all_at(bytes, usize::try_from(at).unwrap()),
        }
    }

    pub fn sync_all(&self) -> io::Result<()> {
        match self {
            Self::Real(file) => file.sync_all(),
            Self::Simulated(file) => file.sync_all(),
        }
    }
}

impl Read for File {
    fn read(&mut self, buffer: &mut [u8]) -> io::Result<usize> {
        match self {
            Self::Real(file) => file.read(buffer),
            Self::Simulated(_) => unreachable!("`fs::read` reads these"),
        }
    }
}

impl Write for File {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        match self {
            Self::Real(file) => file.write(bytes),
            Self::Simulated(file) => {
                let id = file.file.unwrap();
                let end = file.world.borrow().now.drive.files[id].seen.len();
                file.write_all_at(bytes, end).map(|()| bytes.len())
            }
        }
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// A real one, or none. What is sent on none leaves the host, and arrives nowhere.
pub struct UdpSocket(pub Option<net::UdpSocket>);

impl UdpSocket {
    pub fn bind(at: impl net::ToSocketAddrs) -> io::Result<Self> {
        net::UdpSocket::bind(at).map(|real| Self(Some(real)))
    }

    pub fn try_clone(&self) -> io::Result<Self> {
        self.real().try_clone().map(|real| Self(Some(real)))
    }

    pub fn set_nonblocking(&self, is_set: bool) -> io::Result<()> {
        let real = self.0.as_ref();
        real.map_or(Ok(()), |real| real.set_nonblocking(is_set))
    }

    pub fn local_addr(&self) -> io::Result<net::SocketAddr> {
        self.real().local_addr()
    }

    pub fn recv_from(&self, buffer: &mut [u8]) -> io::Result<(usize, net::SocketAddr)> {
        self.real().recv_from(buffer)
    }

    fn real(&self) -> &net::UdpSocket {
        self.0.as_ref().expect("a real socket")
    }

    /// In one order with what the disk is asked: nothing leaves unsaved.
    pub fn send_to(&self, bytes: &[u8], to: net::SocketAddr) -> io::Result<usize> {
        if let Some(real) = &self.0 {
            return real.send_to(bytes, to);
        }
        let world = WORLD.with_borrow(Rc::clone);
        let world = &mut *world.borrow_mut();
        world.sends += 1;
        let sent = world.call("send", 2, |now, halves| {
            if halves == 2 {
                let (envelope, frame) = bytes.split_at(Ring::OVERHEAD);
                let number = u128::from_be_bytes(envelope[4..20].try_into().unwrap());
                // Not even one from before a crash. Peers would drop it as a replay.
                if number <= now.number {
                    now.broken("a datagram bears a number that was used before");
                }
                now.sent += 1;
                now.number = number;
                let _ = now.left.insert(frame.into());
            }
        });
        sent.map(|()| bytes.len())
    }
}
