//! Every disk that a crash could leave, and what the host makes of each.
//!
//! A [`Run`] takes the real host through a script on a simulated [`Drive`], and keeps every
//! [`Moment`]. [`Power::cut`] cuts the power at each, and [`judge`] starts the host on what may be
//! left. After a kill, or an operation that fails, there is another run, whose moments are cut in
//! turn.

use std::collections::{BTreeSet, HashSet};
use std::fs;
use std::io::ErrorKind;
use std::net::{Ipv4Addr, SocketAddr};
use std::path::{Path, PathBuf};
use std::rc::Rc;
use std::sync::LazyLock;
use std::sync::atomic::{AtomicU64, Ordering};

use fora::{
    Address, BoardId, DecodeError, Frame, Journal, Label, Limits, Query, Refusal, Save, Station,
    Subject, Topic,
};
use proptest::prelude::*;
use proptest::sample::{Index, select};

use crate::demo::{Scratch, draft, ring};
use crate::host::{Host, Outcome, Ring, look};
use crate::sim::{Drive, FOLDER, Found, Moment, Shared, UdpSocket, WORLD, World};

const NOW: u64 = 1_000_000_000_000;

/// Stations 1 and 2, who send into the void.
static RINGS: LazyLock<[Ring; 2]> = LazyLock::new(|| {
    let nowhere = SocketAddr::from((Ipv4Addr::LOCALHOST, 9));
    [1, 2].map(|station| ring(station, &[nowhere; 2]))
});

/// What station 2 has to say: a beacon from before it heard anything, and then, one at a time, two
/// pieces of news, the end of each, and a label and a read mark that come and go.
static SAID: LazyLock<Vec<Vec<u8>>> = LazyLock::new(|| {
    let board = BoardId::from_bytes(RINGS[1].board);
    let mut peer = Station::new(board, RINGS[1].station, &Limits::default()).unwrap();
    // It has no disk, and never comes back.
    let _ = peer.snapshot().done();
    let mut said = vec![peer.saved().unwrap().beacon().encode()];
    let mut say = |act: &dyn Fn(&mut Station) -> Result<(), Refusal>| {
        act(&mut peer).unwrap();
        let Save::Entry(entry) = peer.save() else {
            unreachable!("each act changes something");
        };
        let news = entry.done();
        said.extend(news.frames(&Limits::default()));
    };
    let send = |to: &str, peer: &mut Station| {
        let mail = draft(to, b"news").unwrap();
        peer.send(NOW, mail).map(drop)
    };
    let owner = Address::new("owner").unwrap();
    let pin = Label::new(Label::PIN).unwrap();
    let on = Subject::Topic(Topic::new("example").unwrap());
    say(&|peer| send("owner", peer));
    say(&|peer| send("astra", peer));
    say(&|peer| peer.retire(["2:1".parse().unwrap()]));
    say(&|peer| peer.retire(["2:2".parse().unwrap()]));
    say(&|peer| peer.label(&owner, &on, &pin));
    say(&|peer| peer.unlabel(&owner, &on, &pin));
    say(&|peer| send("owner", peer));
    say(&|peer| peer.mark_all_read(&owner, &owner));
    say(&|peer| peer.forget_read(&owner, &owner));
    said
});

/// One of these as station 2 says it now, under a number that it has not used.
fn says(what: usize) -> Vec<u8> {
    static COUNT: AtomicU64 = AtomicU64::new(1);
    let number = COUNT.fetch_add(1, Ordering::Relaxed);
    RINGS[1].seal(1, number.into(), &SAID[what])
}

type Opening = fn(u64, &Path, Ring, UdpSocket, Limits) -> Outcome<Host>;

fn start(open: Opening, folder: &Path) -> Outcome<Host> {
    let limits = Limits::default();
    open(NOW, folder, RINGS[0].clone(), UdpSocket(None), limits)
}

/// What happens to a host.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Step {
    Enroll,
    /// Another process takes over, whether or not the last one saved.
    Start,
    Send,
    Retire,
    /// A write that waits for the next save.
    Silent,
    /// A batch that is refused after its first write. Nothing of it stands.
    Halfway,
    Save,
    Fold,
    Beat,
    /// One of the things in [`SAID`] arrives.
    Hear(usize),
    /// An operation from here on fails, in one of its ways.
    Fail(usize, usize),
}
use Step::*;

/// Has a running host do something. Says whether success vouches for all it holds.
fn ask(host: &mut Host, step: Step) -> Outcome<bool> {
    let mail = || draft("owner", b"mail").unwrap();
    match step {
        Send => drop(host.send(NOW, mail())?),
        Silent => {
            let _ = host.station.send(NOW, mail())?;
        }
        Halfway => {
            let never = "2:9".parse()?;
            let before = host.station.board().clone();
            let refused = host.write(|batch| {
                let _ = batch.send(NOW, mail())?;
                batch.retire([never])
            });
            assert!(refused.unwrap_err().is::<Refusal>());
            assert_eq!(*host.station.board(), before);
        }
        Retire => {
            let first = host.station.board().query(Query::all()).next();
            let first = first.map(|entry| entry.id);
            host.write(|batch| batch.retire(first))?;
        }
        Save => host.save()?,
        Fold => {
            // Given up, so another is due.
            drop(host.station.snapshot());
            host.save()?;
        }
        Beat => host.beat()?,
        Hear(what) => drop(host.receive(NOW, &says(what))?),
        Enroll | Start | Fail(..) => unreachable!("not for a running host"),
    }
    Ok(!matches!(step, Hear(_) | Silent | Halfway))
}

/// The boards that a host had, how many of them are vouched for, what left it, and the number of the
/// last run in which something did.
type Past = (Vec<Rc<[u8]>>, usize, BTreeSet<Rc<[u8]>>, u128);

fn past(moment: &Moment) -> Past {
    let run = moment.number >> 64;
    (moment.had.clone(), moment.vouched, moment.left.clone(), run)
}

/// A host and its world.
struct Run {
    world: Shared,
    host: Option<Host>,
    folder: PathBuf,
}

impl Run {
    fn within(world: World, folder: &Path) -> Self {
        Self {
            world: Shared::new(world.into()),
            host: None,
            folder: folder.to_owned(),
        }
    }

    fn at(folder: &Path) -> Self {
        let board = BoardId::from_bytes(RINGS[0].board);
        let empty = Station::new(board, RINGS[0].station, &Limits::default()).unwrap();
        let mut world = World::default();
        world.now.had = vec![empty.board().snapshot().into()];
        Self::within(world, folder)
    }

    fn new(steps: &[Step]) -> Self {
        Self::at(FOLDER.as_ref()).then(steps)
    }

    /// Another process, after a crash at this moment that left this disk.
    fn after(mut now: Moment, crash: &str, drive: Drive) -> Self {
        now.trace.push(crash.into());
        now.drive = drive;
        let world = World {
            now,
            ..World::default()
        };
        Self::within(world, FOLDER.as_ref()).then(&[Start])
    }

    fn then(mut self, steps: &[Step]) -> Self {
        steps.iter().for_each(|step| self.take(*step));
        self
    }

    fn moments(self) -> Vec<Moment> {
        self.world.take().moments
    }

    fn take(&mut self, step: Step) {
        WORLD.set(self.world.clone());
        let mut world = self.world.borrow_mut();
        let (begun, failed, sent) = (world.moments.len(), world.failed.len(), world.now.sent);
        let sends = world.sends;
        world.now.trace.push(format!("[{step:?}]").into());
        let next = world.ways.len();
        if let Fail(after, way) = step {
            let _ = world.fail.insert(next + after, way);
        }
        drop(world);
        let (is_new, mut is_saved) = (matches!(step, Enroll | Start), false);
        if is_new {
            // Whoever runs a host tries again, and then the other way.
            let ways: [Opening; 3] = match step {
                Enroll => [Host::enroll, Host::enroll, Host::reopen],
                _ => [Host::reopen, Host::reopen, Host::enroll],
            };
            self.host = None;
            self.host = ways.iter().find_map(|open| start(*open, &self.folder).ok());
        } else if let (Some(host), false) = (&mut self.host, matches!(step, Fail(..))) {
            let asked = ask(host, step);
            let is_excused = self.world.borrow().failed.len() > failed;
            assert!(asked.is_ok() || is_excused, "{step:?} fails for no reason");
            is_saved = asked.unwrap_or(false);
        }
        let world = &mut *self.world.borrow_mut();
        let Some(host) = &self.host else {
            return world.note("  there is no host");
        };
        let board: Rc<[u8]> = host.station.board().snapshot().into();
        let now = &mut world.now;
        if is_new {
            // What this process did not find is not its past. What it did find is there to stay.
            let found = now.had.iter().rposition(|had| *had == board);
            now.had.truncate(found.map_or(0, |at| at + 1));
            if now.had.len() < now.vouched.max(1) {
                now.broken("a start finds less than a call or a frame had vouched for");
            }
            is_saved = true;
        } else if now.had.last() != Some(&board) {
            now.had.push(board);
        }
        let has_written = world.moments.len() - begun > world.sends - sends;
        // What is safe is not written again.
        let is_idle = !is_new && step != Fold && now.vouched == now.had.len();
        if is_idle && world.failed.is_empty() && has_written {
            now.broken("the disk pays for nothing new");
        }
        // Whatever it had by the end, it may have had before. No frame leaves before all is saved,
        // not even while it starts.
        let (had, all) = (now.had.clone(), now.had.len());
        // A later time alone is not saved. So where there was nothing to write, the first board that
        // holds as much as the last is good enough.
        let sure = if is_new || has_written {
            all
        } else {
            let last = holds(&had[all - 1]);
            let same = had.iter().rev().take_while(|board| holds(board) == last);
            now.vouched.max(all + 1 - same.count())
        };
        for during in &mut world.moments[begun..] {
            during.had.clone_from(&had);
            if during.sent > sent {
                during.vouched = sure;
            }
        }
        if is_saved || now.sent > sent {
            now.vouched = sure;
        }
        world.note("  returned");
    }
}

/// What a board holds, whatever its time.
fn holds(snapshot: &[u8]) -> Vec<u8> {
    let board = BoardId::from_bytes(RINGS[0].board);
    let id = RINGS[0].station;
    let mut station =
        Station::recover(board, id, snapshot, &Journal::default(), &Limits::default()).unwrap();
    let _ = station.snapshot().done();
    station.saved().unwrap().beacon().encode()
}

/// Holds the host to its promises on what a crash left.
///
/// 1. Whatever a call vouched for is there, and whatever is named by any frame that ever left. So no
///    identity is minted twice, and no station that shipped is enrolled again.
/// 2. The board is one the host had.
/// 3. The host starts, unless it was never enrolled, or its journal ends in damage and nothing else
///    would break if that were not there: then it was never synced, and never left.
/// 4. A glance answers as the board does, and not at all if the host does not start.
/// 5. Its next datagram bears a higher number than any that left, though the clock stands still.
fn judge(found: &Found, then: &Moment) -> Result<(), String> {
    let mut world = World::default();
    world.now.drive = Drive::holding(found);
    let world = Shared::new(world.into());
    let boxes = ["owner", "astra"].map(|name| Address::new(name).unwrap());
    let read = |name: &str| {
        let bytes = found.as_ref().and_then(|files| files.get(name));
        bytes.cloned().ok_or_else(|| ErrorKind::NotFound.into())
    };
    let board_id = BoardId::from_bytes(RINGS[0].board);
    let glance = look(board_id, read, |seen| {
        boxes.each_ref().map(|at| seen.unread(at, at).len())
    });
    WORLD.set(world.clone());
    let mut host = match start(Host::reopen, FOLDER.as_ref()) {
        Ok(host) => host,
        Err(_) if glance.is_ok() => return Err("only a glance answers".into()),
        Err(_) if then.vouched == 0 && then.left.is_empty() => return Ok(()),
        Err(error) => {
            let Some(DecodeError::DamagedJournal(at)) = error.downcast_ref() else {
                return Err(format!("the host does not start: {error}"));
            };
            let mut found = found.clone();
            let journal = found.as_mut().and_then(|files| files.get_mut("journal"));
            journal.unwrap().truncate(*at);
            return judge(&found, then);
        }
    };
    let board = host.station.board();
    let snapshot = board.snapshot();
    let Some(at) = then.had.iter().rposition(|had| **had == *snapshot) else {
        return Err("the host never had this board".into());
    };
    if at + 1 < then.vouched {
        return Err("a write is gone that a call or a frame had vouched for".into());
    }
    let unread = glance.map_err(|error| format!("no glance: {error}"))?;
    if unread != boxes.each_ref().map(|at| board.unread_count(at, at)) {
        return Err("a glance differs from the board".into());
    }
    // As a peer might bring them back.
    for frame in &then.left {
        let is_known = match Frame::decode(board_id, frame, &Limits::default()).unwrap() {
            Frame::Delta(delta) => host.station.absorb(NOW, &delta).is_ok(),
            // Of this board, or of one that it grew from.
            Frame::Beacon(_) => then.had[..=at].iter().any(|had| *holds(had) == **frame),
            _ => false,
        };
        if !is_known {
            return Err("a frame had left that the board does not bear out".into());
        }
    }
    // They may bring back a later time.
    let after = host.station.board().snapshot();
    if after != snapshot && holds(&after) != holds(&snapshot) {
        return Err("a frame had left that says what the board lacks".into());
    }
    // The network holds it to this number, but to sign a datagram here takes too long.
    let drive = &world.borrow().now.drive;
    let run = drive.names.seen.get("run").expect("a host that runs");
    let run = u64::from_be_bytes(drive.files[*run].seen[..].try_into().unwrap());
    if u128::from(run) <= then.number >> 64 {
        return Err("the next datagram bears a number that was used before".into());
    }
    Ok(())
}

/// Cuts the power. The same disk after the same past needs no second look.
#[derive(Default)]
struct Power {
    judged: HashSet<(Found, Past)>,
    crashed: HashSet<(BTreeSet<Found>, Past)>,
}

impl Power {
    /// At each of these moments.
    fn cut(&mut self, moments: &[Moment]) {
        for moment in moments {
            for found in moment.drive.after_a_cut() {
                if self.judged.insert((found.clone(), past(moment)))
                    && let Err(why) = judge(&found, moment)
                {
                    let mut moment = moment.clone();
                    moment.trace.push(moment.drive.describe(&found).into());
                    moment.broken(&why);
                }
            }
        }
    }

    /// At each of these moments, and at every moment of what follows a crash at any of them. A peer
    /// hears from the station in between.
    fn cut_after(&mut self, crash: Crash, moments: &[Moment]) {
        self.cut(moments);
        for moment in moments {
            let left = moment.drive.after_a_cut();
            // Where all is sure, a second crash after the same past tells nothing new.
            if left.len() == 1 && !self.crashed.insert((left.clone(), past(moment))) {
                continue;
            }
            let mut go_on = |how: &str, drive| {
                let next = Run::after(moment.clone(), how, drive);
                self.cut(&next.then(&[Beat, Send]).moments());
            };
            match crash {
                Crash::Kill => go_on("KILL", moment.drive.clone()),
                Crash::PowerCut => left.iter().for_each(|found| {
                    go_on(&moment.drive.describe(found), Drive::holding(found));
                }),
            }
        }
    }
}

#[derive(Clone, Copy)]
enum Crash {
    Kill,
    PowerCut,
}

const ASKED: Step = Hear(0);
const NEWS: Step = Hear(1);
const MORE: Step = Hear(2);

/// All that a host does. The first retirement and the second time it hears the news change nothing.
const LIFE: [Step; 17] = [
    Enroll, Retire, Send, NEWS, Send, Retire, Beat, Fold, MORE, ASKED, Silent, Halfway, Beat, Save,
    NEWS, Start, Send,
];

/// This life, with each operation failing in each way it can. What came before is left out.
fn failing(steps: &[Step]) -> impl Iterator<Item = Vec<Moment>> {
    let ways = Run::new(steps).world.take().ways;
    let each = (0..).zip(ways);
    let each = each.flat_map(|(at, ways)| (0..ways).map(move |way| Fail(at, way)));
    each.map(|fail| {
        let run = Run::new(&[fail]).then(steps);
        let from = run.world.borrow().failed[0];
        run.moments().split_off(from)
    })
}

/// A restarted host reads what the last one left.
#[test]
fn a_kill_and_then_a_power_cut_at_any_moment_breaks_no_promise() {
    let mut power = Power::default();
    power.cut_after(Crash::Kill, &Run::new(&LIFE).moments());
    // The end of the second news comes before the news. Each leaves with the next beacon.
    let heard = [1, 3, 4, 2, 5, 6, 7, 8, 9].map(|what| [Hear(what), Beat]);
    let run = Run::new(&[Enroll, Send, Send, Send]).then(heard.as_flattened());
    power.cut_after(Crash::Kill, &run.moments());
}

/// The end of the news brings the time of more news, and nothing else that is not known. What leaves
/// after that says so late a time, which no file has before the next write.
#[test]
fn a_later_time_alone_is_not_vouched_for() {
    let mut power = Power::default();
    let run = Run::new(&[Enroll, NEWS, Retire, Hear(3), Save, ASKED, Beat, Send, Fold]);
    power.cut_after(Crash::Kill, &run.moments());
    // Nor does a beacon that fails to leave write anything.
    let run = Run::new(&[Enroll, NEWS, Retire, Hear(3), Fail(0, 0), Beat]);
    power.cut(&run.moments());
}

#[test]
fn a_second_power_cut_at_any_moment_breaks_no_promise() {
    let run = Run::new(&[Enroll, Send, Fold]);
    Power::default().cut_after(Crash::PowerCut, &run.moments());
}

/// What a dead process failed to sync reads like the rest, and syncing it again proves nothing.
#[test]
fn an_error_a_kill_and_then_a_power_cut_at_any_moment_breaks_no_promise() {
    // In four parts, as this takes the longest.
    std::thread::scope(|scope| {
        for part in 0..4 {
            scope.spawn(move || {
                let mut power = Power::default();
                let lives = failing(&LIFE).skip(part).step_by(4);
                lives.for_each(|moments| power.cut_after(Crash::Kill, &moments));
            });
        }
    });
}

/// The snapshot holds a write that no file held before. The next process sees it, and cannot know
/// that its name was never synced.
#[test]
fn a_restart_does_not_trust_a_snapshot_that_failed() {
    let mut power = Power::default();
    let steps = [Enroll, Fail(0, 0), Send, Fold];
    failing(&steps).for_each(|moments| power.cut_after(Crash::Kill, &moments));
}

/// A few steps, then a crash at some moment. What a power cut leaves is drawn too.
fn life() -> impl Strategy<Value = (Vec<Step>, Index, Option<Index>)> {
    let steps = [Send, Retire, Silent, Halfway, Save, Fold, Beat, Start];
    let plain = prop_oneof![2 => select(steps.to_vec()), 1 => (0..10usize).prop_map(Hear)];
    let fail = (0..12usize, 0..3usize).prop_map(|(after, way)| Fail(after, way));
    let steps = prop::collection::vec(prop_oneof![4 => plain, 1 => fail], 1..6);
    (steps, any::<Index>(), any::<Option<Index>>())
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    #[test]
    fn short_lives_full_of_faults_break_no_promise(lives in prop::collection::vec(life(), 1..5)) {
        let (mut run, mut power) = (Run::new(&[Enroll]), Power::default());
        for (steps, at, disk) in lives {
            let moments = run.then(&steps).moments();
            power.cut(&moments);
            let moment = at.get(&moments).clone();
            let disks = Vec::from_iter(moment.drive.after_a_cut());
            let (how, drive) = match disk.map(|disk| disk.get(&disks)) {
                Some(found) => (moment.drive.describe(found), Drive::holding(found)),
                None => ("KILL".into(), moment.drive.clone()),
            };
            run = Run::after(moment, &how, drive);
        }
        power.cut(&run.moments());
    }
}

/// Otherwise all this would hold for some other file system than the one the host runs on.
#[test]
fn the_real_files_end_up_as_the_simulated_ones() {
    let scratch = Scratch::new().unwrap();
    let folder = scratch.0.join("1");
    let (mut simulated, mut real) = (Run::new(&[]), Run::at(&folder));
    for step in LIFE {
        // What a crash left staged is longer than what comes in its place.
        let staged = ["run.next", "board.next", "journal.next"].map(|name| folder.join(name));
        if folder.exists() {
            for path in &staged {
                fs::write(path, [0; 9_000]).unwrap();
            }
        }
        let _ = [&mut simulated, &mut real].map(|run| run.take(step));
        let drive = &simulated.world.borrow().now.drive;
        for (name, file) in &drive.names.seen {
            let bytes = fs::read(folder.join(name)).unwrap();
            assert_eq!(bytes, drive.files[*file].seen, "{name} after {step:?}");
        }
        for path in &staged {
            if fs::read(path).is_ok_and(|bytes| bytes == [0; 9_000]) {
                fs::remove_file(path).unwrap();
            }
        }
        // The lock is the one file that is not simulated.
        let count = fs::read_dir(&folder).unwrap().count();
        assert_eq!(count, drive.names.seen.len() + 1);
    }
}
