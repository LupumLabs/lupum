use std::collections::BTreeMap;
use std::fs::{self, File};
use std::io::{self, ErrorKind, Read, Write};
use std::net::Ipv4Addr;
use std::num::{NonZeroU32, NonZeroUsize};
use std::path::{Path, PathBuf};
use std::time::Duration;

use fora::{
    Address, Board, DecodeError, Delta, Glance, Journal, Label, Limits, Query, Refusal, Station,
    Subject, ThreadId,
};

use crate::demo::{Scratch, draft, fleet, ring, secret};
use crate::host::{Disk, Heard, Host, Outcome, Peer, Ring, glance, look, read_within};
use crate::sim::UdpSocket;

const NOW: u64 = 1_000_000_000_000;

/// Waits for loopback to hand over what was just sent.
fn waiting(host: &Host) -> Vec<Vec<u8>> {
    let mut datagrams = Vec::new();
    let mut quiet = 0;
    while quiet < 3 {
        match host.poll().unwrap() {
            Some(datagram) => {
                quiet = 0;
                datagrams.push(datagram);
            }
            None => {
                quiet += 1;
                std::thread::sleep(Duration::from_millis(1));
            }
        }
    }
    datagrams
}

/// Hands every waiting datagram over, unless `lose` picks it. Counts those handled.
fn exchange(hosts: &mut [Host], now: u64, mut lose: impl FnMut() -> bool) -> usize {
    let mut handled = 0;
    for host in hosts {
        for datagram in waiting(host) {
            if !lose() {
                let _ = host.receive(now, &datagram).unwrap();
                handled += 1;
            }
        }
    }
    handled
}

/// Every host beats, and all that follows is heard.
fn settle(hosts: &mut [Host]) {
    hosts.iter_mut().for_each(|host| host.beat().unwrap());
    while exchange(hosts, NOW, || false) > 0 {}
}

fn agree(hosts: &[Host]) -> bool {
    let live = |host: &Host| -> Vec<_> {
        let board = host.station.board();
        let all = Query::all().limit(NonZeroUsize::MAX);
        board
            .query(&all)
            .entries
            .iter()
            .map(|entry| entry.id)
            .collect()
    };
    hosts.windows(2).all(|pair| {
        live(&pair[0]) == live(&pair[1])
            && pair[0].station.board().seen() == pair[1].station.board().seen()
    })
}

fn address(raw: &str) -> Address {
    Address::new(raw).unwrap()
}

/// Station 1 as its files have it. It knows no peers.
fn revive(folder: &Path) -> Outcome<Host> {
    let socket = UdpSocket::bind((Ipv4Addr::LOCALHOST, 0))?;
    Host::reopen(folder, ring(1, &[]), socket, Limits::default())
}

/// Makes the disk refuse every write, until [`mend`].
fn jam(folder: &Path) {
    fs::rename(folder.join("journal"), folder.join("aside")).unwrap();
    fs::create_dir(folder.join("journal")).unwrap();
    fs::create_dir(folder.join("board.next")).unwrap();
}

fn mend(folder: &Path) {
    fs::remove_dir(folder.join("board.next")).unwrap();
    fs::remove_dir(folder.join("journal")).unwrap();
    fs::rename(folder.join("aside"), folder.join("journal")).unwrap();
}

/// Station 1 hears news, answers it, labels it, and retires it. Returns its journal, and its board
/// before and after each entry.
fn journalled(folder: &Path) -> (Vec<u8>, Vec<Board>) {
    let mut hosts = fleet(folder, &[Limits::default(); 2]).unwrap();
    let mut boards = vec![hosts[0].station.board().clone()];
    let mut keep = |host: &Host| boards.push(host.station.board().clone());
    let news = draft("owner", b"news").unwrap();
    let news = hosts[1].send(NOW, news).unwrap();
    let _ = exchange(&mut hosts[..1], NOW, || false);
    // Not saved yet. The answer must take it along.
    keep(&hosts[0]);
    let entry = hosts[0].station.board().query(&Query::all()).entries[0];
    let mut answer = draft("astra", b"answer").unwrap();
    answer.reply = Some(entry.reply());
    let _ = hosts[0].send(NOW, answer).unwrap();
    keep(&hosts[0]);
    let (owner, pin) = (address("owner"), Label::new(Label::PIN).unwrap());
    let on = Subject::Message(news);
    let label = |station: &mut Station| Ok(((), station.label(&owner, &on, &pin)?));
    hosts[0].write(label).unwrap();
    keep(&hosts[0]);
    let retire = |station: &mut Station| Ok(((), station.retire([news])?));
    hosts[0].write(retire).unwrap();
    keep(&hosts[0]);
    (fs::read(folder.join("1/journal")).unwrap(), boards)
}

#[test]
fn a_lossy_network_only_delays_a_large_repair_and_then_falls_silent() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(&scratch.0, &[Limits::default(); 3]).unwrap();
    for n in 0..120 {
        let body = vec![b'x'; 1_500 + n];
        let _ = hosts[n % 3]
            .send(NOW, draft("owner", &body).unwrap())
            .unwrap();
    }
    // Every first copy is lost. Afterwards one datagram in three is.
    let _ = exchange(&mut hosts, NOW, || true);
    let mut count = 0;
    let mut one_in_three = || {
        count += 1;
        count % 3 == 0
    };
    let mut beats = 0;
    while !agree(&hosts) {
        beats += 1;
        assert!(beats < 40, "repair does not finish");
        hosts.iter_mut().for_each(|host| host.beat().unwrap());
        for _ in 0..3 {
            let _ = exchange(&mut hosts, NOW, &mut one_in_three);
        }
    }
    assert_eq!(hosts[0].station.board().len(), 120);

    // Six beacons, and no answer to any of them.
    hosts.iter_mut().for_each(|host| host.beat().unwrap());
    assert_eq!(exchange(&mut hosts, NOW, || false), 6);
    assert_eq!(exchange(&mut hosts, NOW, || false), 0);
}

#[test]
fn a_crash_after_saving_loses_nothing_and_reuses_no_identity() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(&scratch.0, &[Limits::default(); 2]).unwrap();
    // Saved, then the process dies before a single frame leaves.
    let first = hosts[0]
        .station
        .send(NOW, draft("owner", b"first").unwrap())
        .unwrap();
    hosts[0].snapshot_due = true;
    hosts[0].save().unwrap();
    let addresses = [0, 1].map(|n: usize| hosts[n].socket.local_addr().unwrap());

    let dead = hosts.remove(0);
    let folder = scratch.0.join("1");
    let again = Disk::open(&folder);
    assert!(again.is_err(), "two processes would share one station");
    let socket = dead.socket.try_clone().unwrap();
    drop(dead);
    let revived = Host::reopen(&folder, ring(1, &addresses), socket, Limits::default()).unwrap();
    hosts.insert(0, revived);

    let second = hosts[0]
        .send(NOW, draft("owner", b"second").unwrap())
        .unwrap();
    assert_ne!(first.id, second);
    // It has more to give, not to ask. Its peer notices, and asks.
    hosts[0].beat().unwrap();
    for _ in 0..3 {
        let _ = exchange(&mut hosts, NOW, || false);
    }
    assert!(hosts[1].station.board().message(first.id).is_some());
    assert!(agree(&hosts));
}

/// What a power cut leaves half written had not left this host. The next write must not follow it.
#[test]
fn a_host_drops_what_a_crash_cut_short() {
    let scratch = Scratch::new().unwrap();
    let (whole, boards) = journalled(&scratch.0);
    let folder = scratch.0.join("1");
    let snapshot = fs::read(folder.join("board")).unwrap();
    let count = |cut| Journal::read(&whole[..cut]).unwrap().into_iter().count();
    let is_end = |cut: &usize| *cut == 0 || count(*cut) > count(*cut - 1);
    let ends: Vec<_> = (0..=whole.len()).filter(is_end).collect();
    assert_eq!(ends.len(), boards.len());
    // Cut after an entry, one byte later, and one byte short of the next.
    let near = |cut: &usize| ends.iter().any(|end| end.abs_diff(*cut) <= 1);
    for cut in (0..=whole.len()).filter(near) {
        fs::write(folder.join("board"), &snapshot).unwrap();
        fs::write(folder.join("journal"), &whole[..cut]).unwrap();
        let mut host = revive(&folder).unwrap();
        let held = ends.iter().rposition(|end| *end <= cut).unwrap();
        assert_eq!(*host.station.board(), boards[held], "cut at {cut}");
        let _ = host.send(NOW, draft("owner", b"next").unwrap()).unwrap();
        let board = host.station.board().clone();
        drop(host);
        assert_eq!(*revive(&folder).unwrap().station.board(), board);
    }
}

/// A crash can leave either file with a name that was never synced. If the station went on from
/// that, and a power cut brought the old one back, writes that peers hold would be minted again.
#[test]
fn a_restarted_host_saves_before_all_else() {
    let scratch = Scratch::new().unwrap();
    drop(fleet(&scratch.0, &[Limits::default(); 1]).unwrap());
    let folder = scratch.0.join("1");
    for staged in ["board.next", "journal.next"] {
        fs::create_dir(folder.join(staged)).unwrap();
        assert!(revive(&folder).is_err());
        fs::remove_dir(folder.join(staged)).unwrap();
        assert!(revive(&folder).is_ok());
    }
}

/// A skipped entry could free an identity that peers already hold.
#[test]
fn a_damaged_journal_stops_the_host_and_stays_as_it_is() {
    let scratch = Scratch::new().unwrap();
    let (mut damaged, _) = journalled(&scratch.0);
    let folder = scratch.0.join("1");
    damaged[40] ^= 1;
    fs::write(folder.join("journal"), &damaged).unwrap();
    for error in [
        revive(&folder).err().unwrap(),
        glance(&folder, u64::MAX).unwrap_err(),
    ] {
        assert_eq!(error.downcast_ref(), Some(&DecodeError::DamagedJournal(0)));
    }
    assert_eq!(fs::read(folder.join("journal")).unwrap(), damaged);
}

/// What a passer-by finds unread for the owner.
fn unread(glance: Outcome<Glance>) -> usize {
    let owner = address("owner");
    glance.unwrap().unread(&owner, &owner).count
}

fn files(folder: &Path) -> BTreeMap<PathBuf, Vec<u8>> {
    let paths = fs::read_dir(folder)
        .unwrap()
        .map(|file| file.unwrap().path());
    paths
        .map(|path| (path.clone(), fs::read(path).unwrap()))
        .collect()
}

/// The host holds its lock, and its snapshot is still the empty one.
#[test]
fn a_passer_by_sees_the_last_write_of_a_running_host_and_leaves_no_trace() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(&scratch.0, &[Limits::default(); 1]).unwrap();
    let folder = scratch.0.join("1");
    let snapshot = fs::read(folder.join("board")).unwrap();
    let sees = |held| {
        let before = files(&folder);
        assert_eq!(unread(glance(&folder, u64::MAX)), held);
        assert_eq!(files(&folder), before);
    };
    for sent in 1..=3 {
        let news = draft("owner", b"news").unwrap();
        let _ = hosts[0].send(NOW, news).unwrap();
        sees(sent);
    }
    assert_eq!(fs::read(folder.join("board")).unwrap(), snapshot);
    // Nor does it clear away what a crash cut short.
    let journal = fs::read(folder.join("journal")).unwrap();
    fs::write(folder.join("journal"), &journal[..journal.len() - 1]).unwrap();
    sees(2);
}

/// The snapshot is replaced, and the journal emptied, right after the first of the two is read.
#[test]
fn a_passer_by_loses_nothing_to_a_new_snapshot() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(&scratch.0, &[Limits::default(); 1]).unwrap();
    let folder = scratch.0.join("1");
    let _ = hosts[0]
        .send(NOW, draft("owner", b"news").unwrap())
        .unwrap();
    let mut reads = 0;
    let glance = look(|name| {
        let bytes = fs::read(folder.join(name));
        reads += 1;
        hosts[0].snapshot_due = reads == 1;
        hosts[0].save().unwrap();
        bytes
    });
    assert_eq!((unread(glance), reads), (1, 2));
    assert_eq!(fs::read(folder.join("journal")).unwrap(), []);
}

/// Entries of one length line up. A read that began in the old journal and went on in a new one would
/// look whole, and lack the first of the new entries.
#[test]
fn a_passer_by_reads_the_old_journal_to_its_end() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(&scratch.0, &[Limits::default(); 1]).unwrap();
    let folder = scratch.0.join("1");
    let mut send = |due| {
        hosts[0].snapshot_due = due;
        hosts[0].save().unwrap();
        let news = draft("owner", b"news").unwrap();
        let _ = hosts[0].send(NOW, news).unwrap();
        fs::metadata(folder.join("journal")).unwrap().len()
    };
    let one = send(false);
    let slow = look(|name| {
        let mut file = File::open(folder.join(name))?;
        let mut bytes = Vec::new();
        if name == "journal" {
            let _ = (&file).take(one).read_to_end(&mut bytes)?;
            assert_eq!([send(true), send(false)], [one, 2 * one]);
        }
        let _ = file.read_to_end(&mut bytes)?;
        Ok(bytes)
    });
    assert_eq!(unread(slow), 1);
    assert_eq!(unread(glance(&folder, u64::MAX)), 3);
}

/// The entry it began lacks one byte, and the next one written ends in that byte. No checksum could
/// tell, and the mail was never recovered.
#[test]
fn a_passer_by_cannot_finish_a_lost_entry_with_the_end_of_another() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(&scratch.0, &[Limits::default(); 1]).unwrap();
    let folder = scratch.0.join("1");
    let path = folder.join("journal");
    let _ = hosts[0].send(NOW, draft("owner", b"lost").unwrap());
    drop(hosts);
    let lost = fs::read(&path).unwrap();
    fs::write(&path, &lost[..lost.len() - 1]).unwrap();
    let slow = look(|name| {
        let mut file = File::open(folder.join(name))?;
        let mut bytes = Vec::new();
        let _ = file.read_to_end(&mut bytes)?;
        if name == "journal" {
            let mut host = revive(&folder).unwrap();
            let _ = host.send(NOW, draft("other", b"last").unwrap());
            let next = fs::read(&path)?;
            assert_eq!((next.len(), next.last()), (lost.len(), lost.last()));
            let _ = file.read_to_end(&mut bytes)?;
        }
        Ok(bytes)
    });
    assert_eq!(unread(slow), 0);
}

/// Cut at the ceiling, a journal would pass for one that a crash cut short.
#[test]
fn a_file_past_the_ceiling_is_an_error_and_not_an_old_answer() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(&scratch.0, &[Limits::default(); 1]).unwrap();
    let folder = scratch.0.join("1");
    for _ in 0..2 {
        let _ = hosts[0]
            .send(NOW, draft("owner", b"news").unwrap())
            .unwrap();
    }
    for longer in ["journal", "board"] {
        let len = fs::metadata(folder.join(longer)).unwrap().len();
        assert_eq!(unread(glance(&folder, len)), 2);
        let error = glance(&folder, len - 1).unwrap_err();
        let error: &io::Error = error.downcast_ref().unwrap();
        assert_eq!(error.kind(), ErrorKind::FileTooLarge);
        hosts[0].snapshot_due = true;
        hosts[0].save().unwrap();
    }
    // One byte too many is enough to tell.
    let mut long = io::repeat(0).take(1_000);
    assert!(read_within(&mut long, 10).is_err());
    assert_eq!(long.limit(), 1_000 - 11);
}

#[test]
fn a_crash_before_the_journal_is_emptied_changes_nothing() {
    let scratch = Scratch::new().unwrap();
    let (whole, _) = journalled(&scratch.0);
    let folder = scratch.0.join("1");
    let mut host = revive(&folder).unwrap();
    let _ = host.send(NOW, draft("astra", b"more").unwrap()).unwrap();
    let held = fs::read(folder.join("journal")).unwrap();
    assert!(!held.is_empty());
    host.snapshot_due = true;
    // Until there is a new snapshot, the journal stays.
    fs::create_dir(folder.join("board.next")).unwrap();
    assert!(host.save().is_err());
    assert_eq!(fs::read(folder.join("journal")).unwrap(), held);
    fs::remove_dir(folder.join("board.next")).unwrap();
    // Nor does it matter if the snapshot is new and the journal is not.
    fs::create_dir(folder.join("journal.next")).unwrap();
    assert!(host.save().is_err() && host.snapshot_due);
    assert_eq!(fs::read(folder.join("journal")).unwrap(), held);
    let (astra, passing) = (address("astra"), glance(&folder, u64::MAX).unwrap());
    assert_eq!(
        passing.unread(&astra, &astra).count,
        host.station.board().len()
    );
    fs::remove_dir(folder.join("journal.next")).unwrap();
    host.save().unwrap();
    assert_eq!(fs::read(folder.join("journal")).unwrap(), []);
    drop(host);

    fs::write(folder.join("journal"), &whole).unwrap();
    for body in [b"one", b"two"] {
        let mut host = revive(&folder).unwrap();
        let _ = host.send(NOW, draft("owner", body).unwrap()).unwrap();
        let board = host.station.board().clone();
        drop(host);
        assert_eq!(*revive(&folder).unwrap().station.board(), board);
    }
}

/// Even one that takes several datagrams.
#[test]
fn a_batch_is_recovered_whole_or_not_at_all() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(&scratch.0, &[Limits::default(); 2]).unwrap();
    let batch = |station: &mut Station| {
        let send = |_| {
            Ok(station
                .send(NOW, draft("owner", &[b'x'; 4_000]).unwrap())?
                .delta)
        };
        let sent: Result<Vec<_>, Refusal> = (0..4).map(send).collect();
        Ok(((), Delta::join(sent?)?))
    };
    hosts[0].write(batch).unwrap();
    assert!(waiting(&hosts[1]).len() > 1);
    drop(hosts);
    let folder = scratch.0.join("1");
    let [snapshot, whole] = ["board", "journal"].map(|name| fs::read(folder.join(name)).unwrap());
    for (len, held) in [(whole.len(), 4), (whole.len() - 1, 0)] {
        fs::write(folder.join("board"), &snapshot).unwrap();
        fs::write(folder.join("journal"), &whole[..len]).unwrap();
        assert_eq!(revive(&folder).unwrap().station.board().len(), held);
    }
}

/// It adds nothing to what was seen, and no later time.
#[test]
fn a_retirement_alone_is_news() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(&scratch.0, &[Limits::default(); 2]).unwrap();
    let brief = draft("owner", b"brief").unwrap();
    let brief = hosts[1].send(NOW, brief).unwrap();
    let _ = exchange(&mut hosts, NOW, || false);
    hosts[0].save().unwrap();
    let retire = |station: &mut Station| Ok(((), station.retire([brief])?));
    hosts[1].write(retire).unwrap();
    let _ = exchange(&mut hosts[..1], NOW, || false);
    hosts[0].save().unwrap();
    drop(hosts);
    let host = revive(&scratch.0.join("1")).unwrap();
    assert!(host.station.board().is_empty());
}

/// A frame can say nothing new but how late it is. The next stamp must still be later.
#[test]
fn a_later_time_is_kept_when_nothing_else_is_new() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(&scratch.0, &[Limits::default(); 2]).unwrap();
    let brief = draft("owner", b"brief").unwrap();
    let brief = hosts[1].send(NOW, brief).unwrap();
    let _ = exchange(&mut hosts, NOW, || false);
    for host in &mut hosts {
        let retire = |station: &mut Station| Ok(((), station.retire([brief])?));
        host.write(retire).unwrap();
    }
    let late = draft("owner", b"late").unwrap();
    let _ = hosts[1].send(NOW + 9, late).unwrap();
    let _ = exchange(&mut hosts, NOW, || true);
    let nobody = Station::new(NonZeroU32::MAX, Limits::default()).unwrap();
    let owed = hosts[1].station.board().owed(&nobody.board().beacon());
    let retired = owed.atoms().next().unwrap().frames(&Limits::default());
    let before = hosts[0].station.board().clone();
    let datagram = hosts[1].ring.seal(&retired[0]);
    let _ = hosts[0].receive(NOW, &datagram).unwrap();
    let board = hosts[0].station.board().clone();
    assert!(board.seen() == before.seen() && board.horizon() > before.horizon());
    hosts[0].save().unwrap();
    drop(hosts);
    let host = revive(&scratch.0.join("1")).unwrap();
    assert_eq!(*host.station.board(), board);
}

/// Half an entry with a whole one after it would be damage, and end this station.
#[test]
fn a_failed_append_does_not_spoil_the_next() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(&scratch.0, &[Limits::default(); 2]).unwrap();
    let folder = scratch.0.join("1");
    let _ = hosts[0].send(NOW, draft("owner", b"one").unwrap()).unwrap();
    jam(&folder);
    let two = draft("owner", b"two").unwrap();
    assert!(hosts[0].send(NOW, two).is_err());
    mend(&folder);
    // It may have left anything, and whoever has the file open must keep it as it was.
    let path = folder.join("journal");
    let mut journal = fs::OpenOptions::new().append(true).open(path).unwrap();
    journal.write_all(&[0; 1_000]).unwrap();
    let left = journal.metadata().unwrap().len();
    settle(&mut hosts);
    assert_eq!(journal.metadata().unwrap().len(), left);
    assert!(agree(&hosts));
    let board = hosts[0].station.board().clone();
    assert_eq!(board.len(), 2);
    drop(hosts);
    assert_eq!(*revive(&folder).unwrap().station.board(), board);
}

/// Station 3 minted two identities twice. Retiring the first drops the label under the second, so
/// the twin's second write no longer clashes, but only if the journal keeps the two in that order.
#[test]
fn a_datagram_taken_in_parts_is_replayed_in_parts() {
    let scratch = Scratch::new().unwrap();
    let limits = Limits::default();
    let mut hosts = fleet(&scratch.0, &[limits; 2]).unwrap();
    let three = || Station::new(NonZeroU32::new(3).unwrap(), limits).unwrap();
    let news = || draft("owner", b"news").unwrap();

    let mut held = three();
    let first = held.send(NOW, news()).unwrap();
    let (owner, pin) = (address("owner"), Label::new(Label::PIN).unwrap());
    let label = held.label(&owner, &Subject::Message(first.id), &pin);
    for delta in [&first.delta, &label.unwrap()] {
        let _ = hosts[0].station.absorb(NOW, delta).unwrap();
    }
    hosts[0].snapshot_due = true;
    hosts[0].save().unwrap();

    let mut twin = three();
    let sent = [(); 2].map(|()| twin.send(NOW, news()).unwrap());
    let retired = twin.retire([first.id]).unwrap();
    let whole = Delta::join([retired, sent[1].delta.clone()]).unwrap();
    let datagram = hosts[1].ring.seal(&whole.frames(&limits)[0]);
    let heard = hosts[0].receive(NOW, &datagram).unwrap();
    assert_eq!((heard.retired, heard.refused), (vec![first.id], 0));
    hosts[0].save().unwrap();
    let board = hosts[0].station.board().clone();
    assert!(board.is_empty() && board.label_count() == 0);
    drop(hosts);
    let folder = scratch.0.join("1");
    assert_eq!(unread(glance(&folder, u64::MAX)), 0);
    assert_eq!(*revive(&folder).unwrap().station.board(), board);
}

/// Mail that comes and goes leaves a small board. What waits for the disk must stay small too.
#[test]
fn what_waits_for_a_broken_disk_is_bounded() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(&scratch.0, &[Limits::default(); 2]).unwrap();
    let folder = scratch.0.join("1");
    jam(&folder);
    for _ in 0..40 {
        let passing = draft("owner", &[b'x'; 4_000]).unwrap();
        let passing = hosts[1].send(NOW, passing).unwrap();
        let retire = |station: &mut Station| Ok(((), station.retire([passing])?));
        hosts[1].write(retire).unwrap();
        let _ = exchange(&mut hosts[..1], NOW, || false);
        assert!(hosts[0].pending.len() <= 1 << 16);
    }
    let board = hosts[0].station.board().clone();
    assert!(board.is_empty() && board.seen() == hosts[1].station.board().seen());
    mend(&folder);
    hosts[0].save().unwrap();
    drop(hosts);
    assert_eq!(*revive(&folder).unwrap().station.board(), board);
}

/// A closure that keeps its delta to itself tells neither the journal nor the peers.
#[test]
fn a_write_that_hands_back_nothing_is_still_saved() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(&scratch.0, &[Limits::default(); 1]).unwrap();
    let kept = |station: &mut Station| {
        let sent = station.send(NOW, draft("owner", b"kept").unwrap())?;
        Ok((sent.id, Delta::default()))
    };
    let _ = hosts[0].write(kept).unwrap();
    let board = hosts[0].station.board().clone();
    drop(hosts);
    assert_eq!(
        *revive(&scratch.0.join("1")).unwrap().station.board(),
        board
    );
}

/// Over its life, a board costs the disk a few times what was written to it, however full it is.
#[test]
fn the_disk_pays_for_changes_and_not_for_the_board() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(&scratch.0, &[Limits::default(); 1]).unwrap();
    let folder = scratch.0.join("1");
    let size = |name| fs::metadata(folder.join(name)).unwrap().len();
    let (mut changed, mut written) = (0, 0);
    let (mut board, mut journal) = (size("board"), 0);
    for _ in 0..100 {
        let _ = hosts[0]
            .send(NOW, draft("owner", &[b'x'; 4_000]).unwrap())
            .unwrap();
        changed += 4_000;
        written += if size("board") == board {
            size("journal") - journal
        } else {
            size("board")
        };
        (board, journal) = (size("board"), size("journal"));
        assert!(journal <= board.max(1 << 16));
    }
    assert!(written < 3 * changed, "{written} bytes for {changed}");
    let _ = hosts[0]
        .send(NOW, draft("owner", b"short").unwrap())
        .unwrap();
    assert!(size("board") == board && size("journal") < journal + 150);
}

/// Starting with less than it had would mint what its peers already hold.
#[test]
fn a_station_that_lost_a_file_cannot_write() {
    let scratch = Scratch::new().unwrap();
    let limits = Limits::default();
    let mut hosts = fleet(&scratch.0, &[limits; 2]).unwrap();
    let news = draft("owner", b"news").unwrap();
    let _ = hosts[0].send(NOW, news).unwrap();
    let _ = exchange(&mut hosts, NOW, || false);

    let addresses = [0, 1].map(|n: usize| hosts[n].socket.local_addr().unwrap());
    let folder = scratch.0.join("1");
    drop(hosts.remove(0));
    for lost in ["board", "journal"] {
        fs::rename(folder.join(lost), folder.join("aside")).unwrap();
        assert!(glance(&folder, u64::MAX).is_err() && !folder.join(lost).exists());
        for start in [Host::reopen, Host::enrol] {
            let socket = UdpSocket::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
            assert!(start(&folder, ring(1, &addresses), socket, limits).is_err());
        }
        fs::rename(folder.join("aside"), folder.join(lost)).unwrap();
    }
    assert_eq!(revive(&folder).unwrap().station.board().len(), 1);
}

/// A replay must not buy disk writes either, nor may a write that is refused.
#[test]
fn agreement_costs_no_disk() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(&scratch.0, &[Limits::default(); 2]).unwrap();
    let _ = hosts[1]
        .send(NOW, draft("owner", b"news").unwrap())
        .unwrap();
    let delta = waiting(&hosts[0]).remove(0);
    let _ = hosts[0].receive(NOW, &delta).unwrap();
    hosts[1].beat().unwrap();
    let beacon = waiting(&hosts[0]).remove(0);

    hosts[0].save().unwrap();
    jam(&scratch.0.join("1"));
    for replay in [&delta, &beacon, &delta, &beacon] {
        assert_eq!(hosts[0].receive(NOW, replay).unwrap(), Heard::default());
    }
    let never = "2:9".parse().unwrap();
    let refused = hosts[0].write(|station| Ok(((), station.retire([never])?)));
    assert!(refused.unwrap_err().is::<Refusal>());
    hosts[0].beat().unwrap();
}

/// Otherwise a restart would forget a write that a peer already holds.
#[test]
fn nothing_leaves_while_the_disk_refuses() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(&scratch.0, &[Limits::default(); 2]).unwrap();
    jam(&scratch.0.join("1"));
    assert!(
        hosts[0]
            .send(NOW, draft("owner", b"unsaved").unwrap())
            .is_err()
    );

    // A beacon would draw the unsaved message out just as well.
    hosts[1].beat().unwrap();
    for datagram in waiting(&hosts[0]) {
        assert!(hosts[0].receive(NOW, &datagram).is_err());
    }
    assert_eq!(waiting(&hosts[1]), Vec::<Vec<u8>>::new());

    mend(&scratch.0.join("1"));
    settle(&mut hosts);
    assert_eq!(hosts[1].station.board().len(), 1);
}

/// The first write of a refused batch stands, so it must be saved before any peer can learn of it.
#[test]
fn a_batch_refused_halfway_is_still_saved_before_it_leaves() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(&scratch.0, &[Limits::default(); 2]).unwrap();
    let blocked = scratch.0.join("1/board.next");
    fs::create_dir(&blocked).unwrap();
    let refused = hosts[0].write(|station| {
        let sent = station.send(NOW, draft("owner", b"first").unwrap())?;
        let never = "2:9".parse().unwrap();
        Ok(((), Delta::join([sent.delta, station.retire([never])?])?))
    });
    assert!(refused.is_err());
    assert!(hosts[0].beat().is_err());
    assert_eq!(waiting(&hosts[1]), Vec::<Vec<u8>>::new());

    fs::remove_dir(&blocked).unwrap();
    settle(&mut hosts);
    assert_eq!(hosts[1].station.board().len(), 1);
    assert!(agree(&hosts));
}

/// The board is the only ledger: a restarted host finds what to drop in its own snapshot.
#[test]
fn a_restarted_host_sweeps_what_nobody_needs_in_one_datagram() {
    let scratch = Scratch::new().unwrap();
    let limits = Limits::default();
    let mut hosts = fleet(&scratch.0, &[limits; 2]).unwrap();
    let (owner, worker) = (address("owner"), address("worker"));
    let mute = Label::new(Label::MUTE).unwrap();
    let mut threads = Vec::new();
    for _ in 0..5 {
        let id = hosts[0]
            .send(NOW, draft("owner", b"work").unwrap())
            .unwrap();
        threads.push(id);
        let on = Subject::Thread(ThreadId::new(id));
        hosts[0]
            .write(|station| Ok(((), station.label(&owner, &on, &mute)?)))
            .unwrap();
    }
    for reader in [&owner, &worker] {
        hosts[0]
            .write(|station| Ok(((), station.mark_all_read(reader, &owner)?)))
            .unwrap();
    }
    let open = Subject::Thread(ThreadId::new(threads.pop().unwrap()));
    hosts[0]
        .write(|station| Ok(((), station.retire(threads)?)))
        .unwrap();
    settle(&mut hosts);

    let addresses = [0, 1].map(|n: usize| hosts[n].socket.local_addr().unwrap());
    let dead = hosts.remove(0);
    let socket = dead.socket.try_clone().unwrap();
    drop(dead);
    let folder = scratch.0.join("1");
    hosts.insert(
        0,
        Host::reopen(&folder, ring(1, &addresses), socket, limits).unwrap(),
    );
    let finished = |subject: &Subject| *subject != open;
    let departed = |reader: &Address| *reader == worker;
    assert_eq!(hosts[0].sweep(finished, departed).unwrap(), 5);
    let datagrams = waiting(&hosts[1]);
    assert_eq!(datagrams.len(), 1);
    let _ = hosts[1].receive(NOW, &datagrams[0]).unwrap();

    for host in &hosts {
        let board = host.station.board();
        let labels: Vec<_> = board.tagged_subjects().collect();
        assert_eq!(labels, [(&owner, &open, &mute)]);
        assert_eq!(board.readers().collect::<Vec<_>>(), [(&owner, &owner)]);
    }
    // Nothing is left to drop, so nothing is said.
    assert_eq!(hosts[0].sweep(finished, departed).unwrap(), 0);
    assert_eq!(waiting(&hosts[1]), Vec::<Vec<u8>>::new());
}

#[test]
fn only_an_enrolled_peer_of_this_board_is_heard() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(&scratch.0, &[Limits::default(); 2]).unwrap();
    let kept = hosts[0]
        .send(NOW, draft("owner", b"keep").unwrap())
        .unwrap();
    let _ = exchange(&mut hosts, NOW, || false);
    let retire = hosts[1].station.retire([kept]).unwrap();
    let frame = retire.frames(&Limits::default()).remove(0);
    let honest = hosts[1].ring.seal(&frame);

    let (addresses, limits) = ([hosts[0].ring.peers[&2].at; 2], Limits::default());
    let mut elsewhere = ring(2, &addresses);
    elsewhere.board = *b"some other board";
    let mut stolen_name = ring(2, &addresses);
    stolen_name.key = secret(3);
    let mut forged = vec![
        Vec::new(),
        frame.clone(),
        elsewhere.seal(&frame),
        stolen_name.seal(&frame),
        ring(3, &addresses).seal(&frame),
        ring(1, &addresses).seal(&frame),
    ];
    forged.extend((0..honest.len()).map(|at| {
        let mut altered = honest.clone();
        altered[at] ^= 1;
        altered
    }));
    for datagram in &forged {
        assert_eq!(hosts[0].receive(NOW, datagram).unwrap(), Heard::default());
    }
    // Not even one key enrolled twice lets a station pass for the other.
    let (key, at) = (hosts[0].ring.peers[&2].key, addresses[0]);
    let twin = Peer {
        key,
        at,
        answered: false,
    };
    let _ = hosts[0].ring.peers.insert(3, twin);
    let mut renamed = honest.clone();
    renamed[3] = 3;
    assert_eq!(hosts[0].receive(NOW, &renamed).unwrap(), Heard::default());
    assert!(hosts[0].station.board().message(kept).is_some());

    assert_eq!(hosts[0].receive(NOW, &honest).unwrap().retired, [kept]);
    assert!(honest.len() <= limits.max_frame_bytes + Ring::OVERHEAD);
}

#[test]
fn a_replayed_beacon_buys_one_repair_and_cannot_choose_who_gets_it() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(&scratch.0, &[Limits::default(); 2]).unwrap();
    let beacon = hosts[1]
        .ring
        .seal(&hosts[1].station.board().beacon().encode());
    let _ = hosts[0]
        .send(NOW, draft("owner", b"news").unwrap())
        .unwrap();
    let _ = exchange(&mut hosts, NOW, || true);

    let attacker = UdpSocket::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    attacker.set_nonblocking(true).unwrap();
    let victim = hosts[0].socket.local_addr().unwrap();
    for _ in 0..50 {
        let _ = attacker.send_to(&beacon, victim).unwrap();
    }
    let _ = exchange(&mut hosts[..1], NOW, || false);
    assert_eq!(waiting(&hosts[1]).len(), 1);
    assert!(attacker.recv_from(&mut [0; 16]).is_err());
}

/// One peer's fast clock costs its own messages a delay, and nobody else's.
#[test]
fn a_fast_clock_does_not_hold_back_what_travels_with_it() {
    let scratch = Scratch::new().unwrap();
    let limits = Limits::default();
    let mut hosts = fleet(&scratch.0, &[limits; 3]).unwrap();
    let early = NOW + 2 * limits.max_lead;
    let sound = hosts[0]
        .send(NOW, draft("owner", b"sound").unwrap())
        .unwrap();
    let _ = exchange(&mut hosts[1..2], NOW, || false);
    let fast = hosts[1]
        .send(early, draft("owner", b"fast").unwrap())
        .unwrap();
    for host in &hosts {
        let _ = waiting(host);
    }

    // Host 3 has heard nothing yet. Host 2 relays both in one frame.
    hosts[2].beat().unwrap();
    let _ = exchange(&mut hosts[1..2], NOW, || false);
    let datagrams = waiting(&hosts[2]);
    let heard = hosts[2].receive(NOW, &datagrams[0]).unwrap();
    assert_eq!((heard.arrived, heard.refused), (vec![sound], 1));

    // Once its own clock catches up, the next beacon brings the rest.
    hosts.iter_mut().for_each(|host| host.beat().unwrap());
    let _ = exchange(&mut hosts[1..], early, || false);
    assert!(hosts[2].station.board().message(fast).is_some());
}

/// Its address is of a kind this socket cannot send to, as a host with no route would find.
#[test]
fn a_peer_out_of_reach_costs_the_others_nothing() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(&scratch.0, &[Limits::default(); 3]).unwrap();
    let nowhere = "[::1]:9".parse().unwrap();
    hosts[0].ring.peers.get_mut(&2).unwrap().at = nowhere;
    assert!(hosts[0].socket.send_to(b"x", nowhere).is_err());

    hosts[0].beat().unwrap();
    assert_eq!(waiting(&hosts[2]).len(), 1);
    let sent = hosts[0].send(NOW, draft("owner", b"news").unwrap());
    assert_eq!(waiting(&hosts[2]).len(), 1);
    assert!(hosts[0].station.board().message(sent.unwrap()).is_some());
}

#[test]
fn limits_that_are_refused_leave_no_folder_behind() {
    let scratch = Scratch::new().unwrap();
    let folder = scratch.0.join("1");
    let enrol = |max_frame_bytes| {
        let socket = UdpSocket::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
        let limits = Limits {
            max_frame_bytes,
            ..Limits::default()
        };
        Host::enrol(&folder, ring(1, &[]), socket, limits)
    };
    assert!(enrol(1).is_err());
    assert!(!folder.exists());
    assert!(enrol(Limits::default().max_frame_bytes).is_ok());
}

#[test]
fn a_restored_backup_stops_the_host() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(&scratch.0, &[Limits::default(); 2]).unwrap();
    let _ = hosts[0]
        .send(NOW, draft("owner", b"lost by the backup").unwrap())
        .unwrap();
    let _ = exchange(&mut hosts, NOW, || false);
    let one = NonZeroU32::new(1).unwrap();
    hosts[0].station = Station::new(one, Limits::default()).unwrap();

    hosts[0].beat().unwrap();
    let _ = exchange(&mut hosts[1..], NOW, || false);
    let replies = waiting(&hosts[0]);
    let error = hosts[0].receive(NOW, &replies[0]).unwrap_err();
    assert!(matches!(error.downcast_ref(), Some(Refusal::Unminted(_))));
}

/// Peers need not agree on ceilings. Each keeps what it has room for.
#[test]
fn a_full_mailbox_does_not_hold_back_the_others() {
    let scratch = Scratch::new().unwrap();
    let small = Limits {
        max_messages_per_box: 2,
        ..Limits::default()
    };
    let mut hosts = fleet(&scratch.0, &[Limits::default(), small]).unwrap();
    for to in ["busy", "busy", "busy", "quiet"] {
        let _ = hosts[0].send(NOW, draft(to, b"news").unwrap()).unwrap();
    }
    let _ = exchange(&mut hosts, NOW, || true);
    let held = |host: &Host, to: &str| {
        let of = Query::mailbox(Address::new(to).unwrap());
        let page = host.station.board().query(&of);
        page.entries
            .iter()
            .map(|entry| entry.id)
            .collect::<Vec<_>>()
    };
    settle(&mut hosts);
    assert_eq!(
        (
            held(&hosts[1], "busy").len(),
            held(&hosts[1], "quiet").len()
        ),
        (2, 1)
    );

    // They now disagree for good, but still say little.
    let mut said = 0;
    for _ in 0..10 {
        hosts.iter_mut().for_each(|host| host.beat().unwrap());
        for _ in 0..4 {
            said += exchange(&mut hosts, NOW, || false);
        }
    }
    assert!(said <= 10 * 6, "{said} datagrams in ten beats");

    // Room comes back, and so does the message that was refused.
    let read = held(&hosts[1], "busy");
    hosts[1]
        .write(|station| Ok(((), station.retire([read[0]])?)))
        .unwrap();
    settle(&mut hosts);
    assert!(agree(&hosts));
    assert_eq!(held(&hosts[1], "busy").len(), 2);
}

/// So many gaps that a beacon cannot list them all.
#[test]
fn a_crowded_beacon_still_repairs() {
    let scratch = Scratch::new().unwrap();
    let limits = Limits {
        max_stations: 4,
        max_payload_bytes: 16,
        max_frame_bytes: 1_024,
        ..Limits::default()
    };
    let mut hosts = fleet(&scratch.0, &[limits; 2]).unwrap();
    for _ in 0..500 {
        let delta = hosts[0]
            .station
            .send(NOW, draft("owner", b"x").unwrap())
            .unwrap()
            .delta;
        // Every other message arrives.
        if hosts[0].station.board().len().is_multiple_of(2) {
            let _ = hosts[1].station.absorb(NOW, &delta).unwrap();
        }
    }
    hosts.iter_mut().for_each(|host| host.snapshot_due = true);
    let (seen, told) = (
        hosts[1].station.board().seen(),
        hosts[1].station.board().beacon(),
    );
    assert_eq!(
        (seen.exceptions_len(), told.seen().exceptions_len()),
        (250, 0)
    );

    settle(&mut hosts);
    assert!(agree(&hosts));
}
