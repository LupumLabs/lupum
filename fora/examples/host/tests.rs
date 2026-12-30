use std::collections::{BTreeMap, BTreeSet};
use std::fs::{self, File};
use std::io::{self, ErrorKind, Read, Write};
use std::net::Ipv4Addr;
use std::num::NonZeroU32;
use std::path::{Path, PathBuf};
use std::time::Duration;

use fora::{
    Address, Batch, Board, BoardId, DecodeError, Delta, Frame, Glance, Journal, Label, Limits,
    MessageId, Query, Refusal, Save, Station, Subject, ThreadId,
};
use proptest::prelude::*;

use crate::demo::{Scratch, draft, fleet, ring, secret};
use crate::host::{
    ANSWER, Disk, HEARERS, Heard, Host, Outcome, Peer, Ring, Window, glance, look, read_within,
};
use crate::sim::UdpSocket;

const NOW: u64 = 1_000_000_000_000;
const BOARD: BoardId = BoardId::from_bytes(*b"an example board");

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
        let live = host.station.board().query(Query::all());
        live.map(|entry| entry.id).collect()
    };
    hosts.windows(2).all(|pair| {
        live(&pair[0]) == live(&pair[1])
            && pair[0].station.board().seen() == pair[1].station.board().seen()
    })
}

fn address(raw: &str) -> Address {
    Address::new(raw).unwrap()
}

/// Saves a snapshot, whether or not an entry would do.
fn fold(host: &mut Host) {
    drop(host.station.snapshot());
    host.save().unwrap();
}

/// A frame that came once, as the same host would say it now.
fn again(from: &mut Host, to: u32, datagram: &[u8]) -> Vec<u8> {
    from.seal(to, &datagram[Ring::OVERHEAD..])
}

/// The news of a station, as if all were on disk now.
fn news(station: &mut Station) -> Delta {
    let board_id = station.board_id();
    match station.save() {
        Save::Nothing => Delta::empty(board_id),
        Save::Entry(saving) | Save::Snapshot(saving) => saving.done(),
    }
}

/// Station 1 as its files have it. It knows no peers.
fn revive(folder: &Path) -> Outcome<Host> {
    let socket = UdpSocket::bind((Ipv4Addr::LOCALHOST, 0))?;
    Host::reopen(NOW, folder, ring(1, &[]), socket, Limits::default())
}

/// Another process takes over from one of these hosts, by a clock of its own. It knows its peers, and
/// not what they said.
fn restart(scratch: &Scratch, hosts: &mut Vec<Host>, at: usize, now: u64) -> Outcome<()> {
    let old = hosts.remove(at);
    let (mut ring, socket) = (old.ring.clone(), old.socket.try_clone()?);
    for peer in ring.peers.values_mut() {
        *peer = Peer::new(peer.key, peer.at);
    }
    let folder = scratch.0.join(ring.station.to_string());
    drop(old);
    hosts.insert(
        at,
        Host::reopen(now, &folder, ring, socket, Limits::default())?,
    );
    Ok(())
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
fn journaled(folder: &Path) -> (Vec<u8>, Vec<Board>) {
    let mut hosts = fleet(NOW, folder, &[Limits::default(); 2]).unwrap();
    let mut boards = vec![hosts[0].station.board().clone()];
    let mut keep = |host: &Host| boards.push(host.station.board().clone());
    let news = draft("owner", b"news").unwrap();
    let news = hosts[1].send(NOW, news).unwrap();
    // Not saved yet. The answer must take it along.
    let _ = exchange(&mut hosts[..1], NOW, || false);
    let entry = hosts[0].station.board().query(Query::all()).next().unwrap();
    let answer = entry.answer(&address("owner"), b"answer");
    let _ = hosts[0].send(NOW, answer).unwrap();
    keep(&hosts[0]);
    let (owner, pin) = (address("owner"), Label::new(Label::PIN).unwrap());
    let on = Subject::Message(news);
    let label = |batch: &mut Batch<'_>| batch.label(&owner, &on, &pin);
    hosts[0].write(label).unwrap();
    keep(&hosts[0]);
    let retire = |batch: &mut Batch<'_>| batch.retire([news]);
    hosts[0].write(retire).unwrap();
    keep(&hosts[0]);
    (fs::read(folder.join("1/journal")).unwrap(), boards)
}

#[test]
fn a_lossy_network_only_delays_a_large_repair_and_then_falls_silent() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(NOW, &scratch.0, &[Limits::default(); 3]).unwrap();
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
    let mut hosts = fleet(NOW, &scratch.0, &[Limits::default(); 2]).unwrap();
    // Saved, but no frame arrives before the process dies.
    let first = hosts[0]
        .send(NOW, draft("owner", b"first").unwrap())
        .unwrap();
    fold(&mut hosts[0]);
    let _ = exchange(&mut hosts, NOW, || true);
    let addresses = [0, 1].map(|n: usize| hosts[n].socket.local_addr().unwrap());

    let dead = hosts.remove(0);
    let folder = scratch.0.join("1");
    let again = Disk::open(&folder);
    assert!(again.is_err(), "two processes would share one station");
    let socket = dead.socket.try_clone().unwrap();
    drop(dead);
    let revived =
        Host::reopen(NOW, &folder, ring(1, &addresses), socket, Limits::default()).unwrap();
    hosts.insert(0, revived);

    let second = hosts[0]
        .send(NOW, draft("owner", b"second").unwrap())
        .unwrap();
    assert_ne!(first, second);
    // It has more to give, not to ask. Its peer notices, and asks.
    hosts[0].beat().unwrap();
    for _ in 0..3 {
        let _ = exchange(&mut hosts, NOW, || false);
    }
    assert!(hosts[1].station.board().message(first).is_some());
    assert!(agree(&hosts));
}

/// What a power cut leaves half written had not left this host. The next write must not follow it.
#[test]
fn a_host_drops_what_a_crash_cut_short() {
    let scratch = Scratch::new().unwrap();
    let (whole, boards) = journaled(&scratch.0);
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
    drop(fleet(NOW, &scratch.0, &[Limits::default(); 1]).unwrap());
    let folder = scratch.0.join("1");
    for staged in ["run.next", "board.next", "journal.next"] {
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
    let (mut damaged, _) = journaled(&scratch.0);
    let folder = scratch.0.join("1");
    damaged[40] ^= 1;
    fs::write(folder.join("journal"), &damaged).unwrap();
    for error in [
        revive(&folder).err().unwrap(),
        glance(BOARD, &folder, u64::MAX, unread).unwrap_err(),
    ] {
        assert_eq!(error.downcast_ref(), Some(&DecodeError::DamagedJournal(0)));
    }
    assert_eq!(fs::read(folder.join("journal")).unwrap(), damaged);
}

/// What a passer-by finds unread for the owner.
fn unread(glance: &Glance<'_>) -> usize {
    let owner = address("owner");
    glance.unread(&owner, &owner).len()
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
    let mut hosts = fleet(NOW, &scratch.0, &[Limits::default(); 1]).unwrap();
    let folder = scratch.0.join("1");
    let snapshot = fs::read(folder.join("board")).unwrap();
    let sees = |held| {
        let before = files(&folder);
        assert_eq!(glance(BOARD, &folder, u64::MAX, unread).unwrap(), held);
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
    let mut hosts = fleet(NOW, &scratch.0, &[Limits::default(); 1]).unwrap();
    let folder = scratch.0.join("1");
    let _ = hosts[0]
        .send(NOW, draft("owner", b"news").unwrap())
        .unwrap();
    let mut reads = 0;
    let read = |name: &str| {
        let bytes = fs::read(folder.join(name));
        reads += 1;
        if reads == 1 {
            fold(&mut hosts[0]);
        }
        bytes
    };
    let held = look(BOARD, read, unread).unwrap();
    assert_eq!((held, reads), (1, 2));
    assert_eq!(fs::read(folder.join("journal")).unwrap(), []);
}

/// Entries of one length line up. A read that began in the old journal and went on in a new one would
/// look whole, and lack the first of the new entries.
#[test]
fn a_passer_by_reads_the_old_journal_to_its_end() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(NOW, &scratch.0, &[Limits::default(); 1]).unwrap();
    let folder = scratch.0.join("1");
    let mut send = |due| {
        if due {
            fold(&mut hosts[0]);
        }
        let news = draft("owner", b"news").unwrap();
        let _ = hosts[0].send(NOW, news).unwrap();
        fs::metadata(folder.join("journal")).unwrap().len()
    };
    let one = send(false);
    let slow = |name: &str| {
        let mut file = File::open(folder.join(name))?;
        let mut bytes = Vec::new();
        if name == "journal" {
            let _ = (&file).take(one).read_to_end(&mut bytes)?;
            assert_eq!([send(true), send(false)], [one, 2 * one]);
        }
        let _ = file.read_to_end(&mut bytes)?;
        Ok(bytes)
    };
    assert_eq!(look(BOARD, slow, unread).unwrap(), 1);
    assert_eq!(glance(BOARD, &folder, u64::MAX, unread).unwrap(), 3);
}

/// The entry it began lacks one byte, and the next one written ends in that byte. No checksum could
/// tell, and the mail was never recovered.
#[test]
fn a_passer_by_cannot_finish_a_lost_entry_with_the_end_of_another() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(NOW, &scratch.0, &[Limits::default(); 1]).unwrap();
    let folder = scratch.0.join("1");
    let path = folder.join("journal");
    let _ = hosts[0].send(NOW, draft("owner", b"lost").unwrap());
    drop(hosts);
    let lost = fs::read(&path).unwrap();
    fs::write(&path, &lost[..lost.len() - 1]).unwrap();
    let slow = |name: &str| {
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
    };
    assert_eq!(look(BOARD, slow, unread).unwrap(), 0);
}

/// Cut at the ceiling, a journal would pass for one that a crash cut short.
#[test]
fn a_file_past_the_ceiling_is_an_error_and_not_an_old_answer() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(NOW, &scratch.0, &[Limits::default(); 1]).unwrap();
    let folder = scratch.0.join("1");
    for _ in 0..2 {
        let _ = hosts[0]
            .send(NOW, draft("owner", b"news").unwrap())
            .unwrap();
    }
    for longer in ["journal", "board"] {
        let len = fs::metadata(folder.join(longer)).unwrap().len();
        assert_eq!(glance(BOARD, &folder, len, unread).unwrap(), 2);
        let error = glance(BOARD, &folder, len - 1, unread).unwrap_err();
        let error: &io::Error = error.downcast_ref().unwrap();
        assert_eq!(error.kind(), ErrorKind::FileTooLarge);
        fold(&mut hosts[0]);
    }
    // One byte too many is enough to tell.
    let mut long = io::repeat(0).take(1_000);
    assert!(read_within(&mut long, 10).is_err());
    assert_eq!(long.limit(), 1_000 - 11);
}

#[test]
fn a_crash_before_the_journal_is_emptied_changes_nothing() {
    let scratch = Scratch::new().unwrap();
    let (whole, _) = journaled(&scratch.0);
    let folder = scratch.0.join("1");
    let mut host = revive(&folder).unwrap();
    let _ = host.send(NOW, draft("astra", b"more").unwrap()).unwrap();
    let held = fs::read(folder.join("journal")).unwrap();
    assert!(!held.is_empty());
    drop(host.station.snapshot());
    // Until there is a new snapshot, the journal stays.
    fs::create_dir(folder.join("board.next")).unwrap();
    assert!(host.save().is_err());
    assert_eq!(fs::read(folder.join("journal")).unwrap(), held);
    fs::remove_dir(folder.join("board.next")).unwrap();
    // Nor does it matter if the snapshot is new and the journal is not.
    fs::create_dir(folder.join("journal.next")).unwrap();
    assert!(host.save().is_err() && matches!(host.station.save(), Save::Snapshot(_)));
    assert_eq!(fs::read(folder.join("journal")).unwrap(), held);
    let astra = address("astra");
    let mail = |passing: &Glance<'_>| passing.unread(&astra, &astra).len();
    assert_eq!(
        glance(BOARD, &folder, u64::MAX, mail).unwrap(),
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
    let mut hosts = fleet(NOW, &scratch.0, &[Limits::default(); 2]).unwrap();
    let four = |batch: &mut Batch<'_>| {
        (0..4).try_for_each(|_| {
            let mail = draft("owner", &[b'x'; 4_000]).unwrap();
            batch.send(NOW, mail).map(drop)
        })
    };
    hosts[0].write(four).unwrap();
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
    let mut hosts = fleet(NOW, &scratch.0, &[Limits::default(); 2]).unwrap();
    let brief = draft("owner", b"brief").unwrap();
    let brief = hosts[1].send(NOW, brief).unwrap();
    let _ = exchange(&mut hosts, NOW, || false);
    hosts[0].save().unwrap();
    let retire = |batch: &mut Batch<'_>| batch.retire([brief]);
    hosts[1].write(retire).unwrap();
    let _ = exchange(&mut hosts[..1], NOW, || false);
    hosts[0].save().unwrap();
    drop(hosts);
    let host = revive(&scratch.0.join("1")).unwrap();
    assert!(host.station.board().is_empty());
}

/// A frame can say nothing new but how late it is. That alone is not worth a write, since what was sent
/// so late is not here. The next stamp must still be later, and the entry that has it keeps the time.
#[test]
fn a_later_time_is_kept_once_something_else_is_new() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(NOW, &scratch.0, &[Limits::default(); 2]).unwrap();
    let brief = draft("owner", b"brief").unwrap();
    let brief = hosts[1].send(NOW, brief).unwrap();
    let _ = exchange(&mut hosts, NOW, || false);
    for host in &mut hosts {
        let retire = |batch: &mut Batch<'_>| batch.retire([brief]);
        host.write(retire).unwrap();
    }
    let late = draft("owner", b"late").unwrap();
    let _ = hosts[1].send(NOW + 9, late).unwrap();
    let _ = exchange(&mut hosts, NOW, || true);
    let mut nobody = Station::new(BOARD, NonZeroU32::MAX, &Limits::default()).unwrap();
    let _ = news(&mut nobody);
    let nothing = nobody.saved().unwrap().beacon();
    let owed = hosts[1].station.saved().unwrap().owed(&nothing).unwrap();
    let retired = owed.atoms().next().unwrap().frames(&Limits::default());
    let before = hosts[0].station.board().clone();
    let datagram = hosts[1].seal(1, &retired[0]);
    let _ = hosts[0].receive(NOW, &datagram).unwrap();
    let late = hosts[0].station.board().horizon();
    assert!(hosts[0].station.board().seen() == before.seen() && late > before.horizon());
    assert!(hosts[0].station.saved().is_some());
    let next = draft("owner", b"next").unwrap();
    let next = hosts[0].send(NOW, next).unwrap();
    let board = hosts[0].station.board().clone();
    assert!(board.message(next).unwrap().stamp > late);
    drop(hosts);
    let host = revive(&scratch.0.join("1")).unwrap();
    assert_eq!(*host.station.board(), board);
}

/// Half an entry with a whole one after it would be damage, and end this station.
#[test]
fn a_failed_append_does_not_spoil_the_next() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(NOW, &scratch.0, &[Limits::default(); 2]).unwrap();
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
/// the twin's second write no longer clashes, but only in that order. The one entry holds what came of
/// it, which clashes with nothing.
#[test]
fn a_datagram_taken_in_parts_is_recovered_as_it_was_taken() {
    let scratch = Scratch::new().unwrap();
    let limits = Limits::default();
    let mut hosts = fleet(NOW, &scratch.0, &[limits; 2]).unwrap();
    let three = || Station::new(BOARD, NonZeroU32::new(3).unwrap(), &limits).unwrap();
    let mail = || draft("owner", b"news").unwrap();

    let mut held = three();
    let first = held.send(NOW, mail()).unwrap();
    let (owner, pin) = (address("owner"), Label::new(Label::PIN).unwrap());
    held.label(&owner, &Subject::Message(first.id), &pin)
        .unwrap();
    let _ = hosts[0].station.absorb(NOW, &news(&mut held)).unwrap();
    fold(&mut hosts[0]);

    let mut twin = three();
    let _ = twin.send(NOW, mail()).unwrap();
    twin.retire([first.id]).unwrap();
    let _ = twin.send(NOW, mail()).unwrap();
    let whole = news(&mut twin);
    let datagram = hosts[1].seal(1, &whole.frames(&limits)[0]);
    let heard = hosts[0].receive(NOW, &datagram).unwrap();
    assert_eq!((heard.retired, heard.refused), (vec![first.id], 0));
    hosts[0].save().unwrap();
    let board = hosts[0].station.board().clone();
    assert!(board.is_empty() && board.label_count() == 0);
    drop(hosts);
    let folder = scratch.0.join("1");
    assert_eq!(glance(BOARD, &folder, u64::MAX, unread).unwrap(), 0);
    assert_eq!(*revive(&folder).unwrap().station.board(), board);
}

/// Mail that comes and goes leaves a small board. What waits for the disk must stay small too.
#[test]
fn what_waits_for_a_broken_disk_is_bounded() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(NOW, &scratch.0, &[Limits::default(); 2]).unwrap();
    let folder = scratch.0.join("1");
    jam(&folder);
    for _ in 0..40 {
        let passing = draft("owner", &[b'x'; 4_000]).unwrap();
        let passing = hosts[1].send(NOW, passing).unwrap();
        let retire = |batch: &mut Batch<'_>| batch.retire([passing]);
        hosts[1].write(retire).unwrap();
        let _ = exchange(&mut hosts[..1], NOW, || false);
    }
    let Save::Entry(entry) = hosts[0].station.save() else {
        panic!("no entry");
    };
    assert!(entry.bytes().len() < 200);
    assert!(entry.into_snapshot().bytes().len() < 200);
    let board = hosts[0].station.board().clone();
    assert!(board.is_empty() && board.seen() == hosts[1].station.board().seen());
    mend(&folder);
    hosts[0].save().unwrap();
    drop(hosts);
    assert_eq!(*revive(&folder).unwrap().station.board(), board);
}

/// No caller has to say what it wrote. The station knows.
#[test]
fn a_write_that_hands_back_nothing_is_still_saved() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(NOW, &scratch.0, &[Limits::default(); 2]).unwrap();
    let kept = |batch: &mut Batch<'_>| {
        let _ = batch.send(NOW, draft("owner", b"kept").unwrap())?;
        Ok(())
    };
    hosts[0].write(kept).unwrap();
    assert_eq!(waiting(&hosts[1]).len(), 1);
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
    let mut hosts = fleet(NOW, &scratch.0, &[Limits::default(); 1]).unwrap();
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
    let mut hosts = fleet(NOW, &scratch.0, &[limits; 2]).unwrap();
    let news = draft("owner", b"news").unwrap();
    let _ = hosts[0].send(NOW, news).unwrap();
    let _ = exchange(&mut hosts, NOW, || false);

    let addresses = [0, 1].map(|n: usize| hosts[n].socket.local_addr().unwrap());
    let folder = scratch.0.join("1");
    drop(hosts.remove(0));
    for lost in ["board", "journal"] {
        fs::rename(folder.join(lost), folder.join("aside")).unwrap();
        assert!(glance(BOARD, &folder, u64::MAX, unread).is_err() && !folder.join(lost).exists());
        for start in [Host::reopen, Host::enroll] {
            let socket = UdpSocket::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
            assert!(start(NOW, &folder, ring(1, &addresses), socket, limits).is_err());
        }
        fs::rename(folder.join("aside"), folder.join(lost)).unwrap();
    }
    assert_eq!(revive(&folder).unwrap().station.board().len(), 1);
}

/// Hearing the same again must not buy disk writes either, nor may a write that is refused.
#[test]
fn agreement_costs_no_disk() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(NOW, &scratch.0, &[Limits::default(); 2]).unwrap();
    let _ = hosts[1]
        .send(NOW, draft("owner", b"news").unwrap())
        .unwrap();
    let delta = waiting(&hosts[0]).remove(0);
    let _ = hosts[0].receive(NOW, &delta).unwrap();
    hosts[1].beat().unwrap();
    let beacon = waiting(&hosts[0]).remove(0);

    hosts[0].save().unwrap();
    jam(&scratch.0.join("1"));
    for said in [&delta, &beacon, &delta, &beacon] {
        let said = again(&mut hosts[1], 1, said);
        assert_eq!(hosts[0].receive(NOW, &said).unwrap(), Heard::default());
    }
    let never = "2:9".parse().unwrap();
    let refused = hosts[0].write(|batch| batch.retire([never]));
    assert!(refused.unwrap_err().is::<Refusal>());
    hosts[0].beat().unwrap();
}

/// Otherwise a restart would forget a write that a peer already holds.
#[test]
fn nothing_leaves_while_the_disk_refuses() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(NOW, &scratch.0, &[Limits::default(); 2]).unwrap();
    jam(&scratch.0.join("1"));
    assert!(
        hosts[0]
            .send(NOW, draft("owner", b"unsaved").unwrap())
            .is_err()
    );

    // A beacon would draw the unsaved message out just as well.
    hosts[1].beat().unwrap();
    let beacons = waiting(&hosts[0]);
    assert!(hosts[0].receive(NOW, &beacons[0]).is_err());
    // Another does not ask the disk again, until the next beat.
    for _ in 0..3 {
        let beacon = again(&mut hosts[1], 1, &beacons[0]);
        assert_eq!(hosts[0].receive(NOW, &beacon).unwrap(), Heard::default());
    }
    assert!(hosts[0].beat().is_err());
    let beacon = again(&mut hosts[1], 1, &beacons[0]);
    assert!(hosts[0].receive(NOW, &beacon).is_err());
    assert_eq!(waiting(&hosts[1]), Vec::<Vec<u8>>::new());

    mend(&scratch.0.join("1"));
    settle(&mut hosts);
    assert_eq!(hosts[1].station.board().len(), 1);
}

/// So there is nothing to save, nothing to tell, and its identity goes to the next write.
#[test]
fn a_batch_refused_halfway_leaves_no_trace() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(NOW, &scratch.0, &[Limits::default(); 2]).unwrap();
    let never = "2:9".parse().unwrap();
    // The disk is not even asked.
    jam(&scratch.0.join("1"));
    let refused = hosts[0].write(|batch| {
        let _ = batch.send(NOW, draft("owner", b"first").unwrap())?;
        batch.retire([never])
    });
    let error = refused.unwrap_err();
    assert_eq!(error.downcast_ref(), Some(&Refusal::Unknown(never)));
    assert!(hosts[0].station.saved().is_some() && hosts[0].station.board().is_empty());
    mend(&scratch.0.join("1"));
    let next = hosts[0].send(NOW, draft("owner", b"next").unwrap());
    assert_eq!(next.unwrap(), "1:1".parse().unwrap());
    assert_eq!(waiting(&hosts[1]).len(), 1);
}

/// What it wrote before that may bear an identity that a peer knows for another message, also where it
/// has made up for all that was lost.
#[test]
fn what_was_minted_before_a_rollback_shows_is_neither_saved_nor_told() {
    for minted in [1, 2] {
        let scratch = Scratch::new().unwrap();
        let mut hosts = restored(&scratch.0);
        let nothing = hosts[1].station.saved().unwrap().beacon();
        let held = hosts[0].station.saved().unwrap().owed(&nothing).unwrap();
        let [held] = &held.frames(&Limits::default())[..] else {
            panic!("expected one frame");
        };
        let held = hosts[0].seal(2, held);
        let read = |name| fs::read(scratch.0.join("2").join(name)).unwrap();
        let before = ["board", "journal"].map(read);
        for _ in 0..minted {
            let twice = draft("owner", b"minted twice").unwrap();
            let _ = hosts[1].station.send(NOW, twice).unwrap();
        }
        let error = hosts[1].receive(NOW, &held).unwrap_err();
        assert!(matches!(error.downcast_ref(), Some(Refusal::Unminted(_))));
        assert_eq!(waiting(&hosts[0]), Vec::<Vec<u8>>::new());
        assert_eq!(["board", "journal"].map(read), before);
    }
}

/// The board is the only ledger: a restarted host finds what to drop in its own snapshot.
#[test]
fn a_restarted_host_sweeps_what_nobody_needs_in_one_datagram() {
    let scratch = Scratch::new().unwrap();
    let limits = Limits::default();
    let mut hosts = fleet(NOW, &scratch.0, &[limits; 2]).unwrap();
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
            .write(|batch| batch.label(&owner, &on, &mute))
            .unwrap();
    }
    for reader in [&owner, &worker] {
        hosts[0]
            .write(|batch| batch.mark_all_read(reader, &owner))
            .unwrap();
    }
    let open = Subject::Thread(ThreadId::new(threads.pop().unwrap()));
    hosts[0].write(|batch| batch.retire(threads)).unwrap();
    settle(&mut hosts);

    let addresses = [0, 1].map(|n: usize| hosts[n].socket.local_addr().unwrap());
    let dead = hosts.remove(0);
    let socket = dead.socket.try_clone().unwrap();
    drop(dead);
    let folder = scratch.0.join("1");
    hosts.insert(
        0,
        Host::reopen(NOW, &folder, ring(1, &addresses), socket, limits).unwrap(),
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
    let mut hosts = fleet(NOW, &scratch.0, &[Limits::default(); 2]).unwrap();
    let kept = hosts[0]
        .send(NOW, draft("owner", b"keep").unwrap())
        .unwrap();
    let _ = exchange(&mut hosts, NOW, || false);
    hosts[1].station.retire([kept]).unwrap();
    let retire = news(&mut hosts[1].station);
    let frame = retire.frames(&Limits::default()).remove(0);
    let honest = hosts[1].seal(1, &frame);

    let (addresses, limits) = ([hosts[0].ring.peers[&2].at; 2], Limits::default());
    let mut elsewhere = ring(2, &addresses);
    elsewhere.board = *b"some other board";
    let mut stolen_name = ring(2, &addresses);
    stolen_name.key = secret(3);
    let mut forged = vec![
        Vec::new(),
        frame.clone(),
        elsewhere.seal(1, u128::MAX, &frame),
        stolen_name.seal(1, u128::MAX, &frame),
        ring(3, &addresses).seal(1, u128::MAX, &frame),
        ring(1, &addresses).seal(1, u128::MAX, &frame),
        // From the peer itself, but not to this host.
        hosts[1].ring.seal(3, u128::MAX, &frame),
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
    let _ = hosts[0].ring.peers.insert(3, Peer::new(key, at));
    let mut renamed = honest.clone();
    renamed[3] = 3;
    assert_eq!(hosts[0].receive(NOW, &renamed).unwrap(), Heard::default());
    assert!(hosts[0].station.board().message(kept).is_some());

    // Nor has any of the high numbers shut the peer out.
    assert_eq!(hosts[0].receive(NOW, &honest).unwrap().retired, [kept]);
    assert!(honest.len() <= limits.max_frame_bytes + Ring::OVERHEAD);
}

/// Nor can it take the turn of a beacon that is new.
#[test]
fn a_replayed_beacon_draws_nothing() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(NOW, &scratch.0, &[Limits::default(); 2]).unwrap();
    hosts[1].beat().unwrap();
    let beacon = waiting(&hosts[0]).remove(0);
    let _ = hosts[0].receive(NOW, &beacon).unwrap();
    let _ = hosts[0]
        .send(NOW, draft("owner", b"news").unwrap())
        .unwrap();
    let _ = exchange(&mut hosts, NOW, || true);

    let attacker = UdpSocket::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    attacker.set_nonblocking(true).unwrap();
    let victim = hosts[0].socket.local_addr().unwrap();
    let flood = |hosts: &mut [Host]| {
        for _ in 0..50 {
            let _ = attacker.send_to(&beacon, victim).unwrap();
        }
        assert_eq!(exchange(&mut hosts[..1], NOW, || false), 50);
    };
    for _ in 0..3 {
        flood(&mut hosts);
        assert_eq!(waiting(&hosts[1]), Vec::<Vec<u8>>::new());
        hosts[0].beat().unwrap();
        let _ = waiting(&hosts[1]);
    }
    flood(&mut hosts);
    hosts[1].beat().unwrap();
    let _ = exchange(&mut hosts, NOW, || false);
    assert!(agree(&hosts));
}

/// Though each is new, as from a peer that beats without a pause. Beacons that draw nothing count too.
#[test]
fn a_burst_of_beacons_draws_one_answer_a_beat() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(NOW, &scratch.0, &[Limits::default(); 2]).unwrap();
    let beacon = hosts[1].station.saved().unwrap().beacon().encode();
    let burst = |hosts: &mut [Host]| {
        for _ in 0..50 {
            let beacon = hosts[1].seal(1, &beacon);
            let _ = hosts[0].receive(NOW, &beacon).unwrap();
        }
        waiting(&hosts[1]).len()
    };
    assert_eq!(burst(&mut hosts), 0);
    let news = draft("owner", b"news").unwrap();
    let _ = hosts[0].send(NOW, news).unwrap();
    // The news itself, which the peer never takes in.
    assert_eq!(burst(&mut hosts), 1);
    for _ in 0..3 {
        hosts[0].beat().unwrap();
        // A beacon and one answer.
        assert_eq!(burst(&mut hosts), 2);
    }
}

/// All who hear a beacon may answer it.
#[test]
fn few_peers_hear_a_beacon_and_the_whole_fleet_still_agrees() {
    let scratch = Scratch::new().unwrap();
    let count = 3 * HEARERS;
    let mut hosts = fleet(NOW, &scratch.0, &vec![Limits::default(); count]).unwrap();
    let mut heard = BTreeSet::new();
    for _ in 0..10 {
        hosts[0].beat().unwrap();
        let told = hosts.iter().map(|host| waiting(host).len());
        let told: Vec<_> = (0..).zip(told).filter(|(_, told)| *told > 0).collect();
        assert_eq!(told.len(), HEARERS);
        assert!(told.iter().all(|(_, told)| *told == 1));
        heard.extend(told.into_iter().map(|(at, _)| at));
    }
    assert!(heard.into_iter().eq(1..count));

    for host in &mut hosts {
        let _ = host.send(NOW, draft("owner", b"news").unwrap()).unwrap();
    }
    let _ = exchange(&mut hosts, NOW, || true);
    let mut beats = 0;
    while !agree(&hosts) {
        beats += 1;
        assert!(beats <= 5, "repair does not finish");
        settle(&mut hosts);
    }
}

/// A host that starts again does not know what it heard before.
#[test]
fn a_restart_lets_a_replay_pass_once_and_to_its_sender_alone() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(NOW, &scratch.0, &[Limits::default(); 2]).unwrap();
    hosts[1].beat().unwrap();
    let old = waiting(&hosts[0]).remove(0);
    let _ = hosts[0].receive(NOW, &old).unwrap();
    let _ = hosts[0]
        .send(NOW, draft("owner", b"news").unwrap())
        .unwrap();
    let _ = exchange(&mut hosts, NOW, || true);

    restart(&scratch, &mut hosts, 0, NOW).unwrap();
    let attacker = UdpSocket::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    attacker.set_nonblocking(true).unwrap();
    let victim = hosts[0].socket.local_addr().unwrap();
    for _ in 0..3 {
        for _ in 0..50 {
            let _ = attacker.send_to(&old, victim).unwrap();
        }
        let _ = exchange(&mut hosts[..1], NOW, || false);
        hosts[0].beat().unwrap();
    }
    // One answer, and three beacons.
    assert_eq!(waiting(&hosts[1]).len(), 1 + 3);
    assert!(attacker.recv_from(&mut [0; 16]).is_err());
}

/// Its numbers start above all that its peers have heard, whatever its clock says.
#[test]
fn a_host_is_heard_after_each_restart() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(NOW, &scratch.0, &[Limits::default(); 2]).unwrap();
    for now in [NOW, NOW, 0, NOW + 1, NOW - 1] {
        let news = draft("owner", b"news").unwrap();
        let news = hosts[0].send(NOW, news).unwrap();
        let _ = exchange(&mut hosts, NOW, || false);
        assert!(hosts[1].station.board().message(news).is_some());
        restart(&scratch, &mut hosts, 0, now).unwrap();
    }
}

/// Its numbers are old too. If its peers took what it says for replays, none would answer, and it would
/// go on to write under identities that they know for other messages.
#[test]
fn a_folder_from_a_backup_stops_the_host() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = fleet(NOW, &scratch.0, &[Limits::default(); 2]).unwrap();
    let folder = scratch.0.join("2");
    let backup = files(&folder);
    restart(&scratch, &mut hosts, 1, NOW + 1).unwrap();
    let news = draft("owner", b"lost by the backup").unwrap();
    let _ = hosts[1].send(NOW, news).unwrap();
    let _ = exchange(&mut hosts, NOW, || false);

    for (path, bytes) in &backup {
        fs::write(path, bytes).unwrap();
    }
    restart(&scratch, &mut hosts, 1, NOW + 2).unwrap();
    assert!(hosts[1].station.board().is_empty());
    hosts[1].beat().unwrap();
    let _ = exchange(&mut hosts[..1], NOW, || false);
    let answer = waiting(&hosts[1]).remove(0);
    let error = hosts[1].receive(NOW, &answer).unwrap_err();
    assert!(matches!(error.downcast_ref(), Some(Refusal::Unminted(_))));
}

/// Without it, peers might not hear the station, and a guess might be a number that was used.
#[test]
fn a_station_that_lost_its_number_does_not_start() {
    let scratch = Scratch::new().unwrap();
    drop(fleet(NOW, &scratch.0, &[Limits::default(); 1]).unwrap());
    let folder = scratch.0.join("1");
    let kept = fs::read(folder.join("run")).unwrap();
    for damaged in [&[][..], &kept[1..], &[0xff; 8]] {
        fs::write(folder.join("run"), damaged).unwrap();
        assert!(revive(&folder).is_err());
    }
    fs::remove_file(folder.join("run")).unwrap();
    assert!(revive(&folder).is_err());
    fs::write(folder.join("run"), &kept).unwrap();
    assert!(revive(&folder).is_ok());
}

proptest! {
    /// Against a list of all that came. Nothing passes twice, and nothing new is lost that is less than
    /// a window behind.
    #[test]
    fn a_window_knows_what_it_heard(
        start in prop_oneof![Just(1), Just(u128::MAX - 2_000), any::<u64>().prop_map(u128::from)],
        steps in prop::collection::vec((0..300u128, prop::bool::weighted(0.05)), 1..200),
    ) {
        let (mut window, mut heard) = (Window::default(), BTreeSet::new());
        let mut base = start;
        for (step, is_far) in steps {
            base = if is_far { base.saturating_add(step) } else { base };
            let number = base.saturating_add(step);
            let top = heard.last().copied().unwrap_or(0);
            let is_old = heard.contains(&number) || top.saturating_sub(number) >= Window::SIZE;
            prop_assert_eq!(window.has(number), is_old);
            if !is_old {
                window.note(number);
                let _ = heard.insert(number);
                prop_assert!(window.has(number));
            }
        }
    }
}

/// One peer's fast clock costs its own messages a delay, and nobody else's.
#[test]
fn a_fast_clock_does_not_hold_back_what_travels_with_it() {
    let scratch = Scratch::new().unwrap();
    let limits = Limits::default();
    let mut hosts = fleet(NOW, &scratch.0, &[limits; 3]).unwrap();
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
    let mut hosts = fleet(NOW, &scratch.0, &[Limits::default(); 3]).unwrap();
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
    let enroll = |max_frame_bytes| {
        let socket = UdpSocket::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
        let limits = Limits {
            max_frame_bytes,
            ..Limits::default()
        };
        Host::enroll(NOW, &folder, ring(1, &[]), socket, limits)
    };
    assert!(enroll(1).is_err());
    assert!(!folder.exists());
    assert!(enroll(Limits::default().max_frame_bytes).is_ok());
}

/// Station 2 wrote two messages that its backup lacks. Station 1 has them, and one of its own.
fn restored(folder: &Path) -> Vec<Host> {
    let mut hosts = fleet(NOW, folder, &[Limits::default(); 2]).unwrap();
    for at in [0, 1, 1] {
        let mail = draft("owner", b"lost by the backup").unwrap();
        let _ = hosts[at].send(NOW, mail).unwrap();
    }
    let _ = exchange(&mut hosts, NOW, || false);
    let two = NonZeroU32::new(2).unwrap();
    hosts[1].station = Station::new(BOARD, two, &Limits::default()).unwrap();
    hosts.iter_mut().try_for_each(Host::save).unwrap();
    hosts
}

#[test]
fn a_restored_backup_stops_the_host() {
    let scratch = Scratch::new().unwrap();
    let mut hosts = restored(&scratch.0);
    hosts[1].beat().unwrap();
    let _ = exchange(&mut hosts[..1], NOW, || false);
    let replies = waiting(&hosts[1]);
    let error = hosts[1].receive(NOW, &replies[0]).unwrap_err();
    assert!(matches!(error.downcast_ref(), Some(Refusal::Unminted(_))));
    // Not even the part that says nothing of it.
    assert!(hosts[1].station.board().is_empty());
}

/// Peers need not agree on ceilings. Each keeps what it has room for.
#[test]
fn a_full_mailbox_does_not_hold_back_the_others() {
    let scratch = Scratch::new().unwrap();
    let small = Limits {
        max_messages_per_box: 2,
        ..Limits::default()
    };
    let mut hosts = fleet(NOW, &scratch.0, &[Limits::default(), small]).unwrap();
    for to in ["busy", "busy", "busy", "quiet"] {
        let _ = hosts[0].send(NOW, draft(to, b"news").unwrap()).unwrap();
    }
    let _ = exchange(&mut hosts, NOW, || true);
    let held = |host: &Host, to: &str| {
        let held = host.station.board().query(Query::mailbox(&address(to)));
        held.map(|entry| entry.id).collect::<Vec<_>>()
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
    hosts[1].write(|batch| batch.retire([read[0]])).unwrap();
    settle(&mut hosts);
    assert!(agree(&hosts));
    assert_eq!(held(&hosts[1], "busy").len(), 2);
}

/// So many gaps that a beacon cannot list them all, and prints most of its rows.
#[test]
fn a_crowded_beacon_still_repairs() {
    let scratch = Scratch::new().unwrap();
    let limits = Limits {
        max_stations: 4,
        max_payload_bytes: 16,
        max_frame_bytes: 512,
        ..Limits::default()
    };
    let mut hosts = fleet(NOW, &scratch.0, &[limits; 2]).unwrap();
    for _ in 0..500 {
        let mail = draft("owner", b"x").unwrap();
        let _ = hosts[0].station.send(NOW, mail).unwrap();
        let delta = news(&mut hosts[0].station);
        // Every other message arrives.
        if hosts[0].station.board().len().is_multiple_of(2) {
            let _ = hosts[1].station.absorb(NOW, &delta).unwrap();
        }
    }
    hosts.iter_mut().for_each(fold);
    assert_eq!(hosts[1].station.board().seen().run_count(), 250);
    let told = hosts[1].station.saved().unwrap().beacon().encode();
    // The least run takes three bytes.
    assert!(told.len() <= 512 && 512 < 3 * 250);

    settle(&mut hosts);
    assert!(agree(&hosts));
}

/// Two hosts that heard every other one of 600 writes, and the last of these at one alone. The other has
/// retired something in every row. Returns what they heard.
///
/// While the first does not hear of that, nearly all of its answer is known there, each time round. Only
/// the end is news.
fn apart(folder: &Path, body: usize) -> (Vec<Host>, Vec<MessageId>) {
    let limits = Limits {
        max_stations: 3,
        max_messages_per_box: 600,
        max_payload_bytes: 700,
        max_frame_bytes: 1_043,
        ..Limits::default()
    };
    let mut hosts = fleet(NOW, folder, &[limits; 2]).unwrap();
    let mut writer = Station::new(BOARD, NonZeroU32::new(3).unwrap(), &limits).unwrap();
    let mut heard = Vec::new();
    for n in 1..=600 {
        let mail = draft("owner", &vec![b'x'; body]).unwrap();
        let id = writer.send(NOW, mail).unwrap().id;
        let delta = news(&mut writer);
        if n % 2 == 0 {
            let hearers = if n == 600 { 1 } else { 2 };
            for host in &mut hosts[..hearers] {
                let _ = host.station.absorb(NOW, &delta).unwrap();
            }
            heard.push(id);
        }
    }
    let read = heard.iter().copied().step_by(10);
    hosts[1].station.retire(read).unwrap();
    hosts.iter_mut().for_each(fold);
    (hosts, heard)
}

/// All that the first host owes the other.
fn owed(hosts: &[Host]) -> Vec<Vec<u8>> {
    let beacon = hosts[1].station.saved().unwrap().beacon();
    let owed = hosts[0].station.saved().unwrap().owed(&beacon).unwrap();
    owed.frames(hosts[0].station.board().limits())
}

/// Both beat, and the first hears only the other's beacon. Returns what it sends then, as it arrives.
fn answer(hosts: &mut [Host]) -> Vec<Vec<u8>> {
    hosts.iter_mut().for_each(|host| host.beat().unwrap());
    for datagram in waiting(&hosts[0]) {
        let limits = hosts[0].station.board().limits();
        let frame = Frame::decode(BOARD, &datagram[Ring::OVERHEAD..], limits).unwrap();
        if matches!(frame, Frame::Beacon(_)) {
            let _ = hosts[0].receive(NOW, &datagram).unwrap();
        }
    }
    waiting(&hosts[1])
}

/// The first time that the end is said, it is lost.
#[test]
fn a_long_answer_goes_round_until_its_end_arrives() {
    let scratch = Scratch::new().unwrap();
    let (mut hosts, heard) = apart(&scratch.0, 700);
    let most = ANSWER / hosts[0].station.board().limits().max_frame_bytes;
    // A round that reaches the end goes on from the start, so turns do not begin with rounds.
    let [first, second] = [1, 2].map(|turns| (turns * owed(&hosts).len()).div_ceil(most));
    assert!(first > 2, "a turn of {first} rounds");

    let has_last = |host: &Host| host.station.board().message(heard[299]).is_some();
    for round in 1..=second {
        assert!(!has_last(&hosts[1]), "arrived before round {round}");
        let answer = answer(&mut hosts);
        // A beacon came before it, and one may come with it.
        assert!(answer.len() <= most + 2, "{} datagrams", answer.len());
        for datagram in answer.iter().filter(|_| round != first) {
            let _ = hosts[1].receive(NOW, datagram).unwrap();
        }
    }
    assert!(has_last(&hosts[1]));
}

/// Its socket has room for the first half of a burst. An answer of one round starts at the same dot each
/// time, so in one order it would lose the same frames each time.
#[test]
fn a_peer_that_loses_the_end_of_every_burst_hears_all_of_an_answer() {
    let scratch = Scratch::new().unwrap();
    let (mut hosts, heard) = apart(&scratch.0, 100);
    let most = ANSWER / hosts[0].station.board().limits().max_frame_bytes;
    let owed = owed(&hosts).len();
    assert!((20..=most).contains(&owed), "{owed} frames");

    let mut beats = 0;
    while hosts[1].station.board().message(heard[299]).is_none() {
        beats += 1;
        assert!(beats <= 20, "the end never arrives");
        for datagram in answer(&mut hosts).iter().take(owed / 2) {
            let _ = hosts[1].receive(NOW, datagram).unwrap();
        }
    }
}

/// How many datagrams of `len` bytes a socket here keeps while nobody reads it. The system loses the
/// rest: on Linux, unless it was told otherwise, 93 of 1,092 bytes leave no room for more.
fn room(len: usize) -> usize {
    let socket = UdpSocket::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    socket.set_nonblocking(true).unwrap();
    let at = socket.local_addr().unwrap();
    for _ in 0..50_000 {
        let _ = socket.send_to(&vec![0; len], at);
    }
    let mut buffer = vec![0; len];
    std::iter::from_fn(|| socket.recv_from(&mut buffer).ok()).count()
}

/// As above, but it is the system that loses the end of every burst, as the socket is nearly full. In
/// one order that is the same frames for good.
///
/// Not every system does this. macOS counts bytes, and a short datagram still gets in where a long one
/// did not.
#[cfg(target_os = "linux")]
#[test]
fn a_peer_whose_socket_is_nearly_full_hears_all_of_an_answer() {
    let scratch = Scratch::new().unwrap();
    let (mut hosts, heard) = apart(&scratch.0, 100);
    // The first must not hear what the other retired, or it would owe the end alone.
    let _ = waiting(&hosts[0]);
    let most = ANSWER / hosts[0].station.board().limits().max_frame_bytes;
    let frames = owed(&hosts);
    let count = frames.len();
    assert!((20..=most).contains(&count), "{count} frames");
    // Anyone can send to a socket. This leaves room there for half of the answer.
    let noise = vec![0; hosts[0].station.board().limits().max_frame_bytes + Ring::OVERHEAD];
    let stranger = UdpSocket::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    let at = hosts[1].socket.local_addr().unwrap();
    let much = room(noise.len()) - count / 2;
    let fill = || {
        for _ in 0..much {
            let _ = stranger.send_to(&noise, at).unwrap();
        }
    };
    let has_end = |host: &Host| host.station.board().message(heard[299]).is_some();
    let take = |host: &mut Host| {
        let of_peer = |datagram: &Vec<u8>| datagram.starts_with(&1_u32.to_be_bytes());
        let datagrams = waiting(host).into_iter().filter(of_peer);
        let heard = datagrams.map(|datagram| host.receive(NOW, &datagram).unwrap());
        heard.count()
    };

    for _ in 0..5 {
        fill();
        for frame in &frames {
            let datagram = hosts[0].seal(2, frame);
            let _ = hosts[0].socket.send_to(&datagram, at).unwrap();
        }
        let kept = take(&mut hosts[1]);
        assert!((1..count).contains(&kept), "{kept} of {count} frames");
        assert!(!has_end(&hosts[1]), "this order would do as well");
    }

    let mut beats = 0;
    while !has_end(&hosts[1]) {
        beats += 1;
        assert!(beats <= 20, "the end never arrives");
        hosts[1].beat().unwrap();
        fill();
        let _ = exchange(&mut hosts[..1], NOW, || false);
        assert!(take(&mut hosts[1]) < count);
        hosts[0].beat().unwrap();
        let _ = waiting(&hosts[1]);
    }
}

/// They all answer it at once, with more than its socket has room for.
#[test]
fn a_newcomer_whose_socket_overflows_catches_up() {
    let scratch = Scratch::new().unwrap();
    let limits = Limits {
        max_payload_bytes: 700,
        max_frame_bytes: 1_043,
        ..Limits::default()
    };
    let mut hosts = fleet(NOW, &scratch.0, &[limits; 1 + HEARERS]).unwrap();
    let most = ANSWER / limits.max_frame_bytes;
    // One message to a frame, and as many as fill an answer of each peer.
    let peers = &mut hosts[1..];
    for n in 0..HEARERS * most {
        let mail = draft("owner", &[b'x'; 700]).unwrap();
        let _ = peers[n % HEARERS].station.send(NOW, mail).unwrap();
    }
    let news: Vec<_> = peers
        .iter_mut()
        .map(|host| news(&mut host.station))
        .collect();
    for host in &mut *peers {
        for news in &news {
            let _ = host.station.absorb(NOW, news).unwrap();
        }
    }
    peers.iter_mut().for_each(fold);
    let _ = exchange(&mut hosts, NOW, || true);

    // Where there is room for all these answers, it does not read before there are more.
    let answers = HEARERS * most;
    let turns = 2 * room(limits.max_frame_bytes + Ring::OVERHEAD) / answers + 1;
    let (mut beats, mut lost) = (0, 0);
    while !agree(&hosts) {
        beats += 1;
        assert!(beats <= 8, "the newcomer never catches up");
        for _ in 0..turns {
            hosts[0].beat().unwrap();
            let _ = exchange(&mut hosts[1..], NOW, || false);
            hosts[1..].iter_mut().for_each(|host| host.beat().unwrap());
        }
        let heard = exchange(&mut hosts[..1], NOW, || false);
        if beats == 1 {
            lost = turns * answers - heard.min(turns * answers);
        }
    }
    assert!(lost > 0, "nothing was lost");
}

/// They answer the same beacon, each with half of what it lacks.
#[test]
fn two_peers_do_not_tell_a_newcomer_the_same() {
    let scratch = Scratch::new().unwrap();
    let limits = Limits {
        max_payload_bytes: 700,
        max_frame_bytes: 1_043,
        ..Limits::default()
    };
    let mut hosts = fleet(NOW, &scratch.0, &[limits; 3]).unwrap();
    let most = ANSWER / limits.max_frame_bytes;
    // One message to a frame, and as many from each as one answer holds.
    for n in 0..2 * most {
        let mail = draft("owner", &[b'x'; 700]).unwrap();
        let _ = hosts[n % 2].station.send(NOW, mail).unwrap();
    }
    let news = [0, 1].map(|n: usize| news(&mut hosts[n].station));
    let _ = hosts[1].station.absorb(NOW, &news[0]).unwrap();
    let _ = hosts[0].station.absorb(NOW, &news[1]).unwrap();
    hosts.iter_mut().for_each(fold);
    let _ = exchange(&mut hosts, NOW, || true);

    hosts[2].beat().unwrap();
    // One after the other: a socket on Linux has no room for two answers.
    for n in 0..2 {
        let _ = exchange(&mut hosts[n..=n], NOW, || false);
        let _ = exchange(&mut hosts[2..], NOW, || false);
    }
    assert!(agree(&hosts));
}

/// Real-socket adversarial traffic: truncated envelopes, forged high sequence numbers claiming honest
/// peers, oversized datagrams, and validly signed malformed frames from a peer cannot poison replay
/// windows or stall convergence among honest peers.
#[test]
fn a_byzantine_peer_cannot_poison_windows_or_stall_honest_peers() {
    let scratch = Scratch::new().unwrap();
    let limits = Limits {
        max_payload_bytes: 512,
        max_frame_bytes: 1_024,
        ..Limits::default()
    };
    let mut hosts = fleet(NOW, &scratch.0, &[limits; 3]).unwrap();
    let baseline = hosts[1]
        .send(NOW, draft("owner", b"baseline").unwrap())
        .unwrap();
    let _ = exchange(&mut hosts, NOW, || false);
    assert!(hosts[0].station.board().message(baseline).is_some());

    let victim = hosts[0].socket.local_addr().unwrap();
    let attacker = UdpSocket::bind((Ipv4Addr::LOCALHOST, 0)).unwrap();
    attacker.set_nonblocking(true).unwrap();

    // Truncated envelopes across every boundary below Ring::OVERHEAD (84 bytes).
    for len in [0, 1, 3, 4, 19, 20, 83] {
        let mut raw = vec![0u8; len];
        if len >= 4 {
            raw[..4].copy_from_slice(&2_u32.to_be_bytes());
        }
        let _ = attacker.send_to(&raw, victim).unwrap();
    }

    // Forged high sequence numbers claiming station 2 (honest peer) with wrong key or bad signature.
    let mut wrong_key = hosts[1].ring.clone();
    wrong_key.key = secret(99);
    let bogus_frame = b"fora\x01\x01garbage";
    for high in [u128::MAX, u128::MAX - 1, u128::MAX - 128, 1u128 << 127] {
        let mut forged = wrong_key.seal(1, high, bogus_frame);
        let _ = attacker.send_to(&forged, victim).unwrap();
        forged[Ring::OVERHEAD - 1] ^= 0x80;
        let _ = attacker.send_to(&forged, victim).unwrap();
    }

    // Oversized datagram past max_frame_bytes + Ring::OVERHEAD, both forged and validly signed.
    let huge = vec![0xab; limits.max_frame_bytes + 128];
    let _ = attacker
        .send_to(&wrong_key.seal(1, u128::MAX, &huge), victim)
        .unwrap();
    let signed_huge = hosts[2].seal(1, &huge);
    let _ = hosts[2].socket.send_to(&signed_huge, victim).unwrap();

    // Validly signed malformed/truncated frames from station 3 (empty, bad magic, bad version,
    // unknown kind, truncated varint, trailing garbage).
    let malformed: [&[u8]; 6] = [
        b"",
        b"nope\x01\x01",
        b"fora\x99\x01",
        b"fora\x01\xfe",
        b"fora\x01\x01\x01\x00\x00\x00\x00\x00\x00\x00\x01\x00\x00\x00\x00\x00\x00\x00\x01\xff",
        b"fora\x01\x02\x00\x00\x00\x00",
    ];
    for frame in malformed {
        let datagram = hosts[2].seal(1, frame);
        let _ = hosts[2].socket.send_to(&datagram, victim).unwrap();
    }

    // Drain all hostile datagrams over the real socket: zero panics, zero state changes.
    let before = hosts[0].station.board().clone();
    let mut drained = 0;
    for datagram in waiting(&hosts[0]) {
        assert_eq!(hosts[0].receive(NOW, &datagram).unwrap(), Heard::default());
        drained += 1;
    }
    assert!(drained >= 15, "expected hostile datagrams, saw {drained}");
    assert_eq!(*hosts[0].station.board(), before);

    // Honest station 2's replay window was never poisoned: new mail, labels, and read marks arrive.
    let fresh = hosts[1]
        .send(NOW, draft("owner", b"after flood").unwrap())
        .unwrap();
    let (owner, pin) = (address("owner"), Label::new(Label::PIN).unwrap());
    hosts[1]
        .write(|batch| {
            batch.label(&owner, &Subject::Message(fresh), &pin)?;
            batch.mark_all_read(&owner, &owner)
        })
        .unwrap();
    settle(&mut hosts);
    assert!(agree(&hosts));
    assert_eq!(*hosts[0].station.board(), *hosts[1].station.board());
    assert_eq!(*hosts[1].station.board(), *hosts[2].station.board());
    assert!(hosts[0].station.board().has_read(&owner, fresh));
}

/// Real-socket clock jumps (far ahead, saturated near u64::MAX, and backward to 0 across restarts)
/// never corrupt boards, poison sequence numbers, or block honest peers from converging.
#[test]
fn extreme_clock_jumps_across_peers_and_restarts_do_not_stall_convergence() {
    let scratch = Scratch::new().unwrap();
    let limits = Limits::default();
    let mut hosts = fleet(NOW, &scratch.0, &[limits; 3]).unwrap();

    let honest_early = hosts[1]
        .send(NOW, draft("owner", b"on time").unwrap())
        .unwrap();
    let _ = exchange(&mut hosts, NOW, || false);
    assert!(hosts[0].station.board().message(honest_early).is_some());

    // Station 2 jumps far ahead of max_lead, then near u64::MAX, then backward to 0.
    let far_ahead = NOW + 10 * limits.max_lead;
    let ahead_one = hosts[1]
        .send(far_ahead, draft("owner", b"far ahead").unwrap())
        .unwrap();
    let near_max = u64::MAX - 1;
    let ahead_two = hosts[1]
        .send(near_max, draft("owner", b"near max").unwrap())
        .unwrap();
    let back_to_zero = hosts[1]
        .send(0, draft("owner", b"clock reset").unwrap())
        .unwrap();

    // Station 3 stays at NOW and writes while station 2's ahead frames are on the wire.
    let peer_now = hosts[2]
        .send(NOW, draft("owner", b"honest peer").unwrap())
        .unwrap();
    let _ = exchange(&mut hosts, NOW, || false);

    // Station 1 accepts station 3's valid mail while refusing station 2's future-stamped mail.
    assert!(hosts[0].station.board().message(peer_now).is_some());
    assert!(hosts[0].station.board().message(ahead_one).is_none());
    assert!(hosts[0].station.board().message(ahead_two).is_none());
    assert!(hosts[0].station.board().message(back_to_zero).is_none());

    // Station 1 restarts across backward and forward clock jumps; peers still hear it every time.
    for jump in [0, 1, NOW / 2, far_ahead, 0] {
        restart(&scratch, &mut hosts, 0, jump).unwrap();
        let ping = hosts[0]
            .send(NOW, draft("owner", b"after restart").unwrap())
            .unwrap();
        let _ = exchange(&mut hosts, NOW, || false);
        assert!(hosts[2].station.board().message(ping).is_some());
    }

    // Once all clocks catch up to near_max, beacons converge every peer to the exact same board.
    let mut beats = 0;
    while !hosts
        .windows(2)
        .all(|pair| pair[0].station.board() == pair[1].station.board())
    {
        beats += 1;
        assert!(beats <= 10, "did not converge after clock catch-up");
        hosts.iter_mut().for_each(|host| host.beat().unwrap());
        while exchange(&mut hosts, near_max, || false) > 0 {}
    }
    for id in [honest_early, ahead_one, ahead_two, back_to_zero, peer_now] {
        assert!(hosts[0].station.board().message(id).is_some());
    }
}

/// Five hosts on real sockets under sustained burst loss, reversed delivery order, and duplicate
/// datagrams while concurrently writing, replying, retiring, labeling, and marking read still
/// converge to bit-identical boards and fall silent.
#[test]
fn sustained_burst_loss_reordering_and_duplicates_still_converge() {
    let scratch = Scratch::new().unwrap();
    let limits = Limits {
        max_payload_bytes: 512,
        max_frame_bytes: 1_024,
        ..Limits::default()
    };
    let mut hosts = fleet(NOW, &scratch.0, &[limits; 5]).unwrap();
    let (owner, worker) = (address("owner"), address("worker"));
    let pin = Label::new(Label::PIN).unwrap();

    // Deliver waiting datagrams with sustained burst drops, reversed order, and duplicates.
    let deliver_adversarial = |hosts: &mut [Host], round: usize| {
        for host in hosts {
            let mut batch = waiting(host);
            batch.reverse();
            let keep = batch.len().div_ceil(2);
            let slice = if round.is_multiple_of(2) {
                &batch[..keep]
            } else {
                &batch[batch.len() - keep..]
            };
            for (idx, datagram) in slice.iter().enumerate() {
                let _ = host.receive(NOW, datagram).unwrap();
                if idx.is_multiple_of(3) {
                    // Duplicate delivery: must be dropped by replay guard.
                    assert_eq!(host.receive(NOW, datagram).unwrap(), Heard::default());
                }
            }
        }
    };

    for round in 0..6 {
        for (idx, host) in hosts.iter_mut().enumerate() {
            let body = vec![(round * 7 + idx) as u8; 180 + idx * 40];
            let sent = host.send(NOW, draft("owner", &body).unwrap()).unwrap();
            let entry = host.station.board().query(Query::all()).next();
            if let Some(first) = entry {
                let first_id = first.id;
                let reply = first.answer(&worker, b"reply");
                let _ = host.send(NOW, reply).unwrap();
                if (round + idx).is_multiple_of(2) {
                    host.write(|batch| batch.label(&owner, &Subject::Message(sent), &pin))
                        .unwrap();
                } else {
                    host.write(|batch| batch.retire([first_id])).unwrap();
                }
            }
            if round == 3 && idx == 0 {
                host.write(|batch| batch.mark_all_read(&owner, &owner))
                    .unwrap();
            }
            if round == 5 && idx == 4 {
                host.write(|batch| batch.forget_read(&worker, &owner))
                    .unwrap();
            }
        }
        hosts.iter_mut().for_each(|host| host.beat().unwrap());
        deliver_adversarial(&mut hosts, round);
    }

    let mut beats = 0;
    while !hosts
        .windows(2)
        .all(|pair| pair[0].station.board() == pair[1].station.board())
    {
        beats += 1;
        assert!(beats <= 30, "fleet stalled under sustained burst loss");
        hosts.iter_mut().for_each(|host| host.beat().unwrap());
        deliver_adversarial(&mut hosts, beats);
    }

    // Drain any in-flight answers from the final converging beat, then verify silence.
    while exchange(&mut hosts, NOW, || false) > 0 {}
    hosts.iter_mut().for_each(|host| host.beat().unwrap());
    let beacons = exchange(&mut hosts, NOW, || false);
    assert_eq!(beacons, 5 * HEARERS);
    assert_eq!(exchange(&mut hosts, NOW, || false), 0);
}
