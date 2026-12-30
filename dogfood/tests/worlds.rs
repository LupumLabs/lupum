//! Two small worlds, each with a bug and its mend: the drivers find the bug, and
//! its ticket is red before the mend and green after.
#![cfg(feature = "alloc")]

use dogfood::service::{Failure, Service, Survey, explore, fuzz, replay, sweep};
use dogfood::{Seed, Ticket};
use std::collections::VecDeque;
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::sync::{Arc, Mutex, MutexGuard, PoisonError};
use std::{mem, thread};

#[track_caller]
fn broke<E>(result: Result<Survey, Failure<E>>) -> (Ticket, E) {
    match result {
        Err(Failure::Broke { ticket, error }) => (ticket, error),
        other => panic!("{other:?}"),
    }
}

/// A write-ahead log on a disk that refuses, loses replies, tears writes and dies.
mod log {
    use super::*;

    pub enum Trouble {
        /// Refused, or done and the reply is lost. The caller cannot tell.
        NoReply,
        /// The power is gone, in the middle of a write.
        Down,
    }

    pub trait Store {
        fn append(&self, bytes: &[u8]) -> Result<(), Trouble>;
        fn read(&self) -> Vec<u8>;
        fn cut(&self, len: usize);
    }

    type Shared = Arc<dyn Store + Send + Sync>;

    /// Takes a poisoned lock too, as `Service::lend` asks of its swap.
    fn lock<T>(mutex: &Mutex<T>) -> MutexGuard<'_, T> {
        mutex.lock().unwrap_or_else(PoisonError::into_inner)
    }

    /// The hook: `'static`, shared, and with a service only while one is lent.
    struct Disk {
        service: Mutex<Service>,
        bytes: Mutex<Vec<u8>>,
    }

    impl Store for Disk {
        fn append(&self, bytes: &[u8]) -> Result<(), Trouble> {
            let fault = lock(&self.service).fault(2 + bytes.len() as u32);
            let (kept, reply) = match fault {
                None => (bytes.len(), Ok(())),
                Some(0) => (0, Err(Trouble::NoReply)),
                Some(1) => (bytes.len(), Err(Trouble::NoReply)),
                Some(torn) => (torn as usize - 2, Err(Trouble::Down)),
            };
            lock(&self.bytes).extend(&bytes[..kept]);
            reply
        }
        fn read(&self) -> Vec<u8> {
            lock(&self.bytes).clone()
        }
        fn cut(&self, len: usize) {
            lock(&self.bytes).truncate(len);
        }
    }

    struct Log {
        store: Shared,
        values: Vec<u8>,
    }

    fn record(number: u8, value: u8) -> [u8; 3] {
        [number, value, 0xA5 ^ number ^ value.rotate_left(3)]
    }

    impl Log {
        /// Reads up to the first bad record. The bug: it leaves a torn tail there,
        /// and the next record goes behind it, where no one will read it.
        fn open(store: Shared, is_mended: bool) -> Self {
            let mut values = Vec::new();
            let mut good = 0;
            for found in store.read().as_chunks::<3>().0 {
                if *found != record(found[0], found[1]) {
                    break;
                }
                good += 3;
                // Else it is there twice, after a lost reply.
                if usize::from(found[0]) == values.len() {
                    values.push(found[1]);
                }
            }
            if is_mended {
                store.cut(good);
            }
            Self { store, values }
        }

        fn put(&mut self, value: u8) -> Result<(), Trouble> {
            let record = record(self.values.len() as u8, value);
            let again = |reply| match reply {
                Err(Trouble::NoReply) => self.store.append(&record),
                reply => reply,
            };
            again(again(self.store.append(&record)))?;
            self.values.push(value);
            Ok(())
        }
    }

    /// Writes some values, restarts now and then and after each failure, and reads back.
    fn work(disk: Arc<Disk>, is_mended: bool) -> Result<(), String> {
        let open = || Log::open(disk.clone(), is_mended);
        let mut log = open();
        let mut promised = Vec::new();
        let count = 4 - lock(&disk.service).pick(4) as u8;
        for value in 1..=count {
            if log.put(value).is_ok() {
                promised.push(value);
            } else {
                log = open();
            }
            if lock(&disk.service).fault(1).is_some() {
                log = open();
            }
        }
        let found = open().values;
        if !found.is_sorted_by(|a, b| a < b) {
            return Err(format!("{found:?} is not what was written"));
        }
        match promised.iter().find(|value| !found.contains(value)) {
            Some(value) => Err(format!("{value} was promised and is gone")),
            None => Ok(()),
        }
    }

    fn lend<R>(s: &mut Service, body: impl FnOnce(Arc<Disk>) -> R) -> R {
        let service = Mutex::new(Service::inert());
        let bytes = Mutex::default();
        let disk = Arc::new(Disk { service, bytes });
        let hook = Arc::clone(&disk);
        s.lend(|s| mem::swap(s, &mut lock(&hook.service)), || body(disk))
    }

    fn body(is_mended: bool) -> impl Fn(&mut Service) -> Result<(), String> {
        move |s| lend(s, |disk| work(disk, is_mended))
    }

    /// The first append is torn after one byte of three.
    const TORN: &str = "dogfood1:1.4/6#f8faa3c8";

    #[test]
    fn a_sweep_finds_the_torn_tail_and_vouches_for_the_mend() {
        let (ticket, error) = broke(sweep(3, u64::MAX, body(false)));
        assert_eq!(ticket.to_string(), TORN);
        assert_eq!(error, "2 was promised and is gone");
        assert_eq!(broke(replay(&ticket, body(false))), (ticket.clone(), error));
        assert_eq!(replay(&ticket, body(true)).unwrap().faults(), 1);
        let survey = sweep(3, u64::MAX, body(true)).unwrap();
        assert!(survey.runs() > 1000, "{survey:?}");
    }

    #[test]
    fn an_explore_finds_it_and_shrinks_it_to_one_fault() {
        for raw in 0..60 {
            let (ticket, _) = broke(explore(Seed::new(raw), 2000, body(false)));
            assert_eq!(ticket.marks().len(), 1, "seed {raw}: {ticket}");
            assert_eq!(ticket.marks()[0].way(), 4, "seed {raw}: {ticket}");
            assert!(replay(&ticket, body(false)).is_err());
            assert!(replay(&ticket, body(true)).is_ok());
        }
        assert!(explore(Seed::new(0), 3000, body(true)).is_ok());
    }

    #[test]
    fn a_fuzzer_finds_it() {
        // A pick of one byte, and a write that is torn at its second byte.
        let (ticket, _) = broke(fuzz(&[0, 5], body(false)));
        assert_eq!(ticket.to_string(), TORN);
        assert!(fuzz(&[0, 5], body(true)).is_ok());
    }

    /// The hook is `'static`, so it may work on another thread.
    #[test]
    fn a_hook_may_leave_the_thread() {
        let body = |is_mended| {
            move |s: &mut Service| {
                lend(s, |disk| {
                    thread::spawn(move || work(disk, is_mended)).join().unwrap()
                })
            }
        };
        assert_eq!(broke(sweep(1, 99, body(false))).0.to_string(), TORN);
        assert!(sweep(1, 99, body(true)).is_ok());
    }

    /// A panic brings the service home, so the body can catch it and keep the ticket.
    #[test]
    fn a_panic_in_a_body_keeps_its_ticket() {
        let body = |is_mended| {
            move |s: &mut Service| {
                let work = || lend(s, |disk| work(disk, is_mended).unwrap());
                catch_unwind(AssertUnwindSafe(work))
                    .map_err(|payload| *payload.downcast::<String>().unwrap())
            }
        };
        let (ticket, error) = broke(sweep(1, 99, body(false)));
        assert_eq!(ticket.to_string(), TORN);
        assert!(error.contains("2 was promised and is gone"));
        assert!(replay(&ticket, body(true)).is_ok());
    }

    /// A panic under the lock poisons it, and the swap must still bring the service home.
    #[test]
    fn a_panic_under_the_lock_keeps_its_ticket() {
        let body = |is_mended: bool| {
            move |s: &mut Service| {
                let work = |disk: Arc<Disk>| {
                    let mut held = lock(&disk.service);
                    assert!(
                        held.fault(1).is_none() || is_mended,
                        "broken under the lock"
                    );
                };
                catch_unwind(AssertUnwindSafe(|| lend(s, work))).map_err(|_| ())
            }
        };
        let (ticket, ()) = broke(sweep(1, 9, body(false)));
        assert_eq!(ticket.marks()[0].to_string(), "0.1/2");
        assert!(replay(&ticket, body(true)).is_ok());
    }

    #[test]
    fn an_early_return_brings_the_service_home() {
        let result = sweep(1, 99, |s| {
            lend(s, |disk| {
                disk.append(b"abc").map_err(|_| "no reply")?;
                Ok::<_, &str>(())
            })
        });
        assert_eq!(broke(result).1, "no reply");
    }
}

/// A register behind a link that loses, doubles and reorders, written by a clock that slips.
mod link {
    use super::*;

    #[derive(Clone, Copy)]
    struct Packet {
        number: u32,
        stamp: u32,
    }

    #[derive(Default)]
    struct Link(VecDeque<Packet>);

    impl Link {
        fn send(&mut self, s: &mut Service, packet: Packet) {
            let copies = match s.fault(2) {
                None => 1,
                Some(0) => 0,
                Some(_) => 2,
            };
            self.0.extend((0..copies).map(|_| packet));
        }

        fn take(&mut self, s: &mut Service) -> Option<Packet> {
            let others = self.0.len().saturating_sub(1) as u32;
            let index = s.fault(others).map_or(0, |other| other + 1);
            self.0.remove(index as usize)
        }
    }

    /// When the register takes a packet for news.
    #[derive(Clone, Copy)]
    enum News {
        /// It is not the last one again. A copy that comes late is taken for news.
        Unlike,
        /// It has a later stamp. After the clock slips, news is not taken for it.
        Later,
        /// It has a higher number.
        Higher,
    }

    impl News {
        fn is(self, packet: Packet, kept: Packet) -> bool {
            match self {
                Self::Unlike => packet.number != kept.number,
                Self::Later => packet.stamp > kept.stamp,
                Self::Higher => packet.number > kept.number,
            }
        }
    }

    /// Writes 1, 2 and 3, each until the register has seen it or four times; the
    /// error is the last write that was seen, and what the register holds in the end.
    fn body(news: News) -> impl Fn(&mut Service) -> Result<(), (u32, u32)> {
        move |s| {
            let mut link = Link::default();
            let mut kept = Packet {
                number: 0,
                stamp: 0,
            };
            let mut seen = 0;
            for number in 1..=3 - s.pick(3) {
                let slip = s.fault(3).map_or(0, |slip| slip + 1);
                let packet = Packet {
                    number,
                    stamp: 10 + 2 * number - slip,
                };
                for _ in 0..4 {
                    link.send(s, packet);
                    let Some(packet) = link.take(s) else { continue };
                    if news.is(packet, kept) {
                        kept = packet;
                    }
                    if packet.number == number {
                        seen = number;
                        break;
                    }
                }
                if seen < number {
                    return Ok(());
                }
            }
            while let Some(packet) = link.take(s) {
                if news.is(packet, kept) {
                    kept = packet;
                }
            }
            if kept.number == seen {
                Ok(())
            } else {
                Err((seen, kept.number))
            }
        }
    }

    #[test]
    fn a_slip_of_the_clock_loses_a_write() {
        let (ticket, error) = broke(sweep(2, u64::MAX, body(News::Later)));
        assert_eq!((ticket.marks().len(), error), (1, (3, 2)));
        assert_eq!(ticket.marks()[0].way(), 2);
        assert!(replay(&ticket, body(News::Later)).is_err());
        assert!(replay(&ticket, body(News::Higher)).is_ok());
    }

    /// It takes a copy and a reorder, so depth 1 cannot see it and says that it passes.
    #[test]
    fn a_late_copy_undoes_a_write() {
        assert!(sweep(1, u64::MAX, body(News::Unlike)).is_ok());
        let (ticket, _) = broke(sweep(2, u64::MAX, body(News::Unlike)));
        assert_eq!(ticket.marks().len(), 2);
        assert!(replay(&ticket, body(News::Unlike)).is_err());
        assert!(replay(&ticket, body(News::Higher)).is_ok());
        assert!(sweep(3, u64::MAX, body(News::Higher)).is_ok());
    }

    /// Three copies in a row undo a write as well, without a reorder, and no single edit
    /// leads from there to the least ticket. So a shrunk ticket has no mark to spare, and
    /// only most of them are the least.
    #[test]
    fn an_explore_finds_both_and_shrinks_them() {
        for (news, least) in [(News::Later, 1), (News::Unlike, 2)] {
            let mut minimal = 0;
            for raw in 0..100 {
                let (ticket, _) = broke(explore(Seed::new(raw), 5000, body(news)));
                minimal += usize::from(ticket.marks().len() == least);
                assert!(ticket.marks().len() >= least, "seed {raw}: {ticket}");
                assert!(replay(&ticket, body(news)).is_err());
                assert!(replay(&ticket, body(News::Higher)).is_ok());
                for spare in 0..ticket.marks().len() {
                    let mut marks: Vec<_> =
                        ticket.marks().iter().map(ToString::to_string).collect();
                    let _ = marks.remove(spare);
                    let seal = if marks.is_empty() { "" } else { "#00000000" };
                    let less = format!("dogfood1:{}{seal}", marks.join(","));
                    let result = replay(&less.parse().unwrap(), body(news));
                    assert!(
                        !matches!(result, Err(Failure::Broke { .. })),
                        "{ticket}, not {less}"
                    );
                }
            }
            assert!(minimal >= 85, "{minimal} of 100");
        }
        assert!(explore(Seed::new(0), 3000, body(News::Higher)).is_ok());
    }
}
