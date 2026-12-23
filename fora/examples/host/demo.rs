//! A fleet of hosts on loopback, for the demonstration and the tests.

use std::fs::{self, DirBuilder, File};
use std::io::{self, ErrorKind};
#[cfg(not(test))]
use std::net::UdpSocket;
use std::net::{Ipv4Addr, SocketAddr};
use std::num::NonZeroU32;
use std::os::unix::fs::DirBuilderExt;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use ed25519_dalek::SigningKey;
use fora::{Address, Draft, Label, Limits, Query, Subject, Topic};

use crate::host::{Host, Outcome, Peer, Ring, glance};
#[cfg(test)]
use crate::sim::UdpSocket;

/// A new folder that only this user can enter, removed at the end.
pub struct Scratch(pub PathBuf);

impl Scratch {
    pub fn new() -> io::Result<Self> {
        let mut attempt = 0;
        loop {
            let name = format!("fora-host-{}-{attempt}", std::process::id());
            let path = std::env::temp_dir().join(name);
            // Never a folder that was already there, whoever made it.
            match DirBuilder::new().mode(0o700).create(&path) {
                Err(error) if error.kind() == ErrorKind::AlreadyExists => attempt += 1,
                made => {
                    let scratch = made.map(|()| Self(path))?;
                    // Stations are enrolled in here, so it must not vanish from under them.
                    File::open(std::env::temp_dir())?.sync_all()?;
                    return Ok(scratch);
                }
            }
        }
    }
}

impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

/// Hosts on loopback who know each other, enrolled for the first time.
pub fn fleet(folder: &Path, limits: &[Limits]) -> Outcome<Vec<Host>> {
    start(Host::enrol, folder, limits)
}

type Start = fn(&Path, Ring, UdpSocket, Limits) -> Outcome<Host>;

fn start(start: Start, folder: &Path, limits: &[Limits]) -> Outcome<Vec<Host>> {
    let sockets: Vec<UdpSocket> = limits
        .iter()
        .map(|_| UdpSocket::bind((Ipv4Addr::LOCALHOST, 0)))
        .collect::<io::Result<_>>()?;
    let addresses: Vec<SocketAddr> = sockets
        .iter()
        .map(UdpSocket::local_addr)
        .collect::<io::Result<_>>()?;
    let mut hosts = Vec::new();
    for ((station, socket), &limits) in (1..).zip(sockets).zip(limits) {
        let folder = folder.join(station.to_string());
        hosts.push(start(&folder, ring(station, &addresses), socket, limits)?);
    }
    Ok(hosts)
}

/// Stands in for a real secret key, and proves nothing to anyone who has read this file.
pub fn secret(station: u32) -> SigningKey {
    let mut seed = [0; 32];
    seed[..4].copy_from_slice(&station.to_be_bytes());
    SigningKey::from_bytes(&seed)
}

pub fn ring(station: u32, addresses: &[SocketAddr]) -> Ring {
    let peers = (1..).zip(addresses).filter(|(id, _)| *id != station);
    Ring {
        board: *b"an example board",
        station: NonZeroU32::new(station).expect("stations count from one"),
        key: secret(station),
        peers: peers
            .map(|(id, &at)| {
                let key = secret(id).verifying_key();
                (
                    id,
                    Peer {
                        key,
                        at,
                        answered: false,
                    },
                )
            })
            .collect(),
    }
}

pub fn draft(to: &str, body: &[u8]) -> Outcome<Draft> {
    Ok(Draft {
        to: Address::new(to)?,
        from: Address::new("astra")?,
        topic: Topic::new("example")?,
        reply: None,
        body: body.to_vec(),
    })
}

/// Loses a message on purpose, lets one beacon bring it back, counts unread mail from the files
/// alone, starts everything again, and drops the label of a topic that is done with.
pub fn run() -> Outcome<()> {
    let scratch = Scratch::new()?;
    let limits = [Limits::default(); 2];
    let mut hosts = fleet(&scratch.0, &limits)?;
    for body in [&b"lost on the way"[..], b"delivered"] {
        let _ = hosts[0].send(clock()?, draft("owner", body)?)?;
    }
    let _lost = hosts[1].poll()?;
    listen(&mut hosts)?;
    show("at first", &hosts[1]);

    hosts[1].beat()?;
    listen(&mut hosts)?;
    show("after one beacon", &hosts[1]);

    let (owner, mute) = (Address::new("owner")?, Label::new(Label::MUTE)?);
    let done = Subject::Topic(Topic::new("example")?);
    hosts[1].write(|station| Ok(((), station.label(&owner, &done, &mute)?)))?;
    hosts.iter_mut().try_for_each(Host::save)?;
    // Another process could ask this while the host runs.
    let passing = glance(&scratch.0.join("2"), 1 << 20)?;
    println!("unread: {}", passing.unread(&owner, &owner).count);
    drop(hosts);
    let mut hosts = start(Host::reopen, &scratch.0, &limits)?;
    show("reopened", &hosts[1]);
    let dropped = hosts[1].sweep(|subject| *subject == done, |_| false)?;
    println!("labels dropped: {dropped}");
    Ok(())
}

/// The wall clock, in the nanoseconds that [`Limits::default`] assumes.
fn clock() -> Outcome<u64> {
    let since = SystemTime::now().duration_since(UNIX_EPOCH)?;
    Ok(since.as_nanos().try_into()?)
}

/// Handles datagrams for a moment. A service would wait on its socket and its next beat.
fn listen(hosts: &mut [Host]) -> Outcome<()> {
    for _ in 0..10 {
        for host in &mut *hosts {
            while let Some(datagram) = host.poll()? {
                let _ = host.receive(clock()?, &datagram)?;
            }
        }
        std::thread::sleep(Duration::from_millis(2));
    }
    Ok(())
}

fn show(when: &str, host: &Host) {
    println!("{when}:");
    for entry in host.station.board().query(&Query::all()).entries {
        // Bodies are anyone's bytes, and a terminal obeys some of them.
        println!("  {}", entry.message.body.escape_ascii());
    }
}
