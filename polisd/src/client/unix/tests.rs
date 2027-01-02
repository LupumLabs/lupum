use super::*;
use crate::{
    client::Client,
    wire::{Principal, Query, Reply},
};
use alloc::{format, vec};
use core::sync::atomic::{AtomicU32, Ordering};
use proptest::prelude::*;
use std::{
    env,
    fs::{self, DirBuilder, Permissions},
    io::Write as _,
    os::unix::{
        fs::{DirBuilderExt, MetadataExt, PermissionsExt, symlink},
        net::UnixListener,
    },
    path::PathBuf,
    process,
};

struct Sandbox(PathBuf);
impl Sandbox {
    fn new() -> Self {
        static UNIQUE: AtomicU32 = AtomicU32::new(0);
        let id = UNIQUE.fetch_add(1, Ordering::Relaxed);
        let path = env::temp_dir().join(format!("pu{}-{id}", process::id()));
        DirBuilder::new().mode(0o700).create(&path).unwrap();
        Self(path)
    }

    fn socket(&self) -> PathBuf {
        self.0.join(local::SOCKET)
    }
    fn listen(&self) -> UnixListener {
        let listener = UnixListener::bind(self.socket()).unwrap();
        listener.set_nonblocking(true).unwrap();
        listener
    }
    fn door(&self) -> UnixDoor {
        UnixDoor::open(&self.0).unwrap()
    }
}

impl Drop for Sandbox {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn deadline() -> Instant {
    Instant::now() + Duration::from_secs(5)
}

fn accept(listener: &UnixListener) -> UnixStream {
    local::ready(listener, PollFlags::IN, deadline()).unwrap();
    let (stream, _) = listener.accept().unwrap();
    stream.set_nonblocking(false).unwrap();
    stream
        .set_read_timeout(Some(Duration::from_secs(5)))
        .unwrap();
    stream
        .set_write_timeout(Some(Duration::from_secs(5)))
        .unwrap();
    stream
}

fn respond(listener: &UnixListener, answer: &[u8]) -> Vec<u8> {
    let mut stream = accept(listener);
    let mut input = Vec::new();
    stream.read_to_end(&mut input).unwrap();
    stream.write_all(answer).unwrap();
    input
}

#[test]
fn one_frame_per_connection_and_a_restart_preserve_the_original_directory() {
    let state = Sandbox::new();
    let info = fs::metadata(&state.0).unwrap();
    let mut door = state.door();
    for reply in [b"first\n".as_slice(), b"second\n"] {
        let server = state.listen();
        thread::scope(|scope| {
            let worker = scope.spawn(|| respond(&server, reply));
            let answer = door
                .ask(Frame::new(b"request").unwrap(), deadline())
                .unwrap();
            assert_eq!(answer, &reply[..reply.len() - 1]);
            let addressed = format!("{}:{} request\n", info.dev(), info.ino());
            assert_eq!(worker.join().unwrap(), addressed.as_bytes());
        });
        drop(server);
        fs::remove_file(state.socket()).unwrap();
        assert_eq!(door.listens(deadline()), Err(Fault::Offline));
    }
}

#[test]
fn a_same_uid_replacement_cannot_receive_the_old_doors_request() {
    let root = Sandbox::new();
    let state = root.0.join("state");
    DirBuilder::new().mode(0o700).create(&state).unwrap();
    let mut door = UnixDoor::open(&state).unwrap();
    fs::rename(&state, root.0.join("old")).unwrap();
    DirBuilder::new().mode(0o700).create(&state).unwrap();
    let replacement = UnixListener::bind(state.join(local::SOCKET)).unwrap();
    replacement.set_nonblocking(true).unwrap();
    let result = door.ask(Frame::new(b"payload").unwrap(), deadline());
    assert_eq!(result, Err(DeliveryError::NotTaken(Fault::Identity)));
    assert_eq!(
        replacement.accept().unwrap_err().kind(),
        ErrorKind::WouldBlock
    );
}

#[test]
fn directory_and_socket_checks_precede_transmission() {
    let root = Sandbox::new();
    let other = Sandbox::new();
    let server = other.listen();
    let door = root.door();
    let alias = root.0.join("link");
    symlink(&other.0, &alias).unwrap();
    assert!(matches!(UnixDoor::open(&alias), Err(Fault::Identity)));
    assert!(matches!(
        UnixDoor::open(&alias.join("")),
        Err(Fault::Identity)
    ));
    symlink(other.socket(), root.socket()).unwrap();
    assert_eq!(door.listens(deadline()), Err(Fault::Identity));
    assert_eq!(server.accept().unwrap_err().kind(), ErrorKind::WouldBlock);
    fs::remove_file(root.socket()).unwrap();
    fs::write(root.socket(), b"ordinary").unwrap();
    assert_eq!(door.listens(deadline()), Err(Fault::Identity));
    assert_eq!(fs::read(root.socket()).unwrap(), b"ordinary");
    assert!(matches!(
        UnixDoor::open(Path::new("state")),
        Err(Fault::Identity)
    ));
    assert!(matches!(
        UnixDoor::open(&root.0.join("x".repeat(110))),
        Err(Fault::Identity)
    ));
    let parent_traversal = root
        .0
        .join("..")
        .join(root.0.file_name().expect("dir name"));
    assert_eq!(
        UnixDoor::open(&parent_traversal).unwrap_err(),
        Fault::Identity
    );
    assert!(!format!("{door:?}").contains(root.0.to_string_lossy().as_ref()));
}

#[test]
fn expired_deadlines_do_not_open_a_connection() {
    let root = Sandbox::new();
    let server = root.listen();
    let mut door = root.door();
    assert_eq!(
        door.ask(Frame::new(b"payload").unwrap(), Instant::now()),
        Err(DeliveryError::NotTaken(Fault::Timeout))
    );
    assert_eq!(server.accept().unwrap_err().kind(), ErrorKind::WouldBlock);
}

#[test]
fn a_complete_early_refusal_survives_a_short_write() {
    let state = Sandbox::new();
    let server = state.listen();
    let door = state.door();
    let bytes = vec![b'x'; crate::wire::MAX_REQUEST_BYTES - 1];
    let request = Frame::new(&bytes).unwrap();
    thread::scope(|scope| {
        scope.spawn(|| {
            let mut stream = accept(&server);
            stream.write_all(b"Busy\n").unwrap();
            stream.shutdown(Shutdown::Write).unwrap();
        });
        assert_eq!(door.exchange(request, deadline()).unwrap(), b"Busy");
    });
}

#[test]
fn complete_delivery_requires_a_single_bounded_reply_and_end_of_file() {
    let state = Sandbox::new();
    let server = state.listen();
    let mut door = state.door();
    for invalid in [
        b"".as_slice(),
        b"\n",
        b"partial",
        b"one\ntwo\n",
        b"one\ntrailing",
    ] {
        thread::scope(|scope| {
            let worker = scope.spawn(|| respond(&server, invalid));
            let answer = door.ask(Frame::new(b"write").unwrap(), deadline());
            assert_eq!(
                answer,
                Err(DeliveryError::Unanswered(Fault::Protocol(
                    ProtocolError::Encoding
                )))
            );
            assert!(worker.join().unwrap().ends_with(b" write\n"));
        });
    }
    let mut bytes = vec![b'a'; MAX_ANSWER_BYTES];
    *bytes.last_mut().unwrap() = b'\n';
    for oversized in [false, true] {
        if oversized {
            bytes.push(b'\n');
        }
        thread::scope(|scope| {
            scope.spawn(|| respond(&server, &bytes));
            let answer = door.ask(Frame::new(b"read").unwrap(), deadline());
            if oversized {
                assert_eq!(
                    answer,
                    Err(DeliveryError::Unanswered(Fault::Protocol(
                        ProtocolError::Limit
                    )))
                );
            } else {
                assert_eq!(answer.unwrap().len(), MAX_ANSWER_BYTES - 1);
            }
        });
    }
}

#[test]
fn discovery_and_inspection_use_the_same_checked_directory() {
    use crate::wire::{Origin, ThreadRef};
    let root = Sandbox::new();
    let server = root.listen();
    thread::scope(|scope| {
        let peer=scope.spawn(||{
            let first=respond(&server,b"{\"ok\":{\"capabilities\":[\"core.priority.read\"]},\"schema\":\"polis.local.v2\"}\n");
            let next=respond(&server,b"{\"ok\":{\"show\":{\"head\":{\"thread\":\"local:1\"}}},\"schema\":\"polis.local.v2\"}\n");
            for (bytes,verb) in [(first,"capabilities"),(next,"inspect")]{
                let split=bytes.iter().position(|&b|b==b' ').unwrap();
                let value:serde_json::Value=serde_json::from_slice(&bytes[split+1..]).unwrap();
                assert_eq!(value["verb"],verb);
                assert_eq!(value["as"],"maker");
            }
        });
        let mut client =
            Client::connect(root.door(), Principal::new("maker").unwrap(), deadline()).unwrap();
        let inspect = Query::Inspect {
            thread: ThreadRef::new("local:1").unwrap(),
            origin: Origin::Beginning,
            tail: None,
            seals: false,
        };
        assert!(matches!(
            client.query(&inspect, deadline()),
            Ok(Reply::Data(_))
        ));
        peer.join().unwrap();
    });
}

#[test]
fn connection_reset_only_counts_as_eof_after_a_complete_newline() {
    let (client, server) = UnixStream::pair().unwrap();
    client.set_nonblocking(true).unwrap();
    // Write unread bytes to the peer and drop the peer without reading them.
    let mut writer = &client;
    let _ = writer.write_all(&[b'x'; 4096]);
    drop(server);
    let err = receive(&client, deadline()).unwrap_err();
    assert!(matches!(
        err,
        Fault::Io(ErrorKind::ConnectionReset) | Fault::Protocol(ProtocolError::Encoding)
    ));
    // Verify the exact ConnectionReset decision branch directly.
    assert_eq!(
        reset_outcome(b""),
        Err(Fault::Io(ErrorKind::ConnectionReset))
    );
    assert_eq!(
        reset_outcome(b"partial"),
        Err(Fault::Io(ErrorKind::ConnectionReset))
    );
    assert_eq!(reset_outcome(b"complete\n"), Ok(()));
}

#[test]
fn ancestor_symlinks_are_allowed_while_post_connect_errors_close_write_half() {
    // Ancestor symlinks (like /tmp -> /private/tmp on macOS) are permitted; only the final
    // state directory component and socket entry must be non-symlinks.
    let root = Sandbox::new();
    let real_parent = root.0.join("real");
    let state = real_parent.join("state");
    DirBuilder::new().mode(0o700).create(&real_parent).unwrap();
    DirBuilder::new().mode(0o700).create(&state).unwrap();
    let link_parent = root.0.join("via");
    symlink(&real_parent, &link_parent).unwrap();
    let via_state = link_parent.join("state");
    let mut door = UnixDoor::open(&via_state).unwrap();
    let server = UnixListener::bind(state.join(local::SOCKET)).unwrap();
    server.set_nonblocking(true).unwrap();
    thread::scope(|scope| {
        let worker = scope.spawn(|| respond(&server, b"ok\n"));
        assert_eq!(
            door.ask(Frame::new(b"ping").unwrap(), deadline()).unwrap(),
            b"ok"
        );
        assert!(worker.join().unwrap().ends_with(b" ping\n"));
    });

    // Post-connect verification failures must shut down the write half on the actual
    // reach-verification path so a peer observes EOF even if an inherited fd copy survives.
    let (client, mut peer) = UnixStream::pair().unwrap();
    let _inherited = client.try_clone().unwrap();
    assert_eq!(door.verify_peer(&client, false), Err(Fault::Identity));
    drop(client);
    peer.set_read_timeout(Some(Duration::from_secs(2))).unwrap();
    let mut buf = [0_u8; 8];
    assert_eq!(peer.read(&mut buf).unwrap(), 0);

    drop(server);
    fs::remove_file(state.join(local::SOCKET)).unwrap();
    let (client, mut peer) = UnixStream::pair().unwrap();
    let _inherited = client.try_clone().unwrap();
    assert_eq!(door.verify_peer(&client, true), Err(Fault::Offline));
    drop(client);
    peer.set_read_timeout(Some(Duration::from_secs(2))).unwrap();
    assert_eq!(peer.read(&mut buf).unwrap(), 0);
}

#[test]
fn stalled_partial_write_is_not_taken_while_stalled_reply_is_unanswered() {
    // 1. Stalled partial write: shrink client SO_SNDBUF explicitly so a max-sized frame
    // cannot fit on any host regardless of default kernel socket buffer sizes.
    let (client, _server) = UnixStream::pair().unwrap();
    client.set_nonblocking(true).unwrap();
    rustix::net::sockopt::set_socket_send_buffer_size(&client, 4096).unwrap();
    let mut huge = vec![b'a'; MAX_REQUEST_BYTES - 1];
    huge.push(b'\n');
    let err =
        exchange_stream(&client, &huge, Instant::now() + Duration::from_millis(80)).unwrap_err();
    assert_eq!(err, DeliveryError::NotTaken(Fault::Timeout));

    // 2. Complete delivered request with stalled reply: Unanswered(Timeout).
    let (client, mut server) = UnixStream::pair().unwrap();
    client.set_nonblocking(true).unwrap();
    let err = exchange_stream(
        &client,
        b"0:0 write\n",
        Instant::now() + Duration::from_millis(80),
    )
    .unwrap_err();
    assert_eq!(err, DeliveryError::Unanswered(Fault::Timeout));
    let mut received = Vec::new();
    server.read_to_end(&mut received).unwrap();
    assert_eq!(received, b"0:0 write\n");
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]
    #[test]
    fn relaxing_group_or_other_permissions_invalidates_an_existing_door(bits in 1u32..=0o77){
        let root=Sandbox::new();
        let door=root.door();
        let _server=root.listen();
        fs::set_permissions(&root.0,Permissions::from_mode(0o700|bits)).unwrap();
        prop_assert_eq!(door.listens(deadline()),Err(Fault::Identity));
        prop_assert!(matches!(UnixDoor::open(&root.0),Err(Fault::Identity)));
    }
}
