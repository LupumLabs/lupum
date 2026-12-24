#![cfg_attr(fuzzing, no_main)]

//! The firewall state machine over raw newline-delimited lines, the runtime's own input.
//!
//! Each input line is one event: `>` or untagged lines from the client, `<` from the server,
//! `~` and `^` oversized client and server heads (the bytes read before giving up), `?` the
//! roster refresh deadline, `!` the server's exit. After each event, calls held for the roster
//! leave as soon as it is current, as under the runtime. An input whose first line is exactly
//! `#strict` runs under the strict policy of support/mail.rs. Firewall ids count up from 1 across
//! both directions and roster refreshes, so seeds can answer them. Under `#strict` the seed
//! definitions list without raising the trail, so one batch can unseal a `fetch_page` outcome and
//! then call `post_public`, whose clearance that outcome's label exceeds.
//!
//! `!` ends nothing: the runtime stops there, but the lines after it go on to the same firewall, on
//! purpose. That only adds states, such as a roster gone stale under a den that is still full.
//!
//! Invariants asserted after every event:
//! - The trail never descends, and `Effects::commit` is its new label exactly when it rose.
//!   Receipts record every rise in order, each starting where the one before it ended. A client
//!   head, a refresh timeout, and exit never raise it, nor does a client line but for a call that
//!   names sealed outcomes.
//! - Every frame written to either side is one line that strict admission and serde_json
//!   read alike and that `read_line` reads back as the kind it was built as, to the same bytes.
//! - Every receipt and every frame to either side is owed to one message of the event, in order,
//!   and every request, held call, and roster refresh ends as its messages say
//!   (support/accounts.rs, which also names what it leaves out). A refresh stays within its pages
//!   and restarts, requests within `max_pending` per direction, and the den and the cursor table
//!   within capacity.
//! - A sealed call, however it ends, hands the client only the next den reference, in words that
//!   tell nothing of the outcome, and leaves the trail; an unseal shows what inspection left of it.
//!   Whatever else the client reads of the server's own words raises the trail first; a
//!   handshake, a ping, `roots/list`, and a pinned tool carry none.
//! - Calls leave only while the roster is current, for tools its listing named, and all that
//!   reaches the server is labelled with the trail and every reference it carries and admitted by
//!   its sink's clearance.
//! - Receipt reasons are sorted and distinct.
//! - Firewall ids strictly increase; an upstream progress token is its request's own id.
//!
//! Not covered: human release and tasks, which this policy leaves off, transport failures, and what
//! support/accounts.rs names.
//!
//! Run: `cargo fuzz run firewall_raw_lines -- -max_len=8192` (room to mint past
//! `MAX_CURSORS`: about 100 bytes per cursor).

use std::collections::BTreeSet;

use serde_json::{Value, json};
use wolfgang_mcp::{
    firewall::Firewall,
    frame::{Frame, FrameLimits, Inbound, read_line},
    strict::{self, JsonLimits},
};

#[path = "../support/accounts.rs"]
#[allow(dead_code, reason = "no tasks, no lost requests")]
mod accounts;
#[path = "../support/mail.rs"]
mod mail;

use accounts::{Accounts, Line, MAX_HELD, NONCE, Step};

const MAX_PENDING: usize = 4;
const DEN_ENTRIES: usize = 4;
const STEPS: usize = 256;
/// The longest input driven, whatever `-max_len` says: all its lines may be held at once, and no
/// frame written for them nears the limits it is read back under.
const MAX_INPUT: usize = MAX_HELD;

/// The definition seeds list; `#strict` pins it for the policy's four tools.
fn definition(name: &str) -> Value {
    json!({"name": name, "inputSchema": {"type": "object"}})
}

/// Writes `frame` as the runtime would and reads it back three ways.
fn reread(frame: &Frame) {
    let line = frame.to_line();
    let Some((&newline, body)) = line.split_last() else {
        panic!("a frame line is never empty");
    };
    assert_eq!(newline, b'\n', "a frame line ends with its newline");
    assert!(!body.contains(&b'\n'), "a frame is exactly one line");
    let theirs: Value =
        serde_json::from_slice(body).expect("serde_json reads every frame the firewall writes");
    let ours = strict::parse(body, JsonLimits::DEFAULT)
        .expect("strict admission reads every frame the firewall writes");
    assert_eq!(
        ours, theirs,
        "strict admission and serde_json read an emitted frame alike"
    );
    match read_line(body, FrameLimits::DEFAULT) {
        Ok(Inbound::Frame(again)) => {
            assert_eq!(
                again.kind(),
                frame.kind(),
                "an emitted frame reads back as the kind it was built as"
            );
            assert_eq!(
                again.to_line(),
                line,
                "reading back and rewriting an emitted frame is the identity"
            );
        }
        other => panic!("an emitted frame reads back as one frame, not {other:?}"),
    }
}

struct Session {
    fw: Firewall,
    accounts: Accounts,
}

impl Session {
    fn new(strict: bool) -> Self {
        let limits = json!({"max_pending": MAX_PENDING, "den_entries": DEN_ENTRIES, "den_bytes": DEN_ENTRIES * 4096});
        Self {
            fw: Firewall::new(mail::policy(&limits, false, strict, definition), NONCE)
                .expect("the fuzz policy builds an enforcer"),
            accounts: Accounts::default(),
        }
    }

    fn run(&mut self, line: Line) {
        let step = Step::take(&mut self.fw, &line);
        self.accounts.settle(self.fw.policy(), &step);
        let fx = &step.fx;
        for frame in fx.to_client.iter().chain(&fx.to_server) {
            reread(frame);
        }
        if matches!(line, Line::ClientHead(_) | Line::Timeout | Line::Exit) {
            assert_eq!(
                fx.commit(),
                None,
                "a client head, a refresh timeout, and exit never raise the trail"
            );
        }
        for receipt in &fx.receipts {
            let reasons: BTreeSet<_> = receipt.reasons.iter().collect();
            assert!(
                receipt.reasons.iter().eq(reasons),
                "receipt reasons are sorted and distinct: {:?}",
                receipt.reasons
            );
        }
    }
}

pub fn oracle(data: &[u8]) {
    let (strict, data) = match data.strip_prefix(b"#strict\n") {
        Some(rest) => (true, rest),
        None => (false, data),
    };
    let data = &data[..data.len().min(MAX_INPUT)];
    let mut session = Session::new(strict);
    for line in data.split(|&byte| byte == b'\n').take(STEPS) {
        let event = match line.split_first() {
            Some((&b'<', rest)) => Line::Server(rest.to_vec()),
            Some((&b'~', rest)) => Line::ClientHead(rest.to_vec()),
            Some((&b'^', rest)) => Line::ServerHead(rest.to_vec()),
            Some((&b'?', _)) => Line::Timeout,
            Some((&b'!', _)) => Line::Exit,
            Some((&b'>', rest)) => Line::Client(rest.to_vec()),
            _ => Line::Client(line.to_vec()),
        };
        session.run(event);
        while session.fw.has_ready_deferred_calls() {
            session.run(Line::Drain(usize::MAX));
        }
    }
    session.run(Line::Exit);
}

#[cfg(fuzzing)]
libfuzzer_sys::fuzz_target!(|data: &[u8]| oracle(data));
