use super::*;
use crate::wire::{
    Announcement, Audience, Capability, Destination, Effect, Extension, Idempotency, Message,
    MessageBody, MessageKind, Nice, Origin, Payload, Principal, Retry, Topic,
};
use alloc::format;
use core::num::NonZeroU64;
use proptest::prelude::*;

fn caller() -> Principal {
    Principal::new("maker").unwrap()
}

fn thread() -> ThreadRef {
    ThreadRef::new("local:1").unwrap()
}

fn key() -> Idempotency {
    Idempotency::new("build").unwrap()
}

fn publication(kind: MessageKind, retry: Retry) -> Envelope {
    let target = Destination::Thread {
        thread: thread(),
        reply: Some(3),
        to: None,
    };
    let body = MessageBody::new("private request").unwrap();
    let message = Message::new(target, kind, body).unwrap();
    Write::Message(message).prepare(caller(), retry).unwrap()
}

fn post() -> Envelope {
    publication(
        MessageKind::Post {
            nice: Nice::default(),
            decision: false,
        },
        Retry::Request([0x22; 16]),
    )
}

fn done() -> Value {
    json!({"schema":"polis.local.v2","priority":0,
        "ok":{"done":{"thread":"local:1","entry":4,"state":"note","kairos":0}}})
}

fn answer(request: &Envelope, value: &Value) -> Result<Reply, ProtocolError> {
    Reply::decode(request, &canonical(value.clone()))
}

#[test]
fn a_duplicate_must_name_the_original_request_and_an_exact_priority() {
    let ask = post();
    let mut replay = done();
    assert!(matches!(answer(&ask, &replay), Ok(Reply::Done(_))));
    replay["replayed"] = "22".repeat(16).into();
    assert!(answer(&ask, &replay).is_err());
    replay["ok"]["done"]["duplicate"] = true.into();
    replay["ok"]["done"]["state"] = "closed".into();
    let Reply::Done(receipt) = answer(&ask, &replay).unwrap() else {
        panic!("missing receipt")
    };
    assert!(receipt.duplicate);
    assert_eq!(receipt.at.thread, thread());
    assert_eq!(receipt.at.entry, 4);
    replay["replayed"] = "33".repeat(16).into();
    assert!(answer(&ask, &replay).is_err());
    for (field, value) in [
        ("entry", json!(2)),
        ("entry", json!(3)),
        ("thread", json!("local:2")),
        ("thread", json!(1)),
        ("state", json!("closed")),
        ("duplicate", json!(true)),
        ("reused", json!(true)),
        ("missed", json!(["maker"])),
        ("kairos", json!(32)),
        ("kairos", json!(2)),
        ("faults", json!([0])),
        ("extra", json!(false)),
    ] {
        let mut invalid = done();
        invalid["ok"]["done"][field] = value;
        assert!(answer(&ask, &invalid).is_err(), "{field}");
    }
    let mut wrong = done();
    wrong["priority"] = (-1).into();
    assert!(answer(&ask, &wrong).is_err());
}

#[test]
fn a_secondary_failure_does_not_erase_a_confirmed_publication_or_leak_text() {
    let mut committed = done();
    committed["ok"]["done"]["faults"] = json!(["private text"]);
    committed["ok"]["done"]["kairos"] = 1.into();
    let Reply::Done(receipt) = answer(&post(), &committed).unwrap() else {
        panic!("no receipt")
    };
    assert!(receipt.sealed);
    assert_eq!(receipt.faults(), ["private text"]);
    assert!(!format!("{receipt:?}").contains("private"));
}

#[test]
fn semantic_acks_and_exact_clear_targets_cannot_alias_each_other() {
    let mut ack = done();
    ack["priority"] = "ack".into();
    ack["ok"]["done"]["kairos"] = 2.into();
    let request = publication(MessageKind::Ack, Retry::Key(key()));
    let beat = publication(MessageKind::Heartbeat, Retry::Key(key()));
    assert!(answer(&request, &ack).is_ok());
    assert!(answer(&beat, &ack).is_err());
    let mut pulse = ack.clone();
    pulse["priority"] = "heartbeat".into();
    pulse["ok"]["done"]["kairos"] = 19.into();
    assert!(answer(&beat, &pulse).is_ok());
    assert!(answer(&request, &pulse).is_err());
    let topic = Topic::new("build").unwrap();
    let find = Query::ResolveClear {
        key: key(),
        topic: topic.clone(),
    }
    .prepare(caller())
    .unwrap();
    let mut found = json!({"schema":SCHEMA,"ok":{"clear_target":{
        "thread":"local:1","topic":"build","source":3
    }}});
    assert_eq!(
        answer(&find, &found),
        Ok(Reply::ClearTarget(Coordinate {
            thread: thread(),
            entry: 3
        }))
    );
    found["ok"]["clear_target"]["topic"] = "other".into();
    assert!(answer(&find, &found).is_err());
    let clear = Write::Clear {
        topic,
        thread: thread(),
        source: NonZeroU64::new(3).unwrap(),
    };
    let clear = clear.prepare(caller(), Retry::Key(key())).unwrap();
    assert!(answer(&clear, &ack).is_err());
    ack["ok"]["done"]["state"] = "closed".into();
    assert!(answer(&clear, &ack).is_ok());
    ack["ok"]["done"]["entry"] = 3.into();
    assert!(answer(&clear, &ack).is_err());
}

#[test]
fn refusals_preserve_unknown_codes_and_keep_diagnostics_out_of_debug() {
    let value = json!({"schema":SCHEMA,"error":{
        "code":"future_policy","text":"private\nline","state":"note",
        "first":{"thread":"local:7","entry":12}
    }});
    let Reply::Refused(refused) = answer(&post(), &value).unwrap() else {
        panic!("no refusal")
    };
    assert_eq!(refused.code(), "future_policy");
    assert_eq!(refused.text(), "private\nline");
    assert_eq!(refused.first().unwrap().entry, 12);
    assert_eq!(refused.state().unwrap().encode(), br#""note""#);
    assert_eq!(refused.encode(), canonical(value));
    assert!(!format!("{refused:?}").contains("private"));
    for (code, text) in [("", "x"), ("bad code", "x"), ("busy", "")] {
        assert!(Refusal::new(code, text).is_err());
    }
    assert!(Refusal::new("busy", &"x".repeat(16385)).is_err());
}

#[test]
fn malformed_frames_never_become_positive_or_negative_answers() {
    let request = post();
    for bytes in [
        br#"{"error":{"code":"refused","text":"x"},"ok":{},"schema":"polis.local.v2"}"#.as_slice(),
        br#"{"error":{"code":"busy","code":"open","text":"x"},"schema":"polis.local.v2"}"#,
        br#"{"error":{"code":"busy","text":"x"},"schema":"polis.local.v1"}"#,
        br#"{"error":{"code":"busy","text":"x"},"priority":0,"schema":"polis.local.v2"}"#,
        br#"{"ok":{"done":{},"read":{}},"schema":"polis.local.v2"}"#,
        br#"{"ok":{"read":{}},"schema":"polis.local.v2"}"#,
        br#"{"error":{},"schema":"polis.local.v2"}"#,
    ] {
        assert!(Reply::decode(&request, bytes).is_err());
    }
    let wire = canonical(done());
    for end in 0..wire.len() {
        assert!(Reply::decode(&request, &wire[..end]).is_err());
    }
}

#[test]
fn inspect_and_extension_results_match_the_original_query() {
    let inspect = Query::Inspect {
        thread: thread(),
        origin: Origin::Beginning,
        tail: None,
        seals: true,
    }
    .prepare(caller())
    .unwrap();
    let mut page = json!({"schema":SCHEMA,"ok":{"show":{"head":{"thread":"local:1"}}}});
    assert!(matches!(answer(&inspect, &page), Ok(Reply::Data(_))));
    page["ok"]["show"]["head"]["thread"] = "local:2".into();
    assert!(answer(&inspect, &page).is_err());
    let slot = Extension::new(Capability::new("app.example").unwrap(), Effect::Read).unwrap();
    let extension =
        Envelope::new(caller(), Verb::Extension(slot), None, Payload::default()).unwrap();
    assert!(answer(&extension, &page).is_err());
    let response = json!({"schema":SCHEMA,"ok":{"app.example":{"body":"private"}}});
    let Reply::Data(data) = answer(&extension, &response).unwrap() else {
        panic!("missing data")
    };
    assert!(!format!("{data:?}").contains("private"));
    assert_eq!(data.encode(), br#"{"body":"private"}"#);
    assert!(answer(&inspect, &response).is_err());

    // Distinct-verb extension (e.g. verb "status" -> capability "polis.docket.status")
    // correlates its reply under the wire verb key, never the capability name.
    let status_slot = Extension::for_verb(
        "status",
        Capability::new("polis.docket.status").unwrap(),
        Effect::Read,
    )
    .unwrap();
    let status_req = Envelope::new(
        caller(),
        Verb::Extension(status_slot),
        None,
        Payload::default(),
    )
    .unwrap();
    let status_ok = json!({"schema":SCHEMA,"ok":{"status":{"threads":[]}}});
    let Reply::Data(status_body) = answer(&status_req, &status_ok).unwrap() else {
        panic!("missing status data")
    };
    assert_eq!(status_body.encode(), br#"{"threads":[]}"#);
    let wrong_key = json!({"schema":SCHEMA,"ok":{"polis.docket.status":{"threads":[]}}});
    assert_eq!(answer(&status_req, &wrong_key), Err(ProtocolError::Answer));

    // Core response-only keys cannot be registered as distinct extension verbs.
    for reserved in ["show", "event", "clear_target", "done"] {
        assert_eq!(
            Extension::for_verb(
                reserved,
                Capability::new("app.custom").unwrap(),
                Effect::Read,
            ),
            Err(ProtocolError::Operation),
            "{reserved}"
        );
    }
}

#[test]
fn inbox_delivery_and_pagination_invariants_are_enforced() {
    let peek = Query::Inbox(Inbox::default()).prepare(caller()).unwrap();
    assert!(
        answer(
            &peek,
            &json!({"schema":SCHEMA,"ok":{"inbox":{"wake":false,"list":1,"cursor":"local:4","items":[]}}})
        )
        .is_ok()
    );
    assert!(
        answer(
            &peek,
            &json!({"schema":SCHEMA,"ok":{"inbox":{"wake":true,"list":1,"items":[{}],"more":1,"through":"local:4"}}})
        )
        .is_ok()
    );
    for bad in [
        json!({"schema":SCHEMA,"ok":{"inbox":{}}}),
        json!({"schema":SCHEMA,"ok":{"inbox":{"wake":"no","list":1,"cursor":"local:4"}}}),
        json!({"schema":SCHEMA,"ok":{"inbox":{"wake":false,"items":[]}}}),
        json!({"schema":SCHEMA,"ok":{"inbox":{"wake":false,"list":"1","cursor":"local:4"}}}),
        json!({"schema":SCHEMA,"ok":{"inbox":{"wake":false,"list":1,"items":[]}}}),
        json!({"schema":SCHEMA,"ok":{"inbox":{"wake":false,"list":1,"cursor":"local:4","inbox":7}}}),
        json!({"schema":SCHEMA,"ok":{"inbox":{"wake":false,"list":1,"cursor":"local:4","notices":[]}}}),
        json!({"schema":SCHEMA,"ok":{"inbox":{"wake":false,"list":1,"cursor":"local:4","more_notices":1}}}),
        json!({"schema":SCHEMA,"ok":{"inbox":{"wake":false,"list":1,"more":1,"cursor":"local:4","items":[{}]}}}),
        json!({"schema":SCHEMA,"ok":{"inbox":{"wake":false,"list":1,"more":1,"through":"local:4","cursor":"local:5","items":[{}]}}}),
        json!({"schema":SCHEMA,"ok":{"inbox":{"wake":false,"list":1,"more":1,"items":[{}]}}}),
        json!({"schema":SCHEMA,"ok":{"inbox":{"wake":false,"list":1,"more":1,"through":"local:4","items":[]}}}),
        json!({"schema":SCHEMA,"ok":{"inbox":{"wake":false,"list":1,"more":0,"through":"local:4","items":[{}]}}}),
        json!({"schema":SCHEMA,"ok":{"inbox":{"wake":false,"list":1,"through":"local:4"}}}),
        json!({"schema":SCHEMA,"ok":{"inbox":{"wake":false,"list":1,"cursor":"bad cursor"}}}),
    ] {
        assert_eq!(answer(&peek, &bad), Err(ProtocolError::Answer), "{bad}");
    }

    // Active delivery permits nonempty alert notices only with wake=true, never receipt or more_notices.
    let active = Query::Inbox(Inbox {
        delivery: Delivery::Active,
        ..Inbox::default()
    })
    .prepare(caller())
    .unwrap();
    assert!(
        answer(
            &active,
            &json!({"schema":SCHEMA,"ok":{"inbox":{"wake":true,"list":2,"cursor":"local:5","notices":[{"topic":"fleet"}]}}})
        )
        .is_ok()
    );
    assert!(
        answer(
            &active,
            &json!({"schema":SCHEMA,"ok":{"inbox":{"wake":false,"list":2,"cursor":"local:5"}}})
        )
        .is_ok()
    );
    for bad in [
        json!({"schema":SCHEMA,"ok":{"inbox":{"wake":true,"list":2,"cursor":"local:5","inbox":9}}}),
        json!({"schema":SCHEMA,"ok":{"inbox":{"wake":false,"list":2,"cursor":"local:5","notices":[{"topic":"fleet"}]}}}),
        json!({"schema":SCHEMA,"ok":{"inbox":{"wake":true,"list":2,"cursor":"local:5","notices":[]}}}),
        json!({"schema":SCHEMA,"ok":{"inbox":{"wake":true,"list":2,"cursor":"local:5","notices":[{"topic":"fleet"}],"more_notices":1}}}),
    ] {
        assert_eq!(answer(&active, &bad), Err(ProtocolError::Answer), "{bad}");
    }

    // Pending delivery permits nonempty alert notices with wake=true and a receipt when requested.
    let pending = Query::Inbox(Inbox {
        delivery: Delivery::Pending { receipt: true },
        ..Inbox::default()
    })
    .prepare(caller())
    .unwrap();
    assert!(
        answer(
            &pending,
            &json!({"schema":SCHEMA,"ok":{"inbox":{"wake":true,"list":3,"cursor":"local:6","inbox":9,"notices":[{"topic":"fleet"}]}}})
        )
        .is_ok()
    );
    for bad in [
        json!({"schema":SCHEMA,"ok":{"inbox":{"wake":true,"list":3,"cursor":"local:6","inbox":"9"}}}),
        json!({"schema":SCHEMA,"ok":{"inbox":{"wake":false,"list":3,"cursor":"local:6","inbox":9,"notices":[{"topic":"fleet"}]}}}),
        json!({"schema":SCHEMA,"ok":{"inbox":{"wake":true,"list":3,"cursor":"local:6","inbox":9,"notices":[],"more_notices":1}}}),
    ] {
        assert_eq!(answer(&pending, &bad), Err(ProtocolError::Answer), "{bad}");
    }

    // Ordinary inbox previews enforce the 8-row limit and full page on more_notices.
    let with_notices = Query::Inbox(Inbox {
        delivery: Delivery::Mail {
            all: false,
            notices: true,
            seals: false,
            receipt: true,
        },
        ..Inbox::default()
    })
    .prepare(caller())
    .unwrap();
    let eight: Vec<Value> = (0..8).map(|_| json!({})).collect();
    let nine: Vec<Value> = (0..9).map(|_| json!({})).collect();
    assert!(
        answer(
            &with_notices,
            &json!({"schema":SCHEMA,"ok":{"inbox":{"wake":false,"list":4,"cursor":"local:7","inbox":1,"notices":[]}}})
        )
        .is_ok()
    );
    assert!(
        answer(
            &with_notices,
            &json!({"schema":SCHEMA,"ok":{"inbox":{"wake":false,"list":4,"cursor":"local:7","inbox":1,"notices":eight,"more_notices":2}}})
        )
        .is_ok()
    );
    for bad in [
        json!({"schema":SCHEMA,"ok":{"inbox":{"wake":false,"list":4,"cursor":"local:7"}}}),
        json!({"schema":SCHEMA,"ok":{"inbox":{"wake":false,"list":4,"cursor":"local:7","notices":[],"more_notices":1}}}),
        json!({"schema":SCHEMA,"ok":{"inbox":{"wake":false,"list":4,"cursor":"local:7","notices":[{}],"more_notices":1}}}),
        json!({"schema":SCHEMA,"ok":{"inbox":{"wake":false,"list":4,"cursor":"local:7","notices":nine}}}),
    ] {
        assert_eq!(
            answer(&with_notices, &bad),
            Err(ProtocolError::Answer),
            "{bad}"
        );
    }

    // Continued inbox allows unchanged cursor only on genuinely empty polls, and enforces 1024 items / 4096 alerts.
    let continued = Query::Inbox(Inbox {
        origin: Origin::Continue(Cursor::new("local:10").unwrap()),
        delivery: Delivery::Active,
        ..Inbox::default()
    })
    .prepare(caller())
    .unwrap();
    assert!(
        answer(
            &continued,
            &json!({"schema":SCHEMA,"ok":{"inbox":{"wake":false,"list":5,"cursor":"local:10"}}})
        )
        .is_ok()
    );
    for bad in [
        json!({"schema":SCHEMA,"ok":{"inbox":{"wake":false,"list":5,"cursor":"local:10","items":[{}]}}}),
        json!({"schema":SCHEMA,"ok":{"inbox":{"wake":false,"list":5,"cursor":"local:10","background":{"other":1}}}}),
        json!({"schema":SCHEMA,"ok":{"inbox":{"wake":true,"list":5,"cursor":"local:10","notices":[{"topic":"fleet"}]}}}),
    ] {
        assert_eq!(
            answer(&continued, &bad),
            Err(ProtocolError::Answer),
            "{bad}"
        );
    }
    let max_items: Vec<Value> = (0..1024).map(|_| json!({})).collect();
    let over_items: Vec<Value> = (0..1025).map(|_| json!({})).collect();
    assert!(
        answer(
            &peek,
            &json!({"schema":SCHEMA,"ok":{"inbox":{"wake":false,"list":1,"cursor":"local:20","items":max_items}}})
        )
        .is_ok()
    );
    assert_eq!(
        answer(
            &peek,
            &json!({"schema":SCHEMA,"ok":{"inbox":{"wake":false,"list":1,"cursor":"local:20","items":over_items}}})
        ),
        Err(ProtocolError::Answer)
    );
    let max_alerts: Vec<Value> = (0..4096).map(|_| json!({})).collect();
    let over_alerts: Vec<Value> = (0..4097).map(|_| json!({})).collect();
    assert!(
        answer(
            &active,
            &json!({"schema":SCHEMA,"ok":{"inbox":{"wake":true,"list":2,"cursor":"local:20","notices":max_alerts}}})
        )
        .is_ok()
    );
    assert_eq!(
        answer(
            &active,
            &json!({"schema":SCHEMA,"ok":{"inbox":{"wake":true,"list":2,"cursor":"local:20","notices":over_alerts}}})
        ),
        Err(ProtocolError::Answer)
    );

    // Dense realistic inbox (300 items x 64 six-field word records, >131k structural elements)
    // stays well below 4 MiB and decodes cleanly, while exceeding MAX_ANSWER_ITEMS still fails Limit.
    let word = json!({"author":"maker","body":"ok","entry":1,"kairos":0,"priority":0,"time":1});
    let words: Vec<Value> = (0..64).map(|_| word.clone()).collect();
    let item = json!({"kind":"post","thread":"local:1","words":words});
    let dense_items: Vec<Value> = (0..300).map(|_| item.clone()).collect();
    let dense_bytes = canonical(json!({
        "schema": SCHEMA,
        "ok": {"inbox": {"wake": true, "list": 1, "cursor": "local:999", "items": dense_items}}
    }));
    assert!(dense_bytes.len() < crate::wire::MAX_ANSWER_BYTES);
    assert!(matches!(
        Reply::decode(&peek, &dense_bytes),
        Ok(Reply::Data(_))
    ));

    let too_many_elements: Vec<u8> = {
        let mut raw = br#"{"ok":{"inbox":{"cursor":"local:1","items":["#.to_vec();
        for i in 0..=crate::wire::envelope::MAX_ANSWER_ITEMS {
            if i > 0 {
                raw.push(b',');
            }
            raw.push(b'0');
        }
        raw.extend_from_slice(br#"],"list":1,"wake":false}},"schema":"polis.local.v2"}"#);
        raw
    };
    assert!(too_many_elements.len() < crate::wire::MAX_ANSWER_BYTES);
    assert_eq!(
        Reply::decode(&peek, &too_many_elements),
        Err(ProtocolError::Limit)
    );

    // Announcement publication, keyed announcement duplicate, and new-note reuse correlation.
    let announce = Write::Announce(Announcement {
        topic: Topic::new("fleet").unwrap(),
        nice: Nice::try_from(-5).unwrap(),
        for_seconds: None,
        audience: Audience::All,
        body: MessageBody::new("hold").unwrap(),
    })
    .prepare(caller(), Retry::Key(key()))
    .unwrap();
    let ann_ok = json!({"schema":SCHEMA,"priority":-5,"ok":{"done":{"thread":"local:9","entry":10,"state":"note","kairos":6}}});
    assert!(matches!(answer(&announce, &ann_ok), Ok(Reply::Done(_))));
    let ann_dup_closed = json!({"schema":SCHEMA,"priority":-5,"ok":{"done":{"thread":"local:9","entry":10,"state":"closed","duplicate":true,"kairos":6}}});
    assert!(matches!(
        answer(&announce, &ann_dup_closed),
        Ok(Reply::Done(Receipt {
            duplicate: true,
            ..
        }))
    ));
    let ann_fresh_closed = json!({"schema":SCHEMA,"priority":-5,"ok":{"done":{"thread":"local:9","entry":10,"state":"closed","kairos":6}}});
    assert_eq!(
        answer(&announce, &ann_fresh_closed),
        Err(ProtocolError::Answer)
    );

    let reuse_note = Write::Message(
        Message::new(
            Destination::Note {
                to: Principal::new("rival").unwrap(),
                topic: Topic::new("build").unwrap(),
                reuse: true,
            },
            MessageKind::Post {
                nice: Nice::default(),
                decision: false,
            },
            MessageBody::new("ping").unwrap(),
        )
        .unwrap(),
    )
    .prepare(caller(), Retry::Key(key()))
    .unwrap();
    let reused_ok = json!({"schema":SCHEMA,"priority":0,"ok":{"done":{"thread":"local:2","entry":5,"state":"note","reused":true,"kairos":0}}});
    assert!(matches!(
        answer(&reuse_note, &reused_ok),
        Ok(Reply::Done(Receipt { reused: true, .. }))
    ));
}

#[test]
fn inspect_board_resume_and_pre_admission_refusals_enforce_wire_contracts() {
    let inspect = Query::Inspect {
        thread: thread(),
        origin: Origin::Continue(Cursor::new("local:3").unwrap()),
        tail: None,
        seals: true,
    }
    .prepare(caller())
    .unwrap();
    assert!(
        answer(
            &inspect,
            &json!({"schema":SCHEMA,"ok":{"show":{"head":{"thread":"local:1"},"posts":[{}],"more":2,"next":"local:5"}}})
        )
        .is_ok()
    );
    for bad in [
        json!({"schema":SCHEMA,"ok":{"show":{"head":{"thread":"local:1"},"more":2,"next":"local:5"}}}),
        json!({"schema":SCHEMA,"ok":{"show":{"head":{"thread":"local:1"},"posts":[],"more":2,"next":"local:5"}}}),
        json!({"schema":SCHEMA,"ok":{"show":{"head":{"thread":"local:1"},"posts":[{}],"more":2,"next":"local:3"}}}),
        json!({"schema":SCHEMA,"ok":{"show":{"head":{"thread":"local:1"},"posts":[{}],"more":2}}}),
        json!({"schema":SCHEMA,"ok":{"show":{"head":{"thread":"local:1"},"posts":[{}],"next":"local:5"}}}),
        json!({"schema":SCHEMA,"ok":{"show":{"head":{"thread":"local:1"},"posts":[{}],"more":0,"next":"local:5"}}}),
        json!({"schema":SCHEMA,"ok":{"show":{"head":{"thread":"local:1"},"posts":[{}],"more":2,"next":"bad cursor"}}}),
    ] {
        assert_eq!(answer(&inspect, &bad), Err(ProtocolError::Answer), "{bad}");
    }

    let tailed = Query::Inspect {
        thread: thread(),
        origin: Origin::Beginning,
        tail: Some(2),
        seals: false,
    }
    .prepare(caller())
    .unwrap();
    assert!(
        answer(
            &tailed,
            &json!({"schema":SCHEMA,"ok":{"show":{"head":{"thread":"local:1"},"posts":[{}],"more":1,"next":"local:5"}}})
        )
        .is_ok()
    );
    assert_eq!(
        answer(
            &tailed,
            &json!({"schema":SCHEMA,"ok":{"show":{"head":{"thread":"local:1"},"posts":[{},{}],"more":1,"next":"local:5"}}})
        ),
        Err(ProtocolError::Answer)
    );
    assert_eq!(
        answer(
            &tailed,
            &json!({"schema":SCHEMA,"ok":{"show":{"head":{"thread":"local:1"},"posts":[{},{},{}]}}})
        ),
        Err(ProtocolError::Answer)
    );
    let max_posts: Vec<Value> = (0..64).map(|_| json!({})).collect();
    let over_posts: Vec<Value> = (0..65).map(|_| json!({})).collect();
    assert!(
        answer(
            &inspect,
            &json!({"schema":SCHEMA,"ok":{"show":{"head":{"thread":"local:1"},"posts":max_posts}}})
        )
        .is_ok()
    );
    assert_eq!(
        answer(
            &inspect,
            &json!({"schema":SCHEMA,"ok":{"show":{"head":{"thread":"local:1"},"posts":over_posts}}})
        ),
        Err(ProtocolError::Answer)
    );

    // Board requires time, accepts omitted notices for empty boards, and enforces 64-row limit + progressing next.
    let board = Query::Board {
        topic: None,
        expired: false,
        seals: false,
        before: Some(Cursor::new("local:100").unwrap()),
    }
    .prepare(caller())
    .unwrap();
    let full_board: Vec<Value> = (0..64).map(|_| json!({})).collect();
    let over_board: Vec<Value> = (0..65).map(|_| json!({})).collect();
    assert!(
        answer(
            &board,
            &json!({"schema":SCHEMA,"ok":{"board":{"time":1700000000}}})
        )
        .is_ok()
    );
    assert!(
        answer(
            &board,
            &json!({"schema":SCHEMA,"ok":{"board":{"time":1700000000,"notices":full_board,"more":1,"next":"local:36"}}})
        )
        .is_ok()
    );
    for bad in [
        json!({"schema":SCHEMA,"ok":{"board":{}}}),
        json!({"schema":SCHEMA,"ok":{"board":{"notices":[]}}}),
        json!({"schema":SCHEMA,"ok":{"board":{"time":"now"}}}),
        json!({"schema":SCHEMA,"ok":{"board":{"time":1700000000,"notices":"bad"}}}),
        json!({"schema":SCHEMA,"ok":{"board":{"time":1700000000,"notices":[{}],"more":1,"next":"local:3"}}}),
        json!({"schema":SCHEMA,"ok":{"board":{"time":1700000000,"notices":full_board,"more":1}}}),
        json!({"schema":SCHEMA,"ok":{"board":{"time":1700000000,"notices":full_board,"next":"local:36"}}}),
        json!({"schema":SCHEMA,"ok":{"board":{"time":1700000000,"notices":full_board,"more":1,"next":"local:100"}}}),
        json!({"schema":SCHEMA,"ok":{"board":{"time":1700000000,"more":1,"next":"local:3"}}}),
        json!({"schema":SCHEMA,"ok":{"board":{"time":1700000000,"notices":over_board}}}),
    ] {
        assert_eq!(answer(&board, &bad), Err(ProtocolError::Answer), "{bad}");
    }

    // Resume enforces max_bytes on the complete reply packet.
    let resume = Query::Resume {
        thread: None,
        since: None,
        at: None,
        max_bytes: 256,
    }
    .prepare(caller())
    .unwrap();
    let overhead = canonical(json!({"schema":SCHEMA,"ok":{"resume":{"body":""}}})).len();
    let exact =
        canonical(json!({"schema":SCHEMA,"ok":{"resume":{"body":"a".repeat(256 - overhead)}}}));
    assert_eq!(exact.len(), 256);
    assert!(matches!(Reply::decode(&resume, &exact), Ok(Reply::Data(_))));
    let over =
        canonical(json!({"schema":SCHEMA,"ok":{"resume":{"body":"a".repeat(257 - overhead)}}}));
    assert_eq!(over.len(), 257);
    assert_eq!(Reply::decode(&resume, &over), Err(ProtocolError::Limit));

    // Independently authored fixtures for the four exact v1 pre-admission endpoint refusals.
    for (frame, expected_text) in [
        (
            br#"{"error":{"code":"busy","text":"the daemon has too much to do; try again"},"schema":"polis.local.v1"}"#.as_slice(),
            "the daemon has too much to do; try again",
        ),
        (
            br#"{"error":{"code":"busy","text":"the daemon is stopping; start it again"},"schema":"polis.local.v1"}"#,
            "the daemon is stopping; start it again",
        ),
        (
            br#"{"error":{"code":"busy","text":"the request did not arrive in time; try again"},"schema":"polis.local.v1"}"#,
            "the request did not arrive in time; try again",
        ),
        (
            br#"{"error":{"code":"busy","text":"this reached the daemon of another state directory, which did nothing; try again"},"schema":"polis.local.v1"}"#,
            "this reached the daemon of another state directory, which did nothing; try again",
        ),
    ] {
        let Reply::Refused(refused) = Reply::decode(&inspect, frame).unwrap() else {
            panic!("expected pre-admission refusal")
        };
        assert_eq!(refused.code(), "busy");
        assert_eq!(refused.text(), expected_text);
    }
    for non_early in [
        br#"{"error":{"code":"busy","text":"the daemon has too much to do; try again"}}"#.as_slice(),
        br#"{"error":{"code":"busy","text":"the daemon is stopping; start it again"}}"#,
        br#"{"error":{"code":"busy","text":"the daemon has too much to do"},"schema":"polis.local.v1"}"#,
        br#"{"error":{"code":"open","text":"it was not finished in time, so an act may count or not"},"schema":"polis.local.v1"}"#,
        br#"{"error":{"code":"busy","text":"the daemon is stopping; start it again","extra":1},"schema":"polis.local.v1"}"#,
        br#"{"ok":{"status":{}},"schema":"polis.local.v1"}"#,
    ] {
        assert!(Reply::decode(&inspect, non_early).is_err());
    }
}

#[test]
fn reply_field_errors_report_answer_and_replayed_is_restricted_to_receipts() {
    let ask = post();
    for bad in [
        json!({"ok":{"done":{"thread":"local:1","entry":4,"state":"note","kairos":0}},"priority":0}),
        json!({"schema":SCHEMA}),
        json!({"schema":SCHEMA,"ok":{}}),
        json!({"schema":SCHEMA,"ok":{"done":{"thread":"local:1","entry":4,"kairos":0}},"priority":0}),
        json!({"schema":SCHEMA,"ok":{"done":{"thread":"local:1","entry":"4","state":"note","kairos":0}},"priority":0}),
        json!({"schema":SCHEMA,"ok":{"done":{"thread":"local:1","entry":4,"state":"note","kairos":0,"duplicate":"yes"}},"priority":0}),
        json!({"schema":SCHEMA,"ok":{"done":{"thread":"local:1","entry":4,"state":"note","kairos":0,"extra":1}},"priority":0}),
        json!({"schema":SCHEMA,"ok":{"done":{"thread":"local:1","entry":4,"state":"note","kairos":0}}}),
        json!({"schema":SCHEMA,"error":{"text":"missing code"}}),
        json!({"schema":SCHEMA,"error":{"code":"busy"}}),
        json!({"schema":SCHEMA,"error":{"code":"busy","text":"x","extra":1}}),
        json!({"schema":SCHEMA,"error":{"code":"busy","text":"x","first":{"thread":"local:1"}}}),
    ] {
        assert_eq!(answer(&ask, &bad), Err(ProtocolError::Answer), "{bad}");
    }

    // Explicit false in receipt duplicate/reused remains accepted.
    let mut explicit_false = done();
    explicit_false["ok"]["done"]["duplicate"] = false.into();
    explicit_false["ok"]["done"]["reused"] = false.into();
    let Reply::Done(receipt) = answer(&ask, &explicit_false).unwrap() else {
        panic!("expected receipt")
    };
    assert!(!receipt.duplicate && !receipt.reused);

    // Verb::Read and write Verb::Extension reject top-level replayed with Answer.
    let id = Retry::Request([0x44; 16]);
    let read_req = Write::Read { inbox: 7 }
        .prepare(caller(), id.clone())
        .unwrap();
    assert_eq!(
        answer(&read_req, &json!({"schema":SCHEMA,"ok":{"read":{}}})),
        Ok(Reply::Read)
    );
    assert_eq!(
        answer(
            &read_req,
            &json!({"schema":SCHEMA,"ok":{"read":{}},"replayed":"44".repeat(16)})
        ),
        Err(ProtocolError::Answer)
    );

    let slot = Extension::new(Capability::new("app.write").unwrap(), Effect::Write).unwrap();
    let ext_req = Envelope::new(
        caller(),
        Verb::Extension(slot),
        Some(id),
        Payload::default(),
    )
    .unwrap();
    assert!(answer(&ext_req, &json!({"schema":SCHEMA,"ok":{"app.write":{}}})).is_ok());
    assert_eq!(
        answer(
            &ext_req,
            &json!({"schema":SCHEMA,"ok":{"app.write":{}},"replayed":"44".repeat(16)})
        ),
        Err(ProtocolError::Answer)
    );
}

proptest! {
    #[test]
    fn wire_priority_and_evidence_are_independent(
        value in -20i8..=19,
        decision in any::<bool>(),
        sealed in any::<bool>(),
    ){
        let decision=decision && value<=0;
        let nice=Nice::try_from(value).unwrap();
        let request=publication(MessageKind::Post{nice,decision},Retry::Key(key()));
        let mut page=done();
        page["priority"]=value.into();
        let mut bits=match value {..=-1=>6,0=>0,_=>4};
        if decision {bits|=8;}
        if sealed {bits|=1;}
        page["ok"]["done"]["kairos"]=bits.into();
        let Reply::Done(receipt)=answer(&request,&page).unwrap() else {
            return Err(TestCaseError::fail("missing receipt"));
        };
        prop_assert_eq!(receipt.sealed,sealed);
        page["ok"]["done"]["kairos"]=(bits^8).into();
        prop_assert!(answer(&request,&page).is_err());
        page["ok"]["done"]["kairos"]=bits.into();
        page["priority"]=(if value==19 {18} else {value+1}).into();
        prop_assert!(answer(&request,&page).is_err());
    }
}
