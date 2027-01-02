use super::*;
use crate::wire::Idempotency;
use alloc::{format, vec};
use proptest::prelude::*;

fn caller() -> Principal {
    Principal::new("maker").unwrap()
}

fn key() -> Retry {
    Retry::Key(Idempotency::new("build-42").unwrap())
}

fn thread() -> ThreadRef {
    ThreadRef::new("local:7").unwrap()
}

fn note(reuse: bool) -> Destination {
    Destination::Note {
        to: Principal::new("rival").unwrap(),
        topic: Topic::new("build").unwrap(),
        reuse,
    }
}

fn post(nice: Nice) -> MessageKind {
    MessageKind::Post {
        nice,
        decision: false,
    }
}

fn message(target: Destination, kind: MessageKind) -> Write {
    Write::Message(Message::new(target, kind, MessageBody::new("Ready?").unwrap()).unwrap())
}

fn roundtrip(input: &Write, retry: Retry) -> Envelope {
    let request = input.prepare(caller(), retry.clone()).unwrap();
    let wire = request.encode();
    let decoded = Envelope::decode(&wire, &[]).unwrap();
    let command = Write::decode(&decoded).unwrap();
    assert_eq!(input, &command);
    assert_eq!(decoded.identity(), Some(&retry));
    assert_eq!(command.prepare(caller(), retry).unwrap().encode(), wire);
    request
}

#[test]
fn a_keyed_note_matches_the_local_v2_contract() {
    let new = message(note(false), post(Nice::try_from(-3).unwrap()));
    let request = roundtrip(&new, key());
    assert_eq!(request.encode(),br#"{"as":"maker","effect":"write","key":"build-42","payload":{"body":"Ready?","nice":-3,"to":["rival"],"topic":"build"},"requires":["core.priority"],"schema":"polis.local.v2","verb":"post"}"#);
    let fresh = Retry::Request([19; 16]);
    roundtrip(&new, fresh.clone());
    let reuse = message(note(true), post(Nice::default()));
    assert_eq!(reuse.prepare(caller(), fresh), Err(ProtocolError::Identity));
    roundtrip(&reuse, key());
}

#[test]
fn a_clear_has_one_nonzero_source_and_requires_a_key() {
    let intent = Write::Clear {
        thread: thread(),
        source: NonZeroU64::new(19).unwrap(),
        topic: Topic::new("build").unwrap(),
    };
    let request = roundtrip(&intent, key());
    assert_eq!(request.encode(),br#"{"as":"maker","effect":"write","key":"build-42","payload":{"source":19,"thread":"local:7","topic":"build"},"requires":["core.announce"],"schema":"polis.local.v2","verb":"clear"}"#);
    assert_eq!(
        intent.prepare(caller(), Retry::Request([1; 16])),
        Err(ProtocolError::Identity)
    );
}

#[test]
fn acknowledgement_and_heartbeat_have_no_numeric_priority() {
    let body = MessageBody::new("Done").unwrap();
    assert_eq!(
        Message::new(note(false), MessageKind::Ack, body.clone()),
        Err(Invalid)
    );
    assert_eq!(
        Message::new(
            note(false),
            MessageKind::Post {
                nice: Nice::MAX,
                decision: true
            },
            body
        ),
        Err(Invalid)
    );
    for kind in [MessageKind::Ack, MessageKind::Heartbeat] {
        let intent = message(
            Destination::Thread {
                thread: thread(),
                reply: Some(9),
                to: None,
            },
            kind,
        );
        let request = roundtrip(&intent, Retry::Request([0xff; 16]));
        assert_eq!(request.verb(), &Verb::Ack);
        let doc: Value = serde_json::from_slice(&request.encode()).unwrap();
        assert!(doc["payload"].get("nice").is_none());
        assert_eq!(
            doc["payload"].get("heartbeat").is_some(),
            kind == MessageKind::Heartbeat
        );
    }
}

#[test]
fn untrusted_payloads_cannot_confuse_targets_priorities_or_expiry() {
    for (verb, payload) in [
        (
            Verb::Post,
            json!({"thread":"local:7","topic":"build","body":"a"}),
        ),
        (
            Verb::Post,
            json!({"topic":"build","body":"a","to":["a","b"]}),
        ),
        (
            Verb::Post,
            json!({"topic":"build","body":"a","to":["a"],"reply":0}),
        ),
        (
            Verb::Post,
            json!({"thread":"local:7","to":["b","a"],"body":"a"}),
        ),
        (
            Verb::Post,
            json!({"thread":"local:7","to":["a","a"],"body":"a"}),
        ),
        (Verb::Post, json!({"thread":"local:7","to":[],"body":"a"})),
        (
            Verb::Post,
            json!({"thread":"local:7","to":["a","b","c","d","e","f","g","h","i"],"body":"a"}),
        ),
        (
            Verb::Post,
            json!({"thread":"local:7","body":"a","nice":1,"decision":true}),
        ),
        (
            Verb::Post,
            json!({"thread":"local:7","body":"a","nice":-21}),
        ),
        (Verb::Post, json!({"thread":"local:7","body":"a","nice":20})),
        (
            Verb::Post,
            json!({"thread":"local:7","body":"a","nice":0.1}),
        ),
        (
            Verb::Post,
            json!({"thread":"local:7","body":"a","nice":256}),
        ),
        (
            Verb::Post,
            json!({"thread":"local:7","body":"a","heartbeat":true}),
        ),
        (
            Verb::Post,
            json!({"thread":"local:7","body":"a","notify":["b"]}),
        ),
        (Verb::Ack, json!({"thread":"local:7","body":"a"})),
        (
            Verb::Ack,
            json!({"thread":"local:7","body":"a","reply":7,"nice":0}),
        ),
        (
            Verb::Ack,
            json!({"thread":"local:7","body":"a","heartbeat":true,"decision":false}),
        ),
        (
            Verb::Post,
            json!({"thread":"local:7","body":"a","nice":0,"decision":"no"}),
        ),
        (
            Verb::Post,
            json!({"to":["rival"],"topic":"build","body":"a","nice":0,"reuse":1}),
        ),
        (
            Verb::Ack,
            json!({"thread":"local:7","body":"a","reply":7,"heartbeat":"no"}),
        ),
        (Verb::Announce, json!({"topic":"t","body":"a","nice":0})),
        (
            Verb::Announce,
            json!({"topic":"t","body":"a","audience":"all"}),
        ),
        (
            Verb::Announce,
            json!({"topic":"t","body":"a","audience":[],"nice":0}),
        ),
        (
            Verb::Announce,
            json!({"topic":"t","body":"a","audience":"all","nice":0,"for_seconds":0}),
        ),
        (
            Verb::Announce,
            json!({"topic":"t","body":"a","audience":"all","nice":0,"for_seconds":u64::MAX}),
        ),
        (
            Verb::Clear,
            json!({"topic":"t","thread":"local:7","source":0}),
        ),
        (
            Verb::Clear,
            json!({"topic":"t","thread":"local:7","source":1,"body":"new"}),
        ),
    ] {
        let input = Envelope::new(
            caller(),
            verb,
            Some(key()),
            Payload::from_value(payload).unwrap(),
        )
        .unwrap();
        assert!(Write::decode(&input).is_err(), "{input:?}");
    }
}

#[test]
fn explicit_false_flags_decode_for_v2_interop_and_omit_on_prepare() {
    for (verb, payload, expected) in [
        (
            Verb::Post,
            json!({"thread":"local:7","body":"a","nice":0,"decision":false}),
            Write::Message(
                Message::new(
                    Destination::Thread {
                        thread: ThreadRef::new("local:7").unwrap(),
                        reply: None,
                        to: None,
                    },
                    MessageKind::Post {
                        nice: Nice::default(),
                        decision: false,
                    },
                    MessageBody::new("a").unwrap(),
                )
                .unwrap(),
            ),
        ),
        (
            Verb::Post,
            json!({"to":["rival"],"topic":"build","body":"a","nice":0,"reuse":false}),
            Write::Message(
                Message::new(
                    Destination::Note {
                        to: Principal::new("rival").unwrap(),
                        topic: Topic::new("build").unwrap(),
                        reuse: false,
                    },
                    MessageKind::Post {
                        nice: Nice::default(),
                        decision: false,
                    },
                    MessageBody::new("a").unwrap(),
                )
                .unwrap(),
            ),
        ),
        (
            Verb::Ack,
            json!({"thread":"local:7","body":"a","reply":7,"heartbeat":false}),
            Write::Message(
                Message::new(
                    Destination::Thread {
                        thread: ThreadRef::new("local:7").unwrap(),
                        reply: Some(7),
                        to: None,
                    },
                    MessageKind::Ack,
                    MessageBody::new("a").unwrap(),
                )
                .unwrap(),
            ),
        ),
    ] {
        let input = Envelope::new(
            caller(),
            verb,
            Some(key()),
            Payload::from_value(payload).unwrap(),
        )
        .unwrap();
        let decoded = Write::decode(&input).unwrap();
        assert_eq!(decoded, expected);
        let prepared = decoded.prepare(caller(), key()).unwrap();
        let encoded = prepared.encode();
        let text = core::str::from_utf8(&encoded).unwrap();
        assert!(!text.contains("false"), "{text}");
    }
}

#[test]
fn write_read_receipt_roundtrips_and_rejects_malformed_payloads() {
    let request_id = Retry::Request([0xab; 16]);
    let write = Write::Read { inbox: 42 };
    let envelope = write.prepare(caller(), request_id.clone()).unwrap();
    assert_eq!(Write::decode(&envelope).unwrap(), write);
    assert_eq!(write.prepare(caller(), key()), Err(ProtocolError::Identity));
    for bad in [
        json!({}),
        json!({"inbox": -1}),
        json!({"inbox": "42"}),
        json!({"inbox": 42, "extra": true}),
    ] {
        let input = Envelope::new(
            caller(),
            Verb::Read,
            Some(request_id.clone()),
            Payload::from_value(bad).unwrap(),
        )
        .unwrap();
        assert_eq!(Write::decode(&input), Err(Invalid));
    }
}

#[test]
fn body_validation_preserves_edges_and_redacts_content() {
    for bad in [
        "",
        " \t\n",
        "a\r\n",
        "a\u{7f}",
        "x\u{9f}",
        "\0",
        "x\u{1b}[0m",
    ] {
        assert_eq!(MessageBody::new(bad), Err(Invalid));
    }
    let text = "β".repeat(MessageBody::LIMIT / 2);
    assert_eq!(MessageBody::new(&text).unwrap().as_str(), text);
    assert_eq!(
        MessageBody::new(&format!("{text}x")),
        Err(ProtocolError::Limit)
    );
    let literal = " \twords\npolis-meta\n⎍\n";
    let body = MessageBody::new(literal).unwrap();
    assert_eq!(body.as_str(), literal);
    assert!(!format!("{body:?}").contains("words"));
}

#[test]
fn omitted_post_nice_defaults_to_zero_and_serializes_explicitly() {
    let envelope = Envelope::new(
        caller(),
        Verb::Post,
        Some(key()),
        Payload::from_value(json!({"body":"Ready?","to":["rival"],"topic":"build"})).unwrap(),
    )
    .unwrap();
    let decoded = Write::decode(&envelope).unwrap();
    assert_eq!(decoded, message(note(false), post(Nice::default())));
    let reencoded: Value =
        serde_json::from_slice(&decoded.prepare(caller(), key()).unwrap().encode()).unwrap();
    assert_eq!(reencoded["payload"]["nice"], 0);

    let announce_without_nice = Envelope::new(
        caller(),
        Verb::Announce,
        Some(key()),
        Payload::from_value(json!({"topic":"t","body":"a","audience":"all"})).unwrap(),
    )
    .unwrap();
    assert_eq!(
        Write::decode(&announce_without_nice),
        Err(ProtocolError::Payload)
    );
}

proptest! {
    #[test]
    fn arbitrary_priorities_and_cursors_survive_canonical_roundtrips(
        n in -20i8..=19,
        entry in proptest::option::of(any::<u64>()),
        id in any::<[u8;16]>(),
        seconds in 1u64..=u64::MAX/1_000_000_000,
        all in any::<bool>(),
        text in "[a-zA-Z \\t\\nβ]{1,200}",
    ) {
        let nice = Nice::try_from(n).unwrap();
        let names = Recipients::new(vec![Principal::new("rival").unwrap(),caller()]).unwrap();
        let intent = message(Destination::Thread{
            thread:thread(), reply:entry, to:Some(names.clone())
        },post(nice));
        roundtrip(&intent,Retry::Request(id));
        let item = Announcement{
            topic:Topic::new("build").unwrap(),
            nice,
            for_seconds:NonZeroU64::new(seconds),
            audience:if all {Audience::All} else {Audience::Scoped(names)},
            body:MessageBody::new(&format!("here {text}")).unwrap(),
        };
        roundtrip(&Write::Announce(item),key());
    }

    #[test]
    fn every_accepted_body_roundtrips_without_filtering(text in any::<alloc::string::String>()) {
        if let Ok(body) = MessageBody::new(&text) {
            let message = Message::new(note(false),post(Nice::default()),body).unwrap();
            prop_assert_eq!(message.body().as_str(),text.as_str());
            roundtrip(&Write::Message(message),key());
        }
    }
}
