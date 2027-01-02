use super::*;
use alloc::{format, string::ToString, vec};
use proptest::prelude::*;

const POST: &[u8] = br#"{"as":"maker","effect":"write","key":"build-42","payload":{"body":"Ready?","nice":-3,"to":["rival"],"topic":"build"},"requires":["core.priority"],"schema":"polis.local.v2","verb":"post"}"#;

fn caller() -> Principal {
    Principal::new("maker").unwrap()
}

fn content(value: Value) -> Payload {
    Payload::parse(&canonical(value)).unwrap()
}

fn keyed() -> Retry {
    Retry::Key(Idempotency::new("build-42").unwrap())
}

#[test]
fn the_rfc_request_has_one_spelling_and_no_ambient_proof() {
    let post = Envelope::new(
        caller(),
        Verb::Post,
        Some(keyed()),
        content(json!({"nice":-3,"to":["rival"],"body":"Ready?","topic":"build"})),
    )
    .unwrap();
    assert_eq!(post.encode(), POST);
    assert_eq!(Envelope::decode(POST, &[]).unwrap(), post);
    assert_eq!(post.caller(), &caller());
    assert_eq!(post.identity(), Some(&keyed()));
    for private in ["Ready?", "build", "maker", "rival"] {
        assert!(!format!("{post:?}").contains(private));
    }
    let base: Value = serde_json::from_slice(POST).unwrap();
    for (field, value) in [
        ("as", json!("Bad")),
        ("effect", json!("read")),
        ("verb", json!("other")),
        ("schema", json!("polis.local.v1")),
        ("schema", json!("polis.local.v3")),
        ("requires", json!(["core.priority", "core.priority"])),
        ("requires", json!([])),
        ("key", json!("")),
        ("request", json!("33".repeat(16))),
        ("proof", json!("opaque-proof")),
        ("payload", Value::Null),
    ] {
        let mut forged = base.clone();
        forged[field] = value;
        assert!(
            Envelope::decode(&canonical(forged), &[]).is_err(),
            "{field}"
        );
    }
    for field in [
        "as", "effect", "verb", "schema", "requires", "key", "payload",
    ] {
        let mut bad = base.clone();
        bad.as_object_mut().unwrap().remove(field);
        assert!(Envelope::decode(&canonical(bad), &[]).is_err(), "{field}");
    }
}

#[test]
fn every_effect_has_an_unambiguous_identity_rule() {
    let table: [(Verb, &str, &[&str], Option<Retry>); 12] = [
        (Verb::Capabilities, "read", &[], None),
        (Verb::Post, "write", &["core.priority"], Some(keyed())),
        (Verb::Ack, "write", &["core.priority"], Some(keyed())),
        (Verb::Announce, "write", &["core.announce"], Some(keyed())),
        (Verb::Clear, "write", &["core.announce"], Some(keyed())),
        (Verb::ResolveClear, "read", &["core.announce"], None),
        (Verb::Board, "read", &["core.announce.read"], None),
        (Verb::Inbox, "read", &["core.priority.read"], None),
        (
            Verb::Read,
            "write",
            &["core.inbox.mark"],
            Some(Retry::Request([1; 16])),
        ),
        (Verb::Watch, "stream", &["core.watch"], None),
        (Verb::Resume, "read", &["core.resume"], None),
        (Verb::Inspect, "read", &["core.priority.read"], None),
    ];
    for (verb, expected_effect, expected_requires, identity) in table {
        assert_eq!(verb.effect().as_str(), expected_effect);
        let valid =
            Envelope::new(caller(), verb.clone(), identity.clone(), Payload::default()).unwrap();
        let req_names: Vec<&str> = valid
            .required()
            .as_slice()
            .iter()
            .map(Capability::as_str)
            .collect();
        assert_eq!(req_names, expected_requires);
        assert_eq!(Envelope::decode(&valid.encode(), &[]).unwrap(), valid);
        let wrong = if identity.is_some() {
            None
        } else {
            Some(keyed())
        };
        assert_eq!(
            Envelope::new(caller(), verb.clone(), wrong, Payload::default()),
            Err(ProtocolError::Identity)
        );
        for effect in ["read", "write", "stream"] {
            let mut value: Value = serde_json::from_slice(&valid.encode()).unwrap();
            value["effect"] = effect.into();
            assert_eq!(
                Envelope::decode(&canonical(value), &[]).is_ok(),
                effect == expected_effect
            );
        }
    }
    for verb in [Verb::Announce, Verb::Clear] {
        assert_eq!(
            Envelope::new(
                caller(),
                verb,
                Some(Retry::Request([1; 16])),
                Payload::default()
            ),
            Err(ProtocolError::Identity)
        );
    }
    assert_eq!(
        Envelope::new(caller(), Verb::Read, Some(keyed()), Payload::default()),
        Err(ProtocolError::Identity)
    );
    let forged_read = canonical(json!({
        "as": "maker",
        "effect": "write",
        "key": "build-42",
        "payload": {"inbox": 1},
        "requires": ["core.inbox.mark"],
        "schema": SCHEMA,
        "verb": "read",
    }));
    assert_eq!(
        Envelope::decode(&forged_read, &[]),
        Err(ProtocolError::Identity)
    );
    for (verb, name, fields) in [
        (
            Verb::Post,
            "post",
            json!({"body": "hi", "nice": 0, "reuse": true, "to": ["rival"], "topic": "build"}),
        ),
        (
            Verb::Ack,
            "ack",
            json!({"body": "hi", "heartbeat": true, "reuse": true, "to": ["rival"], "topic": "build"}),
        ),
    ] {
        let reuse_payload = content(fields.clone());
        let keyed_reuse =
            Envelope::new(caller(), verb.clone(), Some(keyed()), reuse_payload.clone()).unwrap();
        assert_eq!(
            Envelope::decode(&keyed_reuse.encode(), &[]).unwrap(),
            keyed_reuse
        );
        assert_eq!(
            Envelope::new(
                caller(),
                verb,
                Some(Retry::Request([2; 16])),
                reuse_payload.clone()
            ),
            Err(ProtocolError::Identity)
        );
        let forged_reuse = canonical(json!({
            "as": "maker",
            "effect": "write",
            "payload": fields,
            "request": "02".repeat(16),
            "requires": ["core.priority"],
            "schema": SCHEMA,
            "verb": name,
        }));
        assert_eq!(
            Envelope::decode(&forged_reuse, &[]),
            Err(ProtocolError::Identity)
        );
    }
}

#[test]
fn the_receiver_selects_extension_effects() {
    let name = Capability::new("example.widget").unwrap();
    let read = Extension::new(name.clone(), Effect::Read).unwrap();
    let write = Extension::new(name, Effect::Write).unwrap();
    assert_eq!(read.verb(), "example.widget");
    assert_eq!(read.effect(), Effect::Read);
    assert_eq!(write.effect(), Effect::Write);
    let request = Envelope::new(
        caller(),
        Verb::Extension(read.clone()),
        None,
        content(json!({"n":3})),
    )
    .unwrap();
    let frame = request.encode();
    assert_eq!(Envelope::decode(&frame, &[]), Err(ProtocolError::Operation));
    assert_eq!(
        Envelope::decode(&frame, core::slice::from_ref(&write)),
        Err(ProtocolError::Effect)
    );
    assert_eq!(
        Envelope::decode(&frame, &[write, read.clone()]),
        Err(ProtocolError::Operation)
    );
    assert_eq!(Envelope::decode(&frame, &[read]).unwrap(), request);
    for reserved in ["core.priority", "post", "announce"] {
        assert!(Extension::new(Capability::new(reserved).unwrap(), Effect::Read).is_err());
    }
}

#[test]
fn status_extension_separates_wire_verb_and_extra_capabilities() {
    let docket_status = Capability::new("polis.docket.status").unwrap();
    let announce_read = Capability::new("core.announce.read").unwrap();
    let plain = Extension::for_verb("status", docket_status.clone(), Effect::Read).unwrap();
    let with_notices = plain
        .clone()
        .with_requirement(announce_read.clone())
        .unwrap();
    assert_eq!(plain.verb(), "status");
    assert_eq!(plain.name(), &docket_status);
    assert_eq!(with_notices.verb(), "status");
    assert_eq!(
        with_notices.requires().as_slice(),
        &[announce_read, docket_status.clone()]
    );

    let plain_req = Envelope::new(
        caller(),
        Verb::Extension(plain.clone()),
        None,
        content(json!({})),
    )
    .unwrap();
    let notices_req = Envelope::new(
        caller(),
        Verb::Extension(with_notices.clone()),
        None,
        content(json!({"notices": true})),
    )
    .unwrap();
    assert_eq!(
        plain_req.encode(),
        br#"{"as":"maker","effect":"read","payload":{},"requires":["polis.docket.status"],"schema":"polis.local.v2","verb":"status"}"#
    );
    assert_eq!(
        notices_req.encode(),
        br#"{"as":"maker","effect":"read","payload":{"notices":true},"requires":["core.announce.read","polis.docket.status"],"schema":"polis.local.v2","verb":"status"}"#
    );

    let slots = [plain.clone(), with_notices.clone()];
    assert_eq!(
        Envelope::decode(&plain_req.encode(), &slots).unwrap(),
        plain_req
    );
    assert_eq!(
        Envelope::decode(&notices_req.encode(), &slots).unwrap(),
        notices_req
    );
    assert_eq!(
        Envelope::decode(&notices_req.encode(), core::slice::from_ref(&plain)),
        Err(ProtocolError::Capabilities)
    );
    assert_eq!(
        Envelope::decode(&plain_req.encode(), &[plain.clone(), plain]),
        Err(ProtocolError::Operation)
    );

    let only_status = Capabilities::new([docket_status.clone()]).unwrap();
    assert!(only_status.supports(&plain_req).is_ok());
    assert_eq!(
        only_status.supports(&notices_req),
        Err(ProtocolError::Unsupported)
    );
    let both = Capabilities::new([
        Capability::new("core.announce.read").unwrap(),
        docket_status.clone(),
    ])
    .unwrap();
    assert!(both.supports(&notices_req).is_ok());

    for bad_verb in ["", "post", "inbox", "Bad", ".status", "a..b", "a."] {
        assert!(Extension::for_verb(bad_verb, docket_status.clone(), Effect::Read).is_err());
    }
    assert!(
        Extension::for_verb(
            "status",
            Capability::new("core.priority").unwrap(),
            Effect::Read
        )
        .is_err()
    );
    // Reject non-core extra requirements so primary extension identity stays unique on the wire.
    let alpha =
        Extension::for_verb("sync", Capability::new("alpha.sync").unwrap(), Effect::Read).unwrap();
    assert_eq!(
        alpha.with_requirement(Capability::new("beta.sync").unwrap()),
        Err(ProtocolError::Operation)
    );
}

#[test]
fn discovery_never_upgrades_an_inbox_to_an_unadvertised_profile() {
    let inbox = |fields| Envelope::new(caller(), Verb::Inbox, None, content(fields)).unwrap();
    let urgent = inbox(json!({"delivery":"active","peek":true,"seals":true}));
    let previews = inbox(json!({"notices":true,"peek":true}));
    let basic = inbox(json!({"peek":true}));
    let reply = |names| canonical(json!({"schema":SCHEMA,"ok":{"capabilities":names}}));
    let names = Capabilities::discover(&reply(json!(["core.announce.wait", "core.priority.read"])))
        .unwrap();
    assert!(names.supports(&basic).is_ok());
    assert!(names.supports(&urgent).is_ok());
    assert_eq!(names.supports(&previews), Err(ProtocolError::Unsupported));
    assert_eq!(
        Capabilities::default().supports(&basic),
        Err(ProtocolError::Unsupported)
    );
    for invalid in [
        json!(["c", "a"]),
        json!(["core.priority", "core.priority"]),
        json!(["x..name"]),
        json!([null]),
        json!(["a".repeat(65)]),
        json!(["."]),
        json!(["UPPER"]),
    ] {
        assert!(Capabilities::discover(&reply(invalid)).is_err());
    }
    let names: Vec<_> = (0..65).map(|i| format!("app.slot{i:02}")).collect();
    assert!(Capabilities::discover(&reply(json!(names))).is_err());
    assert!(Capabilities::discover(&reply(json!(&names[..64]))).is_ok());
}

#[test]
fn the_scanner_counts_syntax_and_leaves_escaped_text_alone() {
    let punctuation = "[{,\\\"}]".repeat(35000);
    let raw = canonical(json!({"field":punctuation}));
    assert_eq!(Payload::parse(&raw).unwrap().encode(), raw);
    let deep = format!("{{\"v\":{}0{}}}", "[".repeat(32), "]".repeat(32));
    assert!(matches!(
        Payload::parse(deep.as_bytes()),
        Err(ProtocolError::Limit)
    ));
    let elements = canonical(json!({"v":vec![0; 32768]}));
    assert!(matches!(
        Payload::parse(&elements),
        Err(ProtocolError::Limit)
    ));
    let huge = vec![b' '; MAX_REQUEST_BYTES];
    assert!(matches!(Payload::parse(&huge), Err(ProtocolError::Limit)));
    for invalid in [
        r#"{"x":0,"x":1}"#,
        r#"{"y":2,"x":1}"#,
        r#"{"\u0061":0}"#,
        "[]",
        "{}\n",
        "{}",
        "}}",
    ] {
        if invalid == "{}" {
            assert!(Payload::parse(invalid.as_bytes()).is_ok());
        } else {
            assert!(Payload::parse(invalid.as_bytes()).is_err());
        }
    }
}

#[test]
fn payload_from_value_canonicalizes_nested_keys_and_redacts_debug() {
    let mut inner = serde_json::Map::new();
    inner.insert("z".into(), json!(1));
    inner.insert("a".into(), json!(2));
    let mut outer = serde_json::Map::new();
    outer.insert("nested".into(), Value::Object(inner));
    outer.insert("body".into(), json!("private text"));
    let payload = Payload::from_value(Value::Object(outer)).unwrap();
    assert_eq!(
        payload.encode(),
        br#"{"body":"private text","nested":{"a":2,"z":1}}"#
    );
    assert_eq!(format!("{payload:?}"), "Payload(..)");
    assert!(!format!("{payload:?}").contains("private"));
}

proptest! {
    #[test]
    fn id_bytes_survive_canonical_encoding(id in any::<[u8;16]>(), text in ".{0,96}") {
        let request = Envelope::new(
            caller(), Verb::Post, Some(Retry::Request(id)), content(json!({"body":text})),
        ).unwrap();
        let encoded = request.encode();
        prop_assert_eq!(Envelope::decode(&encoded, &[]).unwrap(), request);
    }

    #[test]
    fn arbitrary_octets_never_disclose_payloads_or_panic(
        bytes in proptest::collection::vec(any::<u8>(), 0..2048)
    ) {
        match Envelope::decode(&bytes, &[]) {
            Ok(message) => prop_assert_eq!(message.encode(), bytes),
            Err(why) => prop_assert!(why.to_string().len() <= 64),
        }
    }
}
