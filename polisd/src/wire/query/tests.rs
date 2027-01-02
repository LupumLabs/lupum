use super::*;
use crate::wire::{Effect, Retry, Write};
use proptest::prelude::*;

fn caller() -> Principal {
    Principal::new("maker").unwrap()
}

fn cursor() -> Cursor {
    Cursor::new("station:offset-digest").unwrap()
}

fn opaque() -> ThreadRef {
    ThreadRef::new("station:thread-a").unwrap()
}

fn verify(query: &Query) -> Envelope {
    let request = query.prepare(caller()).unwrap();
    assert!(request.identity().is_none());
    let decoded = Envelope::decode(&request.encode(), &[]).unwrap();
    assert_eq!(Query::decode(&decoded).unwrap(), *query);
    assert!(Write::decode(&decoded).is_err());
    decoded
}

#[test]
fn the_default_inbox_is_read_only_and_waiting_has_its_own_capability() {
    let peek = verify(&Query::Inbox(Inbox::default()));
    assert_eq!(peek.encode(),br#"{"as":"maker","effect":"read","payload":{"peek":true},"requires":["core.priority.read"],"schema":"polis.local.v2","verb":"inbox"}"#);
    let alert = verify(&Query::Inbox(Inbox {
        origin: Origin::Start(Cursor::new("local:0").unwrap()),
        view: Some(View::Focus),
        delivery: Delivery::Active,
        ..Inbox::default()
    }));
    assert_eq!(alert.encode(),br#"{"as":"maker","effect":"read","payload":{"delivery":"active","peek":true,"seals":true,"start":"local:0","view":"focus"},"requires":["core.announce.wait","core.priority.read"],"schema":"polis.local.v2","verb":"inbox"}"#);
    let previews = verify(&Query::Inbox(Inbox {
        delivery: Delivery::Mail {
            notices: true,
            all: true,
            seals: true,
            receipt: false,
        },
        ..Inbox::default()
    }));
    let value: Value = serde_json::from_slice(&previews.encode()).unwrap();
    assert_eq!(
        value["requires"],
        json!(["core.announce.read", "core.priority.read"])
    );
}

#[test]
fn a_receipt_is_a_write_never_a_read_query_or_a_permanent_key() {
    let mark = Write::Read { inbox: 0 };
    let request = mark.prepare(caller(), Retry::Request([0x86; 16])).unwrap();
    assert_eq!(request.verb().effect(), Effect::Write);
    let wire = request.encode();
    let decoded = Envelope::decode(&wire, &[]).unwrap();
    assert!(Query::decode(&decoded).is_err());
    assert_eq!(Write::decode(&decoded).unwrap(), mark);
    let key = Retry::Key(Idempotency::new("receipt").unwrap());
    assert_eq!(mark.prepare(caller(), key), Err(ProtocolError::Identity));
}

#[test]
fn finding_a_clear_target_is_separate_from_clearing_it() {
    verify(&Query::Capabilities);
    let topic = Topic::new("build").unwrap();
    verify(&Query::Board {
        topic: Some(topic.clone()),
        expired: true,
        seals: true,
        before: Some(cursor()),
    });
    let check = verify(&Query::ResolveClear {
        topic,
        key: Idempotency::new("stop").unwrap(),
    });
    assert_eq!(check.verb().effect(), Effect::Read);
    assert_eq!(
        check.payload().encode(),
        br#"{"key":"stop","topic":"build"}"#
    );
}

#[test]
fn handles_are_opaque_and_a_seek_cannot_be_substituted_for_a_continuation() {
    for origin in [Origin::Start(cursor()), Origin::Continue(cursor())] {
        let inspect = Query::Inspect {
            thread: opaque(),
            origin: origin.clone(),
            tail: None,
            seals: true,
        };
        let request = verify(&inspect);
        let payload: Value = serde_json::from_slice(&request.payload().encode()).unwrap();
        let key = if matches!(origin, Origin::Continue(_)) {
            "from"
        } else {
            "start"
        };
        assert_eq!(payload[key], cursor().as_str());
        assert_eq!(payload["thread"], opaque().as_str());
        let watch = verify(&Query::Watch {
            origin,
            view: Some(View::Focus),
            urgent: true,
        });
        assert_eq!(watch.verb().effect(), Effect::Stream);
    }
    let invalid = Query::Inspect {
        thread: opaque(),
        origin: Origin::Continue(cursor()),
        tail: Some(3),
        seals: false,
    };
    assert_eq!(invalid.prepare(caller()), Err(Invalid));

    // Fixed canonical wire fixtures for Watch and Resume.
    let watch_fixed = verify(&Query::Watch {
        origin: Origin::Continue(Cursor::new("local:12:abc").unwrap()),
        view: Some(View::Focus),
        urgent: true,
    });
    assert_eq!(
        watch_fixed.encode(),
        br#"{"as":"maker","effect":"stream","payload":{"since":"local:12:abc","urgent":true,"view":"focus"},"requires":["core.watch"],"schema":"polis.local.v2","verb":"watch"}"#
    );
    let resume_fixed = verify(&Query::Resume {
        thread: Some(ThreadRef::new("local:7").unwrap()),
        since: Some(Cursor::new("local:12").unwrap()),
        at: Some(Cursor::new("snapshot:41").unwrap()),
        max_bytes: 8192,
    });
    assert_eq!(
        resume_fixed.encode(),
        br#"{"as":"maker","effect":"read","payload":{"at":"snapshot:41","max_bytes":8192,"since":"local:12","thread":"local:7"},"requires":["core.resume"],"schema":"polis.local.v2","verb":"resume"}"#
    );
}

#[test]
fn hostile_fields_do_not_expand_scope_or_allocate_a_receipt() {
    for (verb, value) in [
        (
            Verb::Inbox,
            json!({"delivery":"pending","all":true,"seals":true}),
        ),
        (
            Verb::Inbox,
            json!({"delivery":"active","peek":false,"seals":true}),
        ),
        (Verb::Inbox, json!({"delivery":"active","peek":true})),
        (Verb::Inbox, json!({"delivery":"unknown","seals":true})),
        (
            Verb::Inbox,
            json!({"delivery":"pending","seals":true,"notices":true}),
        ),
        (Verb::Inbox, json!({"since":"abc","start":"abc"})),
        (
            Verb::Inbox,
            json!({"view":{"only":[{"agent":"reader","owner":true}]}}),
        ),
        (Verb::Inbox, json!({"view":{"mute":[-1]}})),
        (Verb::Inbox, json!({"view":{"min":"maybe"}})),
        (Verb::Inbox, json!({"view":{"min":"urgent","unknown":true}})),
        (Verb::Inbox, json!({"skip":0})),
        (Verb::Watch, json!({"mark_read":true})),
        (Verb::Watch, json!({"since":"a","start":"b"})),
        (Verb::Resume, json!({"max_bytes":255})),
        (Verb::Resume, json!({"max_bytes":65537})),
        (
            Verb::Inspect,
            json!({"thread":"local:1","from":"a","tail":1}),
        ),
        (Verb::Inspect, json!({"thread":7})),
        (Verb::Board, json!({"before":9})),
        (
            Verb::ResolveClear,
            json!({"topic":"build","key":"","source":1}),
        ),
    ] {
        if let Ok(request) =
            Envelope::new(caller(), verb, None, Payload::from_value(value).unwrap())
        {
            assert!(Query::decode(&request).is_err(), "{request:?}");
        }
    }
}

#[test]
fn explicit_false_flags_and_empty_selectors_decode_for_v2_interop() {
    for (verb, value, expected) in [
        (
            Verb::Board,
            json!({"expired":false,"seals":false}),
            Query::Board {
                topic: None,
                expired: false,
                seals: false,
                before: None,
            },
        ),
        (
            Verb::Inspect,
            json!({"thread":"local:1","seals":false}),
            Query::Inspect {
                thread: ThreadRef::new("local:1").unwrap(),
                origin: Origin::Beginning,
                tail: None,
                seals: false,
            },
        ),
        (
            Verb::Inbox,
            json!({"all":false,"notices":false,"seals":false,"urgent":false,"peek":false}),
            Query::Inbox(Inbox {
                delivery: Delivery::Mail {
                    all: false,
                    notices: false,
                    seals: false,
                    receipt: true,
                },
                ..Inbox::default()
            }),
        ),
        (
            Verb::Watch,
            json!({"urgent":false,"view":{"only":[],"mute":[]}}),
            Query::Watch {
                origin: Origin::Beginning,
                view: Some(View::Filter(Filter::default())),
                urgent: false,
            },
        ),
    ] {
        let request =
            Envelope::new(caller(), verb, None, Payload::from_value(value).unwrap()).unwrap();
        let decoded = Query::decode(&request).unwrap();
        assert_eq!(decoded, expected);
        let prepared = decoded.prepare(caller()).unwrap();
        let encoded = prepared.encode();
        let text = core::str::from_utf8(&encoded).unwrap();
        assert!(!text.contains("false"), "{text}");
        assert!(!text.contains("[]"), "{text}");
    }
}

#[test]
fn a_selector_limit_applies_before_deduplication() {
    let agent = Selector::Agent(caller());
    assert!(Selection::new(core::iter::repeat_n(agent.clone(), 16)).is_ok());
    assert_eq!(
        Selection::new(core::iter::repeat(agent)),
        Err(ProtocolError::Limit)
    );
    let agents = alloc::vec![json!({"agent":"maker"});17];
    let value = json!({"view":{"only":agents}});
    let request = Envelope::new(
        caller(),
        Verb::Inbox,
        None,
        Payload::from_value(value).unwrap(),
    )
    .unwrap();
    assert_eq!(Query::decode(&request), Err(ProtocolError::Limit));
}

proptest! {
    #[test]
    fn page_filters_and_delivery_roundtrip(
        entries in proptest::collection::vec(any::<bool>(),0..=16),
        pending in any::<bool>(),receipt in any::<bool>(),
        skip in any::<u64>(),urgent in any::<bool>(),
        minimum in 0..4usize,
    ) {
        let select = |by_agent| if by_agent {Selector::Agent(caller())} else {Selector::Thread(opaque())};
        let view=View::Filter(Filter{
            only:Selection::new(entries.into_iter().map(select)).unwrap(),
            mute:Selection::new([select(false)]).unwrap(),
            min:Some([Signal::Ack,Signal::Fyi,Signal::Ask,Signal::Urgent][minimum]),
        });
        let delivery=if pending {Delivery::Pending{receipt}} else {Delivery::Active};
        verify(&Query::Inbox(Inbox{
            view:Some(view),delivery,urgent,skip:NonZeroU64::new(skip),origin:Origin::Continue(cursor()),
        }));
    }

    #[test]
    fn resume_keeps_the_range_snapshot_and_budget_independent(
        limit in 256u32..=65536, filtered in any::<bool>(), pinned in any::<bool>()
    ){
        let query=Query::Resume{
            thread:filtered.then(opaque),since:Some(cursor()),at:pinned.then(||Cursor::new("snapshot:41").unwrap()),max_bytes:limit,
        };
        let request=verify(&query);
        prop_assert_eq!(request.verb().effect(),Effect::Read);
    }
}
