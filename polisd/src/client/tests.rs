use super::*;
use alloc::{collections::VecDeque, format, vec};
use core::time::Duration;
use proptest::prelude::*;
use serde_json::{Value, json};
use wire::{Capability, Destination, Message, MessageBody, MessageKind, Nice, Origin, ThreadRef};

type Response = Result<Vec<u8>, DeliveryError>;

#[derive(Default)]
struct Script {
    responses: VecDeque<Response>,
    sent: Vec<(bool, Vec<u8>, Instant)>,
}

impl Script {
    fn new(announced: &[&str], replies: impl IntoIterator<Item = Response>) -> Self {
        let mut script = Self::default();
        script.responses.push_back(hello(announced));
        script.responses.extend(replies);
        script
    }

    fn pull(&mut self, stream: bool, frame: Frame<'_>, until: Instant) -> Response {
        self.sent.push((stream, frame.bytes().to_vec(), until));
        self.responses.pop_front().expect("unexpected call")
    }
}

impl Transport for Script {
    fn ask(&mut self, frame: Frame<'_>, until: Instant) -> Response {
        self.pull(false, frame, until)
    }
    fn watch(&mut self, frame: Frame<'_>, until: Instant) -> Response {
        self.pull(true, frame, until)
    }
}

fn caller() -> Principal {
    Principal::new("maker").unwrap()
}
fn until() -> Instant {
    Instant::now() + Duration::from_secs(10)
}
fn canonical(mut value: Value) -> Vec<u8> {
    value.sort_all_objects();
    serde_json::to_vec(&value).unwrap()
}
fn response(ok: Value) -> Response {
    Ok(canonical(json!({"schema":wire::SCHEMA,"ok":ok})))
}
fn hello(names: &[&str]) -> Response {
    response(json!({"capabilities":names}))
}
fn publication() -> Write {
    let target = Destination::Thread {
        thread: ThreadRef::new("local:5").unwrap(),
        reply: None,
        to: None,
    };
    let body = MessageBody::new("private words").unwrap();
    let kind = MessageKind::Post {
        nice: Nice::MIN,
        decision: false,
    };
    Write::Message(Message::new(target, kind, body).unwrap())
}

fn confirmed() -> Response {
    Ok(br#"{"ok":{"done":{"entry":5,"kairos":6,"state":"note","thread":"local:5"}},"priority":-20,"schema":"polis.local.v2"}"#.to_vec())
}

#[test]
fn each_retry_is_explicit_and_the_original_envelope_survives_a_lost_reply() {
    let responses = [
        Err(DeliveryError::NotTaken(Fault::Offline)),
        Err(DeliveryError::Unanswered(Fault::Timeout)),
        Ok(b"{".to_vec()),
        confirmed(),
    ];
    let transport = Script::new(&["core.priority"], responses);
    let deadline = until();
    let mut client = Client::connect(transport, caller(), deadline).unwrap();
    let id = Retry::Request([43; 16]);
    let bytes = publication().prepare(caller(), id.clone()).unwrap();
    assert_eq!(
        client.write(&publication(), &id, deadline),
        Err(Error::Delivery(DeliveryError::NotTaken(Fault::Offline)))
    );
    assert_eq!(
        client.write(&publication(), &id, deadline),
        Err(Error::Delivery(DeliveryError::Unanswered(Fault::Timeout)))
    );
    assert!(matches!(
        client.submit(&bytes, deadline),
        Err(Error::Delivery(DeliveryError::Unanswered(Fault::Protocol(
            _
        ))))
    ));
    let Reply::Done(receipt) = client.write(&publication(), &id, deadline).unwrap() else {
        panic!("no receipt")
    };
    assert_eq!(receipt.at.entry, 5);
    let attempts = client.into_transport().sent;
    assert_eq!(attempts.len(), 5);
    for (stream, body, end) in &attempts[1..] {
        assert!(!stream);
        assert_eq!(*end, deadline);
        assert_eq!(*body, bytes.encode());
    }
}

#[test]
fn identity_capability_and_preflight_failures_never_reach_the_transport() {
    let script = Script::new(&["core.priority"], []);
    let mut client = Client::connect(script, caller(), until()).unwrap();
    let id = Retry::Request([10; 16]);
    let other = Principal::new("judge").unwrap();
    let ask = publication().prepare(other, id.clone()).unwrap();
    assert_eq!(
        client.submit(&ask, until()),
        Err(Error::Invalid(ProtocolError::Principal))
    );
    let ask = Envelope::new(caller(), Verb::Post, Some(id.clone()), Payload::default()).unwrap();
    assert!(matches!(
        client.submit(&ask, until()),
        Err(Error::Invalid(_))
    ));
    let query = Query::Inbox(wire::Inbox::default());
    assert_eq!(
        client.query(&query, until()),
        Err(Error::Invalid(ProtocolError::Unsupported))
    );
    assert_eq!(
        client.write(&publication(), &id, Instant::now()),
        Err(Error::Delivery(DeliveryError::NotTaken(Fault::Timeout)))
    );
    assert_eq!(client.into_transport().sent.len(), 1);
}

#[test]
fn a_failed_or_narrower_rediscovery_drops_previous_capabilities() {
    for changed in [Ok(Vec::new()), hello(&[])] {
        let script = Script::new(&["core.priority"], [changed]);
        let mut client = Client::connect(script, caller(), until()).unwrap();
        assert_eq!(client.capabilities().as_slice().len(), 1);
        let _answer = client.query(&Query::Capabilities, until());
        assert!(client.capabilities().as_slice().is_empty());
        let result = client.write(&publication(), &Retry::Request([0; 16]), until());
        assert_eq!(result, Err(Error::Invalid(ProtocolError::Unsupported)));
        assert_eq!(client.into_transport().sent.len(), 2);
    }
}

#[test]
fn a_peer_refusal_cannot_look_like_an_unsent_request() {
    for code in ["busy", "open", "unknown"] {
        let denied = Refusal::new(code, "private peer text").unwrap();
        let script = Script::new(&["core.priority"], [Ok(denied.encode())]);
        let mut client = Client::connect(script, caller(), until()).unwrap();
        let error = client
            .write(&publication(), &Retry::Request([5; 16]), until())
            .unwrap_err();
        assert!(!format!("{error:?} {error}").contains("private"));
        assert_eq!(error, Error::Refused(denied));
        assert_eq!(client.into_transport().sent.len(), 2);
    }
}

#[test]
fn a_stream_pulls_one_event_at_a_time_and_can_be_dropped_after_a_page() {
    let script = Script::new(
        &["core.watch"],
        [response(json!({"event":{"cursor":"c1"}}))],
    );
    let mut client = Client::connect(script, caller(), until()).unwrap();
    let next = Query::Watch {
        origin: Origin::Beginning,
        view: None,
        urgent: false,
    };
    let answer = client.query(&next, until()).unwrap();
    assert!(matches!(answer, Reply::Data(_)));
    let calls = client.into_transport().sent;
    assert_eq!(calls.len(), 2);
    assert!(!calls[0].0);
    assert!(calls[1].0);
}

struct Counter;

impl Extension for Counter {
    type Request = u32;
    type Response = u32;

    fn slot(_: &u32) -> wire::Extension {
        wire::Extension::new(Capability::new("test.counter").unwrap(), Effect::Write).unwrap()
    }

    fn encode(value: &u32) -> Result<Payload, ProtocolError> {
        Payload::parse(&canonical(json!({"set":value})))
    }

    fn decode(value: &u32, body: ReplyBody) -> Result<u32, ProtocolError> {
        if body.encode() == Self::encode(value)?.encode() {
            Ok(*value)
        } else {
            Err(ProtocolError::Answer)
        }
    }
}

#[test]
fn an_extension_checks_its_own_answer_and_the_transport_checks_its_effect() {
    let script = Script::new(
        &["test.counter"],
        [
            Err(DeliveryError::Unanswered(Fault::Timeout)),
            response(json!({"test.counter":{"set":41}})),
            response(json!({"test.counter":{"set":42}})),
            response(json!({"test.counter":{"set":43}})),
        ],
    );
    let mut client = Client::connect(script, caller(), until()).unwrap();
    let id_a = Retry::Request([1; 16]);
    let id_b = Retry::Request([2; 16]);
    assert_eq!(
        client.ext::<Counter>(&41, None, until()),
        Err(Error::Invalid(ProtocolError::Identity))
    );
    let prepared_a = client.prepare_ext::<Counter>(&41, Some(&id_a)).unwrap();
    let prepared_b = client.prepare_ext::<Counter>(&42, Some(&id_b)).unwrap();
    assert!(!format!("{prepared_a:?}").contains("41"));
    assert_eq!(
        client.submit_ext(&prepared_a, until()),
        Err(Error::Delivery(DeliveryError::Unanswered(Fault::Timeout)))
    );
    assert_eq!(client.submit_ext(&prepared_a, until()), Ok(41));
    assert_eq!(client.submit_ext(&prepared_b, until()), Ok(42));
    assert_eq!(
        client.ext::<Counter>(&42, Some(&Retry::Request([3; 16])), until()),
        Err(malformed(ProtocolError::Answer))
    );
    let calls = client.into_transport().sent;
    assert_eq!(calls.len(), 5);
    assert!(!calls[1].0);
    assert_eq!(calls[1].1, prepared_a.envelope().encode());
    assert_eq!(calls[2].1, prepared_a.envelope().encode());
    assert_eq!(calls[3].1, prepared_b.envelope().encode());
    let value: Value = serde_json::from_slice(&calls[1].1).unwrap();
    assert_eq!(value["requires"], json!(["test.counter"]));
    assert_eq!(value["effect"], "write");
    assert_eq!(value["as"], "maker");
}

struct StatusExt;

impl Extension for StatusExt {
    type Request = bool;
    type Response = Vec<u8>;

    fn slot(notices: &bool) -> wire::Extension {
        let base = wire::Extension::for_verb(
            "status",
            Capability::new("polis.docket.status").unwrap(),
            Effect::Read,
        )
        .unwrap();
        if *notices {
            base.with_requirement(Capability::new("core.announce.read").unwrap())
                .unwrap()
        } else {
            base
        }
    }

    fn encode(notices: &bool) -> Result<Payload, ProtocolError> {
        let body = if *notices {
            json!({"notices": true})
        } else {
            json!({})
        };
        Payload::parse(&canonical(body))
    }

    fn decode(_notices: &bool, body: ReplyBody) -> Result<Vec<u8>, ProtocolError> {
        Ok(body.encode())
    }
}

#[test]
fn an_extension_can_vary_core_requirements_by_request_profile() {
    let script = Script::new(
        &["polis.docket.status"],
        [response(json!({"status":{"threads":[]}}))],
    );
    let mut client = Client::connect(script, caller(), until()).unwrap();
    assert_eq!(
        client.ext::<StatusExt>(&true, None, until()),
        Err(Error::Invalid(ProtocolError::Unsupported))
    );
    assert_eq!(
        client.ext::<StatusExt>(&false, None, until()).unwrap(),
        br#"{"threads":[]}"#
    );
    assert_eq!(client.into_transport().sent.len(), 2);
}

#[test]
fn the_transport_limit_includes_space_for_one_delimiter() {
    let bytes = vec![b'a'; MAX_REQUEST_BYTES];
    assert_eq!(Frame::new(&bytes).unwrap_err(), ProtocolError::Limit);
    let valid = Frame::new(&bytes[1..]).unwrap();
    assert!(!format!("{valid:?}").contains("aaaaa"));
}

#[test]
fn expired_rediscovery_preserves_capabilities_and_errors_chain_sources() {
    use core::error::Error as _;

    let script = Script::new(&["core.priority"], []);
    let mut client = Client::connect(script, caller(), until()).unwrap();
    assert_eq!(client.transport().sent.len(), 1);
    assert!(!format!("{client:?}").contains("maker"));

    // An already-expired deadline or expiry right after frame preparation must not clear cached capabilities.
    assert_eq!(
        client.query(&Query::Capabilities, Instant::now()),
        Err(Error::Delivery(DeliveryError::NotTaken(Fault::Timeout)))
    );
    assert_eq!(client.capabilities().as_slice().len(), 1);
    let rediscover = Query::Capabilities.prepare(caller()).unwrap();
    let deadline = until();
    assert_eq!(
        client.submit_at(&rediscover, deadline, || deadline
            + Duration::from_millis(1)),
        Err(Error::Delivery(DeliveryError::NotTaken(Fault::Timeout)))
    );
    assert_eq!(client.capabilities().as_slice().len(), 1);
    assert_eq!(client.transport().sent.len(), 1);

    // DeliveryError::source chains through Fault to ProtocolError.
    let err = Error::Delivery(DeliveryError::Unanswered(Fault::Protocol(
        ProtocolError::Limit,
    )));
    let delivery = err.source().expect("DeliveryError source");
    let fault = delivery.source().expect("Fault source");
    let proto = fault.source().expect("ProtocolError source");
    assert_eq!(format!("{proto}"), format!("{}", ProtocolError::Limit));
}

proptest! {
    #[test]
    fn frames_retain_exactly_one_nonempty_body(bytes in proptest::collection::vec(any::<u8>(),0..4096)){
        let frame=Frame::new(&bytes);
        prop_assert_eq!(frame.is_ok(), !bytes.is_empty() && !bytes.contains(&b'\n'));
        if let Ok(valid)=frame{
            prop_assert_eq!(valid.bytes(),bytes.as_slice());
        }
    }
}
