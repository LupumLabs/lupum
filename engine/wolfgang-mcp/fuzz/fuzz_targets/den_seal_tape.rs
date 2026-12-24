#![cfg_attr(fuzzing, no_main)]

//! Fuzz target for the den (`wolfgang_mcp::den`): a tape of seals into a bounded den, checked
//! against a model queue, with every reference rendered and parsed back and every label
//! rendered through a source registry (`wolfgang_mcp::receipt::label_json`).
//!
//! Invariants asserted on every input:
//! * liveness depends only on how many entries were sealed: exactly the last `max_entries`
//!   references resolve, `len` is the number sealed capped at `max_entries`, and `iter` lists
//!   the live entries oldest first;
//! * serials count up from zero and are never reused, a reference renders as
//!   `spoor:<16 lowercase hex nonce>:<serial>` and parses back to itself, and a reference
//!   under another nonce resolves to nothing;
//! * a kept entry is the sealed entry (both labels and the outcome) when its charge fits the
//!   allowance `max(max_bytes / max_entries, MIN_ENTRY_BYTES)`, and otherwise `TooLarge` with
//!   both labels kept; a tool name longer than the grammar allows becomes `unknown`;
//! * the den reports that allowance, every kept entry's charge fits it, a `TooLarge` entry's
//!   bookkeeping included, an outcome reports the bytes it retains, and every charge is the
//!   retained bytes plus one fixed overhead;
//! * `label_json` names exactly the registered members of a label's sources, in id order, with
//!   the label's confidentiality and integrity.

use std::collections::VecDeque;

use arbitrary::Unstructured;
use serde_json::json;
use wolfgang_mcp::{
    den::{DEFAULT_DEN_BYTES, Den, Entry, MIN_ENTRY_BYTES, SealRef, Sealed},
    fuzz_harness::den::entry_bytes,
    policy::Policy,
    receipt::label_json,
};
use wolves::{DataClassification, Integrity, MAX_TOOL_NAME_BYTES, SourceId, SourceSet, Spoor};

type Gen<T> = arbitrary::Result<T>;

/// Valid source names besides the server's own.
const SOURCE_POOL: &[&str] = &["web", "mail", "a", "b.c", "d-e", "f_g", "zz", "0"];

pub fn oracle(data: &[u8]) {
    let _ = run(&mut Unstructured::new(data));
}

#[cfg(fuzzing)]
libfuzzer_sys::fuzz_target!(|data: &[u8]| oracle(data));

fn run(u: &mut Unstructured) -> Gen<()> {
    let nonce: u64 = u.arbitrary()?;
    let max_entries = usize::from(u.int_in_range(0..=8u8)?);
    let max_bytes = match u.int_in_range(0..=6u8)? {
        0 => 0,
        1 => 1024,
        2 => MIN_ENTRY_BYTES,
        3 => 3 * MIN_ENTRY_BYTES + 7,
        4 => 64 * 1024,
        5 => DEFAULT_DEN_BYTES,
        _ => u.int_in_range(0..=1usize << 20)?,
    };
    // The documented allowance; `Den::new` reads zero entries as one.
    let capacity = max_entries.max(1);
    let allowance = (max_bytes / capacity).max(MIN_ENTRY_BYTES);
    let (policy, registered) = registry(u)?;

    let mut den = Den::new(nonce, max_entries, max_bytes);
    assert_eq!(
        den.entry_bytes(),
        allowance,
        "the den reports the documented per-entry allowance"
    );
    let mut model: VecDeque<(u64, Entry)> = VecDeque::new();
    let mut minted: Vec<SealRef> = Vec::new();
    let mut overhead = None;
    for serial in 0..u64::from(u.int_in_range(0..=48u8)?) {
        let entry = Entry {
            tool: tool(u)?,
            static_label: label(u)?,
            label: label(u)?,
            sealed: sealed(u)?,
        };
        check_label_json(entry.static_label, &policy, &registered);
        check_label_json(entry.label, &policy, &registered);

        let mut expected = entry.clone();
        if expected.tool.len() > MAX_TOOL_NAME_BYTES {
            expected.tool = "unknown".into();
        }
        if entry_bytes(&expected) > allowance {
            expected.sealed = Sealed::TooLarge;
        }
        let reference = den.seal(entry);
        let rendered = reference.to_string();
        assert_eq!(
            rendered,
            format!("spoor:{nonce:016x}:{serial}"),
            "serials count up from zero under the den's nonce"
        );
        assert_eq!(
            SealRef::parse(&rendered),
            Some(reference),
            "a reference parses back to itself"
        );
        minted.push(reference);
        if model.len() == capacity {
            model.pop_front();
        }
        model.push_back((serial, expected));

        assert_eq!(
            den.len(),
            model.len(),
            "len is the number sealed, capped at max_entries"
        );
        let live: Vec<(SealRef, &Entry)> = den.iter().collect();
        assert_eq!(live.len(), model.len(), "iter lists every live entry");
        for ((reference, entry), (serial, expected)) in live.iter().zip(&model) {
            assert_eq!(
                reference.to_string(),
                format!("spoor:{nonce:016x}:{serial}"),
                "iter lists the last max_entries references, oldest first"
            );
            assert_eq!(
                *entry, expected,
                "a kept entry is the sealed entry, or TooLarge with both labels when over the allowance"
            );
            let charged = entry_bytes(entry);
            assert!(
                charged <= allowance,
                "every kept entry fits the per-entry allowance"
            );
            assert_eq!(
                entry.sealed.retained_bytes(),
                outcome_bytes(&entry.sealed),
                "an outcome reports the bytes of text it retains"
            );
            let fixed = charged
                .checked_sub(outcome_bytes(&entry.sealed) + entry.tool.len())
                .expect("the charge covers the retained bytes");
            assert_eq!(
                fixed,
                *overhead.get_or_insert(fixed),
                "every charge is the retained bytes plus one fixed overhead"
            );
        }
        for (i, reference) in minted.iter().enumerate() {
            assert_eq!(
                den.get(*reference).is_some(),
                i + capacity >= minted.len(),
                "exactly the last max_entries references resolve"
            );
        }
        let foreign = SealRef::parse(&format!("spoor:{:016x}:{serial}", nonce.wrapping_add(1)))
            .expect("a rendered reference parses");
        assert!(
            den.get(foreign).is_none(),
            "a reference under another nonce resolves to nothing"
        );
    }
    Ok(())
}

fn registry(u: &mut Unstructured) -> Gen<(Policy, Vec<String>)> {
    let mut sources = vec!["srv".to_owned()];
    for name in SOURCE_POOL {
        if u.arbitrary()? {
            sources.push((*name).to_owned());
        }
    }
    for i in 0..u.int_in_range(0..=40u8)? {
        sources.push(format!("s{i}"));
    }
    let document = json!({
        "server": {
            "name": "srv",
            "emits": {"confidentiality": "internal", "integrity": "untrusted"},
            "accepts": {"max_confidentiality": "confidential", "min_integrity": "untrusted", "reach": "local"}
        },
        "sources": sources,
        "floor": {"confidentiality": "public", "integrity": "trusted", "sources": []},
        "grant": {
            "principal": "agent:fuzz",
            "capabilities": ["tool_invoke"],
            "max_egress_classification": "internal",
            "tool_policy": {"mode": {"mode": "deny_list", "tools": []}, "max_arg_bytes": 65536},
            "budget": {"max_cost_micro_usd": null, "max_tokens": null, "max_tool_calls": null}
        }
    });
    let bytes = serde_json::to_vec(&document).expect("a JSON tree serializes");
    let policy = Policy::from_json(&bytes).expect("the harness writes a valid policy");
    // Ids are positions in the sorted, deduplicated list.
    sources.sort();
    sources.dedup();
    Ok((policy, sources))
}

fn check_label_json(spoor: Spoor, policy: &Policy, registered: &[String]) {
    let rendered = label_json(spoor, policy.sources());
    let names: Vec<&str> = rendered["sources"]
        .as_array()
        .expect("sources render as an array")
        .iter()
        .map(|name| name.as_str().expect("a source renders as its name"))
        .collect();
    let expected: Vec<&str> = registered
        .iter()
        .zip(0u8..)
        .filter(|(_, id)| SourceId::new(*id).is_some_and(|id| spoor.sources().contains(id)))
        .map(|(name, _)| name.as_str())
        .collect();
    assert_eq!(
        names, expected,
        "label_json names exactly the registered sources of the label, in id order"
    );
    assert_eq!(
        rendered["integrity"],
        spoor.integrity().as_str(),
        "label_json renders the label's integrity"
    );
    assert_eq!(
        rendered["confidentiality"],
        classification(spoor.confidentiality()),
        "label_json renders the label's confidentiality"
    );
    assert_eq!(
        rendered.as_object().map(|fields| fields.len()),
        Some(3),
        "label_json renders exactly three fields"
    );
}

fn classification(class: DataClassification) -> &'static str {
    match class {
        DataClassification::Public => "public",
        DataClassification::Internal => "internal",
        DataClassification::Confidential => "confidential",
        DataClassification::Restricted => "restricted",
    }
}

fn tool(u: &mut Unstructured) -> Gen<Box<str>> {
    Ok(match u.int_in_range(0..=5u8)? {
        0..=2 => (*u.choose(&["read", "fetch_attachment", "a:b/c", ""])?).into(),
        3 => "t".repeat(MAX_TOOL_NAME_BYTES).into(),
        4 => "t"
            .repeat(MAX_TOOL_NAME_BYTES + 1 + usize::from(u.arbitrary::<u8>()?))
            .into(),
        _ => u.arbitrary::<&str>()?.into(),
    })
}

fn label(u: &mut Unstructured) -> Gen<Spoor> {
    let class = *u.choose(&[
        DataClassification::Public,
        DataClassification::Internal,
        DataClassification::Confidential,
        DataClassification::Restricted,
    ])?;
    let integrity = if u.arbitrary()? {
        Integrity::Trusted
    } else {
        Integrity::Untrusted
    };
    let bits: u128 = u.arbitrary()?;
    let sources = (0..128u8)
        .filter(|&index| (bits >> index) & 1 == 1)
        .filter_map(SourceId::new)
        .fold(SourceSet::EMPTY, SourceSet::with);
    Ok(Spoor::new(class, integrity, sources))
}

fn size(u: &mut Unstructured) -> Gen<usize> {
    u.int_in_range(0..=4 * MIN_ENTRY_BYTES)
}

fn sealed(u: &mut Unstructured) -> Gen<Sealed> {
    Ok(match u.int_in_range(0..=3u8)? {
        0 => {
            let body = "x".repeat(size(u)?);
            let result = json!({"content": [{"type": "text", "text": body}]});
            let text = if u.arbitrary()? {
                Some("y".repeat(size(u)?))
            } else {
                None
            };
            Sealed::result(&result, text)
        }
        1 => {
            let message = "e".repeat(size(u)?);
            Sealed::error(&json!({"code": -32000, "message": message}))
        }
        2 => Sealed::Withheld,
        _ => Sealed::TooLarge,
    })
}

/// Bytes of text an outcome keeps.
fn outcome_bytes(sealed: &Sealed) -> usize {
    match sealed {
        Sealed::Result { result, text } => {
            result.len() + text.as_ref().map_or(0, |text| text.len())
        }
        Sealed::Error { error } => error.len(),
        Sealed::Withheld | Sealed::TooLarge => 0,
    }
}
