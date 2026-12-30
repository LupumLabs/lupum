//! `Rhapsode::Manifest`, which every station of a durable text opens its checkpoint with.

use std::collections::BTreeMap;

use magnus::{Error, RClass, RHash, RString, Ruby, Value, method, prelude::*, r_hash::ForEach};
use rhapsode::durable::{Manifest, ManifestError};
use rhapsode::text::{DocumentId, Snapshot, TextError, TextLimits};

use crate::{
    collections::records,
    convert::{self, Int},
    error::{self, coded},
};

fn refusal(ruby: &Ruby, error: ManifestError) -> Error {
    match error {
        ManifestError::LimitExceeded { limit, required } => {
            error::text(ruby, TextError::LimitExceeded { limit, required })
        }
        ManifestError::Encoding(error) => error::frame(ruby, error),
        error => coded(ruby, error.code(), &error),
    }
}

fn roster(ruby: &Ruby, quotas: Value) -> Result<BTreeMap<u32, u32>, Error> {
    let given = RHash::from_value(quotas).ok_or_else(|| convert::expected(ruby, "Hash"))?;
    // Bounds the copy before it is made.
    if !(1..=Manifest::MAX_STATIONS).contains(&given.len()) {
        return Err(refusal(ruby, ManifestError::RosterSize));
    }
    let mut quotas = BTreeMap::new();
    given.foreach(|Int(station): Int<u32>, Int(quota): Int<u32>| {
        quotas.insert(station, quota);
        Ok(ForEach::Continue)
    })?;
    Ok(quotas)
}

/// The members of a given `Rhapsode::Manifest`, checked as a whole.
pub(crate) fn given(value: Value) -> Result<Manifest, Error> {
    let ruby = &Ruby::get_with(value);
    let record = records::given(value, "Manifest")?;
    let document = DocumentId(record.getmember::<_, Int<u128>>("document")?.0);
    let Int(operations) = record.getmember("operation_limit")?;
    let Int(retained) = record.getmember("max_retained")?;
    let limits = convert::text_limits(ruby, retained)?;
    let quotas = roster(ruby, record.getmember("quotas")?)?;
    let base = match record.getmember::<_, Option<Value>>("base")? {
        Some(frame) => {
            let parsed =
                convert::try_decode_bytes(ruby, frame, TextLimits::MAX.max_bytes(), |bytes| {
                    Snapshot::from_bytes(bytes, limits)
                })?;
            let base = match parsed {
                Ok(base) => base,
                Err(e) => {
                    drop(quotas);
                    return Err(error::frame(ruby, e));
                }
            };
            if base.document() != document {
                let received = base.document();
                drop(base);
                drop(quotas);
                let mismatch = TextError::DocumentMismatch {
                    expected: document,
                    received,
                };
                return Err(error::text(ruby, mismatch));
            }
            Some(base)
        }
        None => None,
    };
    let manifest = match base {
        Some(base) => Manifest::new(base, quotas, limits, operations),
        None => Manifest::empty(document, quotas, limits, operations),
    };
    manifest.map_err(|e| refusal(ruby, e))
}

// `dup` would copy before anything is checked, and a subclass can define its own.
fn own(
    ruby: &Ruby,
    _: Value,
    quotas: Value,
    base: Option<Value>,
) -> Result<(RHash, Option<RString>), Error> {
    let copy = ruby.hash_new();
    for (station, quota) in roster(ruby, quotas)? {
        copy.aset(station, quota)?;
    }
    copy.freeze();
    let base = base.map(|base| convert::frozen_bytes(ruby, base, TextLimits::MAX.max_bytes()));
    Ok((copy, base.transpose()?))
}

/// Attaches the copy and the check that `Manifest.new` makes.
pub(crate) fn define(class: RClass) -> Result<(), Error> {
    fn check(this: Value) -> Result<(), Error> {
        given(this).map(drop)
    }
    class.define_private_method("own", method!(own, 2))?;
    class.define_private_method("check", method!(check, 0))
}
