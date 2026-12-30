//! The steps of durable text and of its checkpoints.

use std::collections::{BTreeMap, BTreeSet};
use std::num::NonZeroU32;
use std::os::unix::fs::DirBuilderExt;
use std::path::PathBuf;
use std::{fs, io};

use rhapsode::durable::{
    DurableError, FileStore, Manifest, ManifestError, OperationId, Receipt, StartError, ViewVersion,
};
use rhapsode::text::{Change, Claim, DocumentId, Snapshot, TextError, TextLimits};
use rhapsode::{DurableText, Writer};
use serde_json::{Value, json};

use crate::refusals::Refusal;
use crate::{Frames, Replica, Seen, Stage, framed, plain, retained, small, string, wide};

/// Nothing is left of a writer that was closed.
pub type Owner = Option<Box<DurableText<FileStore>>>;

impl Stage<'_> {
    /// Lists, reads, writes or removes what a store holds.
    pub fn disk(&self, method: &str, store: &Value, frame: &[Value]) -> Seen {
        let store = self.store(store);
        let checkpoint = store.join("checkpoint");
        match (method, frame) {
            ("files", []) => {
                let files = fs::read_dir(store).unwrap();
                let files = files.map(|file| file.unwrap().file_name().into_string().unwrap());
                let sorted: BTreeSet<_> = files.collect();
                return plain(sorted.into_iter().collect::<Vec<_>>());
            }
            ("store", []) => return framed((), fs::read(checkpoint).unwrap()),
            ("store", [Value::Null]) => fs::remove_file(checkpoint).unwrap(),
            ("store", [frame]) => fs::write(checkpoint, &self.frames[string(frame)]).unwrap(),
            _ => panic!("unknown step"),
        }
        plain(())
    }

    fn store(&self, name: &Value) -> PathBuf {
        let path = self.directory.join(string(name));
        fs::DirBuilder::new()
            .recursive(true)
            .mode(0o700)
            .create(&path)
            .unwrap();
        path
    }

    pub fn start(
        &self,
        method: &str,
        store: &Value,
        station: u32,
        with: &Value,
    ) -> Result<Replica, Refusal> {
        let option = |name| with.get(name).unwrap_or(&self.defaults[name]);
        let store = self.store(store);
        let document = DocumentId(small(option("document")));
        let limits = retained(&json!({"max_retained": option("max_retained")}));
        let operations = small(option("operation_limit"));
        let rows = option("quotas").as_array().unwrap().iter();
        let quotas: BTreeMap<_, _> = rows.map(|row| (small(&row[0]), small(&row[1]))).collect();
        let manifest = match option("base").as_str() {
            None => Manifest::empty(document, quotas, limits, operations)?,
            Some(base) => {
                let base = Snapshot::from_bytes(&self.frames[base], limits)?;
                if base.document() != document {
                    return Err(Refusal::code("DocumentMismatch"));
                }
                Manifest::new(base, quotas, limits, operations)?
            }
        };
        // Opening a store leaves a lock there, so the packages look for the writer first.
        if manifest.quota(station).is_none() {
            return Err(Refusal::code("NotEnrolled"));
        }
        let max = match option("max_checkpoint_bytes") {
            Value::String(_) => fs::metadata(store.join("checkpoint")).unwrap().len() as usize,
            max => small(max),
        };
        let store = FileStore::open(&store, max).map_err(|_| Refusal::code("OpenFailed"))?;
        let start = match method {
            "create" => DurableText::create,
            _ => DurableText::open,
        };
        let owner = start(manifest, Writer::assume_exclusive(station), store)?;
        Ok(Replica::Durable(Some(Box::new(owner)), limits))
    }
}

pub fn step(
    owner: &mut Owner,
    limits: TextLimits,
    method: &str,
    args: &[Value],
    frames: &Frames,
) -> Seen {
    // Dropping a writer closes it, which leaves nothing to call.
    if method == "close" {
        *owner = None;
        return plain(());
    }
    let Some(writer) = owner else {
        return Err(Refusal::code("Closed"));
    };
    let id = |id| OperationId::new(NonZeroU32::new(small(id)).unwrap());
    let view = |view: &Value| ViewVersion {
        document: DocumentId(small(&view[0])),
        station: small(&view[1]),
        revision: small(&view[2]),
    };
    let receipt = match (method, args) {
        ("view_version", []) => {
            let view = writer.view_version();
            return plain([
                wide(view.document.0),
                view.station.into(),
                wide(view.revision),
            ]);
        }
        ("document", []) => return plain(wide(writer.document().0)),
        ("station", []) => return plain(writer.station()),
        ("length", []) => return plain(writer.len()),
        ("next_operation", []) => return plain(writer.next_operation().map(|next| next.get())),
        ("text", []) => return plain(writer.text()),
        ("snapshot", []) => return framed((), writer.snapshot().to_bytes()?),
        ("claim", []) => return framed((), writer.claim().to_bytes()?),
        ("reload", []) => return plain(writer.reload()?),
        ("receive", [Value::String(frame)]) => {
            return plain(writer.receive(&Change::from_bytes(&frames[frame], limits)?)?);
        }
        ("changes_since", [Value::String(claim)]) => {
            let change = writer.changes_since(&Claim::from_bytes(&frames[claim], limits)?)?;
            return framed((), change.to_bytes()?);
        }
        ("insert", [op, base, at, Value::String(text)]) => {
            Some(writer.insert(id(op), view(base), small(at), text)?)
        }
        ("delete", [op, base, start, end]) => {
            Some(writer.delete(id(op), view(base), small(start)..small(end))?)
        }
        ("replace", [op, base, start, end, Value::String(text)]) => {
            Some(writer.replace(id(op), view(base), small(start)..small(end), text)?)
        }
        ("receipt", [op, base, start, end, Value::String(text)]) => {
            writer.receipt(id(op), view(base), &(small(start)..small(end)), text)?
        }
        _ => panic!("unknown step"),
    };
    plain(receipt.map(|receipt: Receipt| {
        let first = receipt.first_dot().map(|dot| wide(dot.counter()));
        json!([
            receipt.operation().get(),
            receipt.station(),
            receipt.debit(),
            first
        ])
    }))
}

impl From<ManifestError> for Refusal {
    fn from(error: ManifestError) -> Self {
        match error {
            ManifestError::Encoding(error) => error.into(),
            ManifestError::LimitExceeded { limit, required } => {
                TextError::LimitExceeded { limit, required }.into()
            }
            error => Self::code(error.code()),
        }
    }
}

impl From<DurableError<io::Error>> for Refusal {
    fn from(error: DurableError<io::Error>) -> Self {
        match error {
            DurableError::Edit(error) => error.into(),
            DurableError::Codec(error) => error.into(),
            error => Self::code(error.code()),
        }
    }
}

impl From<StartError<FileStore>> for Refusal {
    fn from(error: StartError<FileStore>) -> Self {
        DurableError::from(error).into()
    }
}
