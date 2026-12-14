//! Repository admission of Horatio's proposal by Marcellus's independent audit.

use horatio::reader_binding::{
    DeclarationRecord, MAX_ATOMS, MAX_DECLARATIONS, MAX_EXPORT_BYTES, ReaderBindingProposal,
    RecordAtom,
};
use merci::audit::correspondence::{Atom, Declaration, Limits, Rename, audit};
use std::{fs::File, io::Read, num::NonZeroUsize, process::ExitCode};

fn read(path: &str) -> Result<String, String> {
    let mut bytes = Vec::new();
    File::open(path)
        .map_err(|error| format!("cannot open export: {error}"))?
        .take((MAX_EXPORT_BYTES + 1) as u64)
        .read_to_end(&mut bytes)
        .map_err(|error| format!("cannot read export: {error}"))?;
    if bytes.len() > MAX_EXPORT_BYTES {
        return Err("export exceeds byte ceiling".into());
    }
    String::from_utf8(bytes).map_err(|_| "export is not UTF-8".into())
}

fn atoms(records: &[DeclarationRecord]) -> Vec<Vec<Atom<'_>>> {
    records
        .iter()
        .map(|record| {
            record
                .atoms
                .iter()
                .map(|atom| match atom {
                    RecordAtom::Value(value) => Atom::Value(value),
                    RecordAtom::Reference(name) => Atom::Reference(name),
                })
                .collect()
        })
        .collect()
}

fn declarations<'a>(
    records: &'a [DeclarationRecord],
    atoms: &'a [Vec<Atom<'a>>],
) -> Vec<Declaration<'a>> {
    records
        .iter()
        .zip(atoms)
        .map(|(record, atoms)| Declaration {
            name: &record.name,
            atoms,
        })
        .collect()
}

fn run() -> Result<usize, String> {
    let arguments: Vec<_> = std::env::args().skip(1).collect();
    let [raw, baseline] = arguments.as_slice() else {
        return Err("usage: reader_binding <raw.json> <baseline.json>".into());
    };
    let proposal = ReaderBindingProposal::parse(&read(raw)?, &read(baseline)?)
        .map_err(|error| error.to_string())?;
    let source_atoms = atoms(proposal.source());
    let target_atoms = atoms(proposal.target());
    let source = declarations(proposal.source(), &source_atoms);
    let target = declarations(proposal.target(), &target_atoms);
    let renames: Vec<_> = proposal
        .renames()
        .iter()
        .map(|(source, target)| Rename { source, target })
        .collect();
    let witness = audit(
        &source,
        &target,
        &renames,
        Limits {
            declarations: NonZeroUsize::new(MAX_DECLARATIONS).unwrap(),
            atoms: NonZeroUsize::new(MAX_ATOMS).unwrap(),
            bytes: NonZeroUsize::new(MAX_EXPORT_BYTES * 2).unwrap(),
        },
    )
    .map_err(|error| error.to_string())?;
    Ok(witness.source().len())
}

fn main() -> ExitCode {
    match run() {
        Ok(count) => {
            println!(
                "Reader binding: {count} declaration records correspond under the reviewed renaming."
            );
            ExitCode::SUCCESS
        }
        Err(error) => {
            eprintln!("error: {error}");
            ExitCode::FAILURE
        }
    }
}
