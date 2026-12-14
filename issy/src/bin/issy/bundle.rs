use std::{collections::BTreeMap, error::Error, fmt};

use serde_json::{Value, json};
use sha2::{Digest, Sha256};

use belle::frontend::contract::ModuleName;

use crate::artifact::CheckedArtifact;

pub(crate) const MAX_MODULES: usize = 64;
pub(crate) const MAX_MODULE_BYTES: usize = 256 * 1024;
pub(crate) const MAX_CONTRACT_BYTES: usize = 4 * 1024 * 1024;

const FORMAT: &str = "cubical-proof-input-v1";
const ENTRY: &str = "VavGenerated.agda";
const CHECKER_VERSION: &str = "2.8.0.2";
const CHECKER_ARGUMENTS: &[&str] = &[
    "--no-libraries",
    "--ignore-interfaces",
    "--safe",
    "--cubical",
    "--warning=error",
    "-i",
    ".",
    ENTRY,
];

/// Caller-selected modules, with validated names and bounded owned contents.
#[derive(Default)]
pub(crate) struct Modules {
    files: BTreeMap<ModuleName, String>,
    bytes: usize,
}

impl Modules {
    pub(crate) fn insert(&mut self, name: ModuleName, source: String) -> Result<(), BundleError> {
        let root = name
            .as_str()
            .split('.')
            .next()
            .expect("validated module name");
        if ["Agda", "Vav", "Cubical", "VavGenerated"]
            .iter()
            .any(|reserved| root.eq_ignore_ascii_case(reserved))
        {
            return Err(BundleError::ReservedModule(name));
        }
        if self
            .files
            .keys()
            .any(|other| other.as_str().eq_ignore_ascii_case(name.as_str()))
        {
            return Err(BundleError::DuplicateModule(name));
        }
        if self.files.len() == MAX_MODULES {
            return Err(BundleError::ModuleLimit);
        }
        if source.len() > MAX_MODULE_BYTES {
            return Err(BundleError::ModuleByteLimit);
        }
        if source.len() > MAX_CONTRACT_BYTES - self.bytes {
            return Err(BundleError::TotalByteLimit);
        }
        self.bytes += source.len();
        self.files.insert(name, source);
        Ok(())
    }
}

/// Frozen project inputs. Builtins and an actual checker result remain external.
pub(crate) struct Bundle<'source, 'text> {
    artifact: CheckedArtifact<'source, 'text>,
    modules: Modules,
}

impl<'source, 'text> Bundle<'source, 'text> {
    pub(crate) fn new(
        artifact: CheckedArtifact<'source, 'text>,
        modules: Modules,
    ) -> Result<Self, BundleError> {
        let required = artifact.source().contract_module();
        if !modules.files.contains_key(required) {
            return Err(BundleError::MissingContract(required.clone()));
        }
        Ok(Self { artifact, modules })
    }

    fn files(&self) -> BTreeMap<String, &str> {
        let mut files = self
            .modules
            .files
            .iter()
            .map(|(name, source)| (module_path(name), source.as_str()))
            .collect::<BTreeMap<_, _>>();
        for module in vav::boolean::AGDA_MODULES {
            let name = ModuleName::parse(module.name()).expect("packaged Vav module name");
            files.insert(module_path(&name), module.source());
        }
        files.insert(
            "Cubical/Contract.agda".to_owned(),
            include_str!("../../../agda/Cubical/Contract.agda"),
        );
        files.insert(
            "Cubical/Transport.agda".to_owned(),
            include_str!("../../../agda/Cubical/Transport.agda"),
        );
        files.insert(ENTRY.to_owned(), self.artifact.as_str());
        files
    }

    pub(crate) fn json(&self) -> Result<String, serde_json::Error> {
        let files = self.files();
        let mut digest = Sha256::new();
        digest.update(FORMAT.as_bytes());
        digest.update([0]);
        let frame = |digest: &mut Sha256, value: &str| {
            digest.update((value.len() as u64).to_be_bytes());
            digest.update(value.as_bytes());
        };
        frame(&mut digest, self.artifact.source().as_str());
        frame(&mut digest, CHECKER_VERSION);
        digest.update((CHECKER_ARGUMENTS.len() as u64).to_be_bytes());
        for argument in CHECKER_ARGUMENTS {
            frame(&mut digest, argument);
        }
        digest.update((files.len() as u64).to_be_bytes());
        for (path, source) in &files {
            frame(&mut digest, path);
            frame(&mut digest, source);
        }
        let modules = files
            .into_iter()
            .map(|(path, source)| json!({ "path": path, "source": source }))
            .collect::<Vec<Value>>();
        serde_json::to_string(&json!({
            "format": FORMAT,
            "identity_sha256": format!("{:x}", digest.finalize()),
            "source": self.artifact.source().as_str(),
            "required_checker": { "version": CHECKER_VERSION, "arguments": CHECKER_ARGUMENTS },
            "files": modules,
        }))
    }
}

fn module_path(name: &ModuleName) -> String {
    format!("{}.agda", name.as_str().replace('.', "/"))
}

#[derive(Debug)]
pub(crate) enum BundleError {
    InvalidModule,
    ReservedModule(ModuleName),
    DuplicateModule(ModuleName),
    MissingContract(ModuleName),
    ModuleLimit,
    ModuleByteLimit,
    TotalByteLimit,
}

impl fmt::Display for BundleError {
    fn fmt(&self, output: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::InvalidModule => {
                output.write_str("expected an ASCII dotted module name of at most 128 bytes")
            }
            Self::ReservedModule(name) => write!(output, "reserved module namespace: {name}"),
            Self::DuplicateModule(name) => {
                write!(output, "duplicate or case-colliding module: {name}")
            }
            Self::MissingContract(name) => write!(output, "contract module is missing: {name}"),
            Self::ModuleLimit => output.write_str("contract inputs exceed 64 modules"),
            Self::ModuleByteLimit => output.write_str("contract module exceeds 256 KiB"),
            Self::TotalByteLimit => output.write_str("contract inputs exceed 4 MiB"),
        }
    }
}

impl Error for BundleError {}

#[cfg(test)]
mod tests;
