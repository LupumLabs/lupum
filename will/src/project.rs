//! A validated project: components, claims, assumptions, models, and checks.
//!
//! The manifest is untrusted TOML. [`Project::new`] parses it with its [`Pin`]
//! and refuses anything that would let a claim stand on the wrong kind of
//! evidence. After validation:
//!
//! - every reference resolves to a declaration of the right kind;
//! - an implementation claim is checked directly (Kani on the pinned code) or
//!   through a model claim and a correspondence linking exactly that
//!   component to exactly that model;
//! - a model claim is checked only by a Lean theorem that imports the model;
//! - premises and reliance follow software edges: a claim about one component
//!   rests only on claims about code it uses, and premises never form a cycle.

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use serde::{Deserialize, Serialize};

use crate::{
    Artifact, AssumptionId, ClaimId, ComponentId, ConfigurationId, CorrespondenceId, EvidenceId,
    LeanModule, LeanName, ModelId, Pin, ProjectId, Refusal, RelPath, Revision, RustIdent, RustPath,
    Sha256,
};

/// The directory under the Merci root that holds Lean sources.
pub const LEAN_ROOT: &str = "lean";

/// Longest free-text field, in bytes.
const MAX_TEXT: usize = 2048;

/// Declarations in insertion order with lookup by identifier.
#[derive(Debug, Clone)]
struct Table<K, V> {
    items: Vec<V>,
    index: BTreeMap<K, usize>,
}

impl<K: Ord + Clone + fmt::Display, V> Table<K, V> {
    fn build(kind: &'static str, items: Vec<V>, key: impl Fn(&V) -> &K) -> Result<Self, Refusal> {
        let mut index = BTreeMap::new();
        for (position, item) in items.iter().enumerate() {
            if index.insert(key(item).clone(), position).is_some() {
                return Err(Refusal::Duplicate {
                    kind,
                    id: key(item).to_string(),
                });
            }
        }
        Ok(Self { items, index })
    }

    fn get(&self, key: &K) -> Option<&V> {
        self.index.get(key).map(|&position| &self.items[position])
    }

    fn contains(&self, key: &K) -> bool {
        self.index.contains_key(key)
    }
}

/// Who may read a project. Private is the default: a project is public only
/// when its manifest says so.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum Visibility {
    /// Anyone may read it; it is rendered into the static site.
    Public,
    /// Only its tenant may read it; it never reaches the static site.
    #[default]
    Private,
}

/// A target property that decides which evidence applies to a build.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(try_from = "u8", into = "u8")]
pub enum PointerWidth {
    /// 16-bit `usize`.
    W16,
    /// 32-bit `usize`.
    W32,
    /// 64-bit `usize`.
    W64,
}

impl TryFrom<u8> for PointerWidth {
    type Error = Refusal;

    fn try_from(bits: u8) -> Result<Self, Refusal> {
        match bits {
            16 => Ok(Self::W16),
            32 => Ok(Self::W32),
            64 => Ok(Self::W64),
            _ => Err(Refusal::Spelling {
                kind: "pointer width (16, 32, or 64)",
                text: bits.to_string(),
            }),
        }
    }
}

impl From<PointerWidth> for u8 {
    fn from(width: PointerWidth) -> Self {
        match width {
            PointerWidth::W16 => 16,
            PointerWidth::W32 => 32,
            PointerWidth::W64 => 64,
        }
    }
}

impl fmt::Display for PointerWidth {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}-bit", u8::from(*self))
    }
}

/// The build a question is asked about. Evidence checked under a
/// configuration with a fixed pointer width applies only to that width.
#[derive(Debug, Clone, Copy, Default, PartialEq, Eq)]
pub struct Target {
    /// `None` asks about whatever width each piece of evidence covers.
    pub pointer_width: Option<PointerWidth>,
}

/// A tool pinned by source commit and binary digest.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ToolPin {
    /// Source commit the binary was built from.
    pub commit: Revision,
    /// Digest of the binary.
    pub sha256: Sha256,
    /// The Rust toolchain the tool drives, if any.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rustc: Option<String>,
    /// Digest of the driver executable beside the tool, if it has one: Charon
    /// runs `charon-driver` from its own directory.
    #[serde(
        default,
        rename = "driver-sha256",
        skip_serializing_if = "Option::is_none"
    )]
    pub driver_sha256: Option<Sha256>,
}

/// Tools and target properties under which evidence is checked.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
pub struct Configuration {
    /// Identifier.
    pub id: ConfigurationId,
    /// Exact Lean version, such as `4.31.0`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lean: Option<String>,
    /// Commit of the Aeneas Lean library the host Lean workspace resolves.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub lean_library: Option<Revision>,
    /// The Aeneas translator.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub aeneas: Option<ToolPin>,
    /// The Charon front end, with its pinned Rust toolchain.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub charon: Option<ToolPin>,
    /// Exact Kani version, such as `0.62.0`.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub kani: Option<String>,
    /// The only pointer width this configuration's evidence covers.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub pointer_width: Option<PointerWidth>,
}

impl Configuration {
    /// Whether evidence under this configuration applies to `target`.
    #[must_use]
    pub fn covers(&self, target: Target) -> bool {
        match (self.pointer_width, target.pointer_width) {
            (Some(fixed), Some(asked)) => fixed == asked,
            _ => true,
        }
    }
}

/// Rust edition used to compile staged sources.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum Edition {
    /// Rust 2021.
    #[serde(rename = "2021")]
    E2021,
    /// Rust 2024.
    #[serde(rename = "2024")]
    E2024,
}

impl Edition {
    /// The `--edition` argument.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::E2021 => "2021",
            Self::E2024 => "2024",
        }
    }
}

/// Kani on one pinned file, compiled alone as a crate root.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct KaniCheck {
    /// Pinned file holding the code and the harness.
    pub file: RelPath,
    /// Harness function.
    pub harness: RustIdent,
}

/// Charon and Aeneas on pinned files staged verbatim under a generated crate
/// root, producing `<module>.Types` and `<module>.Funs` under [`LEAN_ROOT`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields, rename_all = "kebab-case")]
pub struct TranslationCheck {
    /// Crate name, so generated names match the pinned crate.
    #[serde(rename = "crate")]
    pub crate_name: RustIdent,
    /// Edition for the staged crate.
    pub edition: Edition,
    /// Pinned files, each under `src/`.
    pub files: Vec<RelPath>,
    /// Extraction roots, each `crate::...`.
    pub start: Vec<RustPath>,
    /// Lean module prefix of the generated files.
    pub module: LeanModule,
}

impl TranslationCheck {
    /// The two generated modules.
    #[must_use]
    pub fn outputs(&self) -> [LeanModule; 2] {
        ["Types", "Funs"].map(|leaf| self.module.child(leaf))
    }
}

/// Lean on Merci modules in order, then the axioms of each named theorem.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LeanCheck {
    /// Modules under [`LEAN_ROOT`], each after the modules it imports.
    pub modules: Vec<LeanModule>,
    /// Theorems whose axioms decide the outcome.
    #[serde(default)]
    pub theorems: Vec<LeanName>,
}

/// What a piece of evidence runs.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "checker", rename_all = "kebab-case")]
pub enum Check {
    /// Bounded model checking of the pinned implementation.
    Kani(KaniCheck),
    /// Regeneration of a model from the pinned implementation.
    Translation(TranslationCheck),
    /// Kernel checking of Merci's Lean modules.
    Lean(LeanCheck),
}

impl Check {
    /// Short name of the checker.
    #[must_use]
    pub const fn checker(&self) -> &'static str {
        match self {
            Self::Kani(_) => "kani",
            Self::Translation(_) => "translation",
            Self::Lean(_) => "lean",
        }
    }
}

fn lean_file(module: &LeanModule) -> Artifact {
    let path = format!("{LEAN_ROOT}/{}", module.file());
    Artifact::Merci(RelPath::new(&path).expect("a module file is a relative path"))
}

/// A check, the configuration it runs under, and the trust it adds.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
// No `deny_unknown_fields` here: serde does not support it with `flatten`.
// Each check variant denies unknown fields instead, and it receives every
// field this struct does not name.
pub struct Evidence {
    /// Identifier.
    pub id: EvidenceId,
    /// What this evidence establishes, in a sentence.
    pub summary: String,
    /// Tools and target.
    pub configuration: ConfigurationId,
    /// Premises of trusting this checker's verdict.
    #[serde(default)]
    pub assumes: Vec<AssumptionId>,
    /// The check.
    #[serde(flatten)]
    pub check: Check,
}

impl Evidence {
    /// Every file the check reads.
    #[must_use]
    pub fn inputs(&self) -> BTreeSet<Artifact> {
        match &self.check {
            Check::Kani(kani) => BTreeSet::from([Artifact::Pinned(kani.file.clone())]),
            Check::Translation(translation) => translation
                .files
                .iter()
                .cloned()
                .map(Artifact::Pinned)
                .collect(),
            Check::Lean(lean) => lean.modules.iter().map(lean_file).collect(),
        }
    }

    /// Every committed file the check produces.
    #[must_use]
    pub fn outputs(&self) -> BTreeSet<Artifact> {
        match &self.check {
            Check::Translation(translation) => {
                translation.outputs().iter().map(lean_file).collect()
            }
            Check::Kani(_) | Check::Lean(_) => BTreeSet::new(),
        }
    }

    /// Digest of this definition together with its configuration. A record
    /// made under another definition is stale.
    #[must_use]
    pub fn definition(&self, configuration: &Configuration) -> Sha256 {
        let value = serde_json::json!({ "evidence": self, "configuration": configuration });
        let mut canonical = String::new();
        write_canonical(&value, &mut canonical);
        Sha256::of(canonical.as_bytes())
    }
}

/// Compact JSON with object keys in byte order at every level.
///
/// `serde_json::Value::to_string` keeps the map's own order, which is sorted
/// or insertion order depending on whether any crate in the build enables
/// serde_json's `preserve_order`. A digest must not depend on that.
pub fn write_canonical(value: &serde_json::Value, out: &mut String) {
    use serde_json::Value;
    match value {
        Value::Object(map) => {
            let mut entries: Vec<_> = map.iter().collect();
            entries.sort_by_key(|(key, _)| *key);
            out.push('{');
            for (index, (key, item)) in entries.into_iter().enumerate() {
                if index > 0 {
                    out.push(',');
                }
                out.push_str(&Value::String(key.clone()).to_string());
                out.push(':');
                write_canonical(item, out);
            }
            out.push('}');
        }
        Value::Array(items) => {
            out.push('[');
            for (index, item) in items.iter().enumerate() {
                if index > 0 {
                    out.push(',');
                }
                write_canonical(item, out);
            }
            out.push(']');
        }
        scalar => out.push_str(&scalar.to_string()),
    }
}

/// What kind of trust an assumption asks for.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum AssumptionKind {
    /// A translator preserves the semantics a theorem depends on.
    Translation,
    /// A checker's verdict is sound.
    Checker,
    /// A library model conforms to the library.
    Library,
    /// A property of the target platform or toolchain.
    Platform,
    /// A harness or statement covers what the claim says.
    Coverage,
}

impl AssumptionKind {
    /// Lowercase name.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Translation => "translation",
            Self::Checker => "checker",
            Self::Library => "library",
            Self::Platform => "platform",
            Self::Coverage => "coverage",
        }
    }
}

/// A premise no checker in this project discharges.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Assumption {
    /// Identifier.
    pub id: AssumptionId,
    /// Kind of trust.
    pub kind: AssumptionKind,
    /// The premise.
    pub statement: String,
}

/// The kind of software unit a component is.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ComponentKind {
    /// A crate of the pinned project.
    Crate,
    /// A module.
    Module,
    /// A function.
    Function,
    /// A crate the project depends on, resolved by its lock file.
    External,
}

impl ComponentKind {
    /// Lowercase name.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Crate => "crate",
            Self::Module => "module",
            Self::Function => "function",
            Self::External => "external",
        }
    }
}

/// A unit of software and its software edges.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Component {
    /// Identifier.
    pub id: ComponentId,
    /// Kind of unit.
    pub kind: ComponentKind,
    /// Rust path of a module or function; crate name otherwise.
    pub item: RustPath,
    /// Pinned file that defines it.
    pub file: Option<RelPath>,
    /// Text that must occur in `file` at the pinned revision.
    pub anchor: Option<String>,
    /// Software edges: units this one calls, imports, or links.
    pub uses: Vec<ComponentId>,
    /// Proof edges: claims about used units that this unit depends on.
    pub relies: Vec<ClaimId>,
}

/// A Lean definition that models a component.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Model {
    /// Identifier.
    pub id: ModelId,
    /// The modelling declaration.
    pub declaration: LeanName,
    /// The module that defines it, under [`LEAN_ROOT`].
    pub module: LeanModule,
}

/// How a correspondence is established.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum CorrespondenceMethod {
    /// The model is what a pinned translator produces from the pinned
    /// source, and this translation evidence reproduces it.
    Generated(EvidenceId),
    /// Nothing links the model to the code yet. The obligation states what
    /// must be shown; until then the model's theorems stay on the model.
    Open(String),
}

/// A link from a component to a model. A refinement proof between two
/// models would be a further method.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Correspondence {
    /// Identifier.
    pub id: CorrespondenceId,
    /// The implementation.
    pub component: ComponentId,
    /// The model.
    pub model: ModelId,
    /// How the link is established.
    pub method: CorrespondenceMethod,
    /// Premises of trusting the link.
    pub assumes: Vec<AssumptionId>,
}

impl Correspondence {
    /// The evidence that establishes the link, if any.
    #[must_use]
    pub const fn evidence(&self) -> Option<&EvidenceId> {
        match &self.method {
            CorrespondenceMethod::Generated(evidence) => Some(evidence),
            CorrespondenceMethod::Open(_) => None,
        }
    }
}

/// A way an implementation claim is checked.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ImplementationSupport {
    /// A checker ran on the implementation itself.
    Checked(EvidenceId),
    /// A claim about a model, carried over by a correspondence.
    ViaModel {
        /// The model claim.
        claim: ClaimId,
        /// The correspondence from this component to that model.
        correspondence: CorrespondenceId,
    },
}

/// A Lean theorem checked by Lean evidence.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ModelSupport {
    /// The Lean evidence.
    pub evidence: EvidenceId,
    /// The theorem.
    pub theorem: LeanName,
}

/// What a claim is about, and how it is checked. The two variants keep
/// model evidence from supporting an implementation directly.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Subject {
    /// A claim about pinned code.
    Implementation {
        /// The component.
        component: ComponentId,
        /// Ways it is checked.
        supports: Vec<ImplementationSupport>,
    },
    /// A claim about a Lean model.
    Model {
        /// The model.
        model: ModelId,
        /// Theorems that check it.
        supports: Vec<ModelSupport>,
    },
}

/// A statement, its subject, and what it rests on.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Claim {
    /// Identifier.
    pub id: ClaimId,
    /// The statement.
    pub statement: String,
    /// Subject and supports.
    pub subject: Subject,
    /// Proof edges: claims this claim's argument uses.
    pub premises: Vec<ClaimId>,
    /// Premises of scope that hold for every support.
    pub assumes: Vec<AssumptionId>,
}

/// A validated project at one pin.
#[derive(Debug, Clone)]
pub struct Project {
    /// Identifier.
    pub id: ProjectId,
    /// Display name.
    pub name: String,
    /// What the project is, in a sentence.
    pub summary: String,
    /// Who may read it. Only public projects reach the static site.
    pub visibility: Visibility,
    /// The project's Marcellus workspace, an `https` URL.
    pub workspace: Option<String>,
    /// The directory beside the repository that holds the project's clone;
    /// the project id unless the manifest names another.
    pub checkout: String,
    /// The pinned revision.
    pub pin: Pin,
    configurations: Table<ConfigurationId, Configuration>,
    components: Table<ComponentId, Component>,
    models: Table<ModelId, Model>,
    assumptions: Table<AssumptionId, Assumption>,
    evidence: Table<EvidenceId, Evidence>,
    correspondences: Table<CorrespondenceId, Correspondence>,
    claims: Table<ClaimId, Claim>,
}

mod raw {
    //! The manifest as written, before any cross-reference is checked.

    use serde::Deserialize;

    use super::{Assumption, ComponentKind, Configuration, Evidence, Model, ProjectId, RelPath};
    use crate::{
        AssumptionId, ClaimId, ComponentId, CorrespondenceId, EvidenceId, LeanName, ModelId,
    };

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Manifest {
        pub project: Header,
        #[serde(default, rename = "configuration")]
        pub configurations: Vec<Configuration>,
        #[serde(default, rename = "component")]
        pub components: Vec<Component>,
        #[serde(default, rename = "model")]
        pub models: Vec<Model>,
        #[serde(default, rename = "assumption")]
        pub assumptions: Vec<Assumption>,
        #[serde(default)]
        pub evidence: Vec<Evidence>,
        #[serde(default, rename = "correspondence")]
        pub correspondences: Vec<Correspondence>,
        #[serde(default, rename = "claim")]
        pub claims: Vec<Claim>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Header {
        pub id: ProjectId,
        pub name: String,
        pub summary: String,
        pub origin: String,
        #[serde(default)]
        pub visibility: super::Visibility,
        pub workspace: Option<String>,
        pub checkout: Option<String>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Component {
        pub id: ComponentId,
        pub kind: ComponentKind,
        pub item: String,
        pub file: Option<RelPath>,
        pub anchor: Option<String>,
        #[serde(default)]
        pub uses: Vec<ComponentId>,
        #[serde(default)]
        pub relies: Vec<ClaimId>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Correspondence {
        pub id: CorrespondenceId,
        pub component: ComponentId,
        pub model: ModelId,
        pub method: Method,
        pub evidence: Option<EvidenceId>,
        pub obligation: Option<String>,
        #[serde(default)]
        pub assumes: Vec<AssumptionId>,
    }

    #[derive(Deserialize)]
    #[serde(rename_all = "kebab-case")]
    pub enum Method {
        Generated,
        Open,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Claim {
        pub id: ClaimId,
        pub statement: String,
        pub component: Option<ComponentId>,
        pub model: Option<ModelId>,
        #[serde(default)]
        pub supports: Vec<Support>,
        #[serde(default)]
        pub premises: Vec<ClaimId>,
        #[serde(default)]
        pub assumes: Vec<AssumptionId>,
    }

    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    pub struct Support {
        pub evidence: Option<EvidenceId>,
        pub theorem: Option<LeanName>,
        pub claim: Option<ClaimId>,
        pub correspondence: Option<CorrespondenceId>,
    }
}

fn text(at: impl fmt::Display, field: &str, value: &str, required: bool) -> Result<(), Refusal> {
    if required && value.trim().is_empty() {
        return Err(Refusal::rule(at, format!("{field} is empty")));
    }
    if value.len() > MAX_TEXT || value.chars().any(|c| c.is_control() && c != '\n') {
        return Err(Refusal::rule(
            at,
            format!("{field} must be at most {MAX_TEXT} bytes without control characters"),
        ));
    }
    Ok(())
}

/// One plain directory name: ASCII letters, digits, `.`, `_`, or `-`, not
/// starting with `.`, at most 100 bytes.
fn directory_name(at: impl fmt::Display, field: &str, value: &str) -> Result<(), Refusal> {
    let valid = !value.is_empty()
        && value.len() <= 100
        && !value.starts_with('.')
        && value
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'.' | b'_' | b'-'));
    if valid {
        Ok(())
    } else {
        Err(Refusal::rule(
            at,
            format!("{field} must be one directory name of letters, digits, ., _, or -"),
        ))
    }
}

/// An absolute `https` URL of printable ASCII without spaces, quotes, angle
/// brackets, a query, or a fragment, so it is safe to place in a page as
/// written and a revision query can follow it.
fn web_url(at: impl fmt::Display, field: &str, value: &str) -> Result<(), Refusal> {
    let valid = value.len() <= 512
        && value
            .strip_prefix("https://")
            .is_some_and(|rest| !rest.is_empty() && !rest.starts_with('/'))
        && value.bytes().all(|byte| {
            byte.is_ascii_graphic()
                && !matches!(
                    byte,
                    b'"' | b'\'' | b'<' | b'>' | b'`' | b'\\' | b'?' | b'#'
                )
        });
    if valid {
        Ok(())
    } else {
        Err(Refusal::rule(
            at,
            format!("{field} must be an https URL of at most 512 printable bytes"),
        ))
    }
}

fn version(at: impl fmt::Display, field: &str, value: &str) -> Result<(), Refusal> {
    let valid = !value.is_empty()
        && value.len() <= 64
        && value
            .bytes()
            .all(|byte| byte.is_ascii_alphanumeric() || matches!(byte, b'.' | b'-' | b'+'));
    if valid {
        Ok(())
    } else {
        Err(Refusal::rule(
            at,
            format!("{field} {value:?} is not a version"),
        ))
    }
}

impl Project {
    /// The checkout directory a manifest names, or its project id.
    ///
    /// # Errors
    ///
    /// Refuses a manifest that does not parse or a name that is not one
    /// plain directory.
    pub fn checkout_name(manifest: &str) -> Result<String, Refusal> {
        let raw: raw::Manifest = toml::from_str(manifest).map_err(|error| Refusal::Syntax {
            document: "manifest",
            message: error.to_string(),
        })?;
        let at = format!("project {}", raw.project.id);
        let name = raw
            .project
            .checkout
            .unwrap_or_else(|| raw.project.id.to_string());
        directory_name(&at, "checkout", &name)?;
        Ok(name)
    }

    /// The identifier and origin a manifest declares, after a full parse.
    /// Used to make the first pin, before [`Project::new`] can run.
    ///
    /// # Errors
    ///
    /// Refuses a manifest that does not parse.
    pub fn header(manifest: &str) -> Result<(ProjectId, String), Refusal> {
        let raw: raw::Manifest = toml::from_str(manifest).map_err(|error| Refusal::Syntax {
            document: "manifest",
            message: error.to_string(),
        })?;
        Ok((raw.project.id, raw.project.origin))
    }

    /// Parses `manifest` and validates it against `pin`.
    ///
    /// # Errors
    ///
    /// Returns the first violation found: a syntax error, an invalid
    /// spelling, a duplicate or dangling identifier, or a broken rule.
    pub fn new(manifest: &str, pin: Pin) -> Result<Self, Refusal> {
        let raw: raw::Manifest = toml::from_str(manifest).map_err(|error| Refusal::Syntax {
            document: "manifest",
            message: error.to_string(),
        })?;
        let header = raw.project;
        let at = format!("project {}", header.id);
        text(&at, "name", &header.name, true)?;
        text(&at, "summary", &header.summary, true)?;
        text(&at, "origin", &header.origin, true)?;
        if let Some(workspace) = &header.workspace {
            web_url(&at, "workspace", workspace)?;
        }
        let checkout = header.checkout.unwrap_or_else(|| header.id.to_string());
        directory_name(&at, "checkout", &checkout)?;
        if pin.project != header.id {
            return Err(Refusal::rule(
                &at,
                format!("pin is for project {}", pin.project),
            ));
        }
        if pin.origin != header.origin {
            return Err(Refusal::rule(
                &at,
                "pin origin differs from the manifest origin",
            ));
        }

        let configurations = Table::build("configuration", raw.configurations, |item| &item.id)?;
        for configuration in &configurations.items {
            let at = format!("configuration {}", configuration.id);
            for (field, value) in [("lean", &configuration.lean), ("kani", &configuration.kani)] {
                if let Some(value) = value {
                    version(&at, field, value)?;
                }
            }
            for (field, tool) in [
                ("aeneas", &configuration.aeneas),
                ("charon", &configuration.charon),
            ] {
                if let Some(rustc) = tool.as_ref().and_then(|tool| tool.rustc.as_ref()) {
                    version(&at, &format!("{field}.rustc"), rustc)?;
                }
            }
        }
        let assumptions = Table::build("assumption", raw.assumptions, |item| &item.id)?;
        for assumption in &assumptions.items {
            text(
                format!("assumption {}", assumption.id),
                "statement",
                &assumption.statement,
                true,
            )?;
        }
        let models = Table::build("model", raw.models, |item| &item.id)?;
        let evidence = Table::build("evidence", raw.evidence, |item| &item.id)?;
        let components = Table::build(
            "component",
            raw.components
                .into_iter()
                .map(|component| validate_component(component, &pin))
                .collect::<Result<_, _>>()?,
            |item: &Component| &item.id,
        )?;
        let correspondences = Table::build(
            "correspondence",
            raw.correspondences
                .into_iter()
                .map(|correspondence| {
                    let at = format!("correspondence {}", correspondence.id);
                    let method = match (correspondence.method, correspondence.evidence, correspondence.obligation) {
                        (raw::Method::Generated, Some(evidence), None) => CorrespondenceMethod::Generated(evidence),
                        (raw::Method::Open, None, Some(obligation)) => {
                            text(&at, "obligation", &obligation, true)?;
                            CorrespondenceMethod::Open(obligation)
                        }
                        _ => {
                            return Err(Refusal::rule(
                                &at,
                                "a generated correspondence names its evidence; an open one states its obligation",
                            ));
                        }
                    };
                    Ok(Correspondence {
                        id: correspondence.id,
                        component: correspondence.component,
                        model: correspondence.model,
                        method,
                        assumes: correspondence.assumes,
                    })
                })
                .collect::<Result<_, _>>()?,
            |item| &item.id,
        )?;
        let claims = Table::build(
            "claim",
            raw.claims
                .into_iter()
                .map(shape_claim)
                .collect::<Result<_, _>>()?,
            |item: &Claim| &item.id,
        )?;

        let project = Self {
            id: header.id,
            name: header.name,
            summary: header.summary,
            visibility: header.visibility,
            workspace: header.workspace,
            checkout,
            pin,
            configurations,
            components,
            models,
            assumptions,
            evidence,
            correspondences,
            claims,
        };
        project.check_evidence()?;
        project.check_components()?;
        project.check_correspondences()?;
        project.check_claims()?;
        Ok(project)
    }

    fn assumed(&self, at: &str, assumes: &[AssumptionId]) -> Result<(), Refusal> {
        assumes
            .iter()
            .find(|id| !self.assumptions.contains(id))
            .map_or(Ok(()), |id| Err(Refusal::unknown(at, "assumption", id)))
    }

    fn pinned(&self, at: &str, path: &RelPath) -> Result<(), Refusal> {
        if self.pin.files.contains_key(path) {
            Ok(())
        } else {
            Err(Refusal::rule(
                at,
                format!("{path} is not a file at the pinned revision"),
            ))
        }
    }

    fn check_evidence(&self) -> Result<(), Refusal> {
        for evidence in &self.evidence.items {
            let at = format!("evidence {}", evidence.id);
            text(&at, "summary", &evidence.summary, true)?;
            self.assumed(&at, &evidence.assumes)?;
            let configuration = self
                .configurations
                .get(&evidence.configuration)
                .ok_or_else(|| Refusal::unknown(&at, "configuration", &evidence.configuration))?;
            let missing = match &evidence.check {
                Check::Kani(kani) => {
                    self.pinned(&at, &kani.file)?;
                    // Kani checks one concrete target, so its evidence covers one width.
                    if configuration.kani.is_none() {
                        Some("kani")
                    } else {
                        configuration
                            .pointer_width
                            .is_none()
                            .then_some("pointer-width")
                    }
                }
                Check::Translation(translation) => {
                    if translation.files.is_empty() || translation.start.is_empty() {
                        return Err(Refusal::rule(
                            &at,
                            "a translation names files and start roots",
                        ));
                    }
                    for file in &translation.files {
                        self.pinned(&at, file)?;
                        if !file.as_str().starts_with("src/") || !file.as_str().ends_with(".rs") {
                            return Err(Refusal::rule(
                                &at,
                                format!("{file} is not a Rust file under src/"),
                            ));
                        }
                    }
                    if let Some(root) = translation
                        .start
                        .iter()
                        .find(|root| !root.as_str().starts_with("crate::"))
                    {
                        return Err(Refusal::rule(
                            &at,
                            format!("start root {root} is not under crate::"),
                        ));
                    }
                    if configuration.charon.as_ref().is_none_or(|charon| {
                        charon.rustc.is_none() || charon.driver_sha256.is_none()
                    }) {
                        Some("charon with rustc and driver-sha256")
                    } else if configuration.aeneas.is_none() {
                        Some("aeneas")
                    } else {
                        // Charon extracts for the host target, whose `cfg` choices the
                        // model inherits, so the model speaks for that width only.
                        configuration
                            .pointer_width
                            .is_none()
                            .then_some("pointer-width")
                    }
                }
                Check::Lean(lean) => {
                    if lean.modules.is_empty() {
                        return Err(Refusal::rule(&at, "a Lean check names at least one module"));
                    }
                    let distinct: BTreeSet<_> = lean.modules.iter().collect();
                    if distinct.len() != lean.modules.len() {
                        return Err(Refusal::rule(&at, "a Lean module is listed twice"));
                    }
                    if configuration.lean.is_none() {
                        Some("lean")
                    } else {
                        configuration
                            .lean_library
                            .is_none()
                            .then_some("lean-library")
                    }
                }
            };
            if let Some(tool) = missing {
                return Err(Refusal::rule(
                    &at,
                    format!("configuration {} pins no {tool}", configuration.id),
                ));
            }
        }
        Ok(())
    }

    fn check_components(&self) -> Result<(), Refusal> {
        for component in &self.components.items {
            let at = format!("component {}", component.id);
            if let Some(file) = &component.file {
                self.pinned(&at, file)?;
            }
            for used in &component.uses {
                if !self.components.contains(used) {
                    return Err(Refusal::unknown(&at, "component", used));
                }
                if *used == component.id {
                    return Err(Refusal::rule(&at, "a component does not use itself"));
                }
            }
            let reach = self.uses_closure(&component.id);
            for relied in &component.relies {
                let claim = self
                    .claims
                    .get(relied)
                    .ok_or_else(|| Refusal::unknown(&at, "claim", relied))?;
                match &claim.subject {
                    Subject::Implementation {
                        component: about, ..
                    } if reach.contains(about) => {}
                    Subject::Implementation {
                        component: about, ..
                    } => {
                        return Err(Refusal::rule(
                            &at,
                            format!("relies on {relied}, about {about}, which it does not use"),
                        ));
                    }
                    Subject::Model { .. } => {
                        return Err(Refusal::rule(
                            &at,
                            format!(
                                "relies on model claim {relied}; rely on the implementation claim it supports"
                            ),
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    fn check_correspondences(&self) -> Result<(), Refusal> {
        for correspondence in &self.correspondences.items {
            let at = format!("correspondence {}", correspondence.id);
            self.assumed(&at, &correspondence.assumes)?;
            let component = self
                .components
                .get(&correspondence.component)
                .ok_or_else(|| Refusal::unknown(&at, "component", &correspondence.component))?;
            let model = self
                .models
                .get(&correspondence.model)
                .ok_or_else(|| Refusal::unknown(&at, "model", &correspondence.model))?;
            let CorrespondenceMethod::Generated(evidence) = &correspondence.method else {
                continue;
            };
            let evidence = self
                .evidence
                .get(evidence)
                .ok_or_else(|| Refusal::unknown(&at, "evidence", evidence))?;
            let Check::Translation(translation) = &evidence.check else {
                return Err(Refusal::rule(
                    &at,
                    format!("{} is not a translation", evidence.id),
                ));
            };
            if !matches!(
                component.kind,
                ComponentKind::Function | ComponentKind::Module
            ) {
                return Err(Refusal::rule(
                    &at,
                    "only a function or module is translated",
                ));
            }
            let staged = component
                .file
                .as_ref()
                .is_some_and(|file| translation.files.contains(file));
            if !staged {
                return Err(Refusal::rule(
                    &at,
                    format!(
                        "{} does not stage the file of {}",
                        evidence.id, component.id
                    ),
                ));
            }
            let root = component.item.crate_relative();
            if !translation.start.iter().any(|start| start.as_str() == root) {
                return Err(Refusal::rule(
                    &at,
                    format!("{} does not start from {root}", evidence.id),
                ));
            }
            if !translation.outputs().contains(&model.module) {
                return Err(Refusal::rule(
                    &at,
                    format!("{} does not generate {}", evidence.id, model.module),
                ));
            }
            // Aeneas names a function by its crate-qualified path with `.` for
            // `::`, so the model is exactly the component's translation, not
            // another function generated into the same module.
            let generated = component.item.as_str().replace("::", ".");
            if model.declaration.as_str() != generated
                || !component
                    .item
                    .as_str()
                    .starts_with(&format!("{}::", translation.crate_name))
            {
                return Err(Refusal::rule(
                    &at,
                    format!(
                        "{} translates {} to {generated}, not {}",
                        evidence.id, component.id, model.declaration
                    ),
                ));
            }
        }
        Ok(())
    }

    fn check_claims(&self) -> Result<(), Refusal> {
        for claim in &self.claims.items {
            let at = format!("claim {}", claim.id);
            text(&at, "statement", &claim.statement, true)?;
            self.assumed(&at, &claim.assumes)?;
            match &claim.subject {
                Subject::Implementation {
                    component,
                    supports,
                } => {
                    let unit = self
                        .components
                        .get(component)
                        .ok_or_else(|| Refusal::unknown(&at, "component", component))?;
                    for support in supports {
                        self.check_implementation_support(&at, unit, support)?;
                    }
                    let reach = self.uses_closure(component);
                    for premise in &claim.premises {
                        match self.claims.get(premise).map(|premise| &premise.subject) {
                            None => return Err(Refusal::unknown(&at, "claim", premise)),
                            Some(Subject::Implementation {
                                component: about, ..
                            }) if reach.contains(about) => {}
                            Some(Subject::Implementation {
                                component: about, ..
                            }) => {
                                return Err(Refusal::rule(
                                    &at,
                                    format!(
                                        "premise {premise} is about {about}, which {component} does not use"
                                    ),
                                ));
                            }
                            Some(Subject::Model { .. }) => {
                                return Err(Refusal::rule(
                                    &at,
                                    format!(
                                        "premise {premise} is about a model; carry it over with a correspondence"
                                    ),
                                ));
                            }
                        }
                    }
                }
                Subject::Model { model, supports } => {
                    let model = self
                        .models
                        .get(model)
                        .ok_or_else(|| Refusal::unknown(&at, "model", model))?;
                    for support in supports {
                        let evidence = self
                            .evidence
                            .get(&support.evidence)
                            .ok_or_else(|| Refusal::unknown(&at, "evidence", &support.evidence))?;
                        let Check::Lean(lean) = &evidence.check else {
                            return Err(Refusal::rule(
                                &at,
                                format!(
                                    "a model claim needs Lean evidence, not {}",
                                    evidence.check.checker()
                                ),
                            ));
                        };
                        if !lean.theorems.contains(&support.theorem) {
                            return Err(Refusal::rule(
                                &at,
                                format!("{} does not check {}", evidence.id, support.theorem),
                            ));
                        }
                        if !lean.modules.contains(&model.module) {
                            return Err(Refusal::rule(
                                &at,
                                format!("{} does not compile {}", evidence.id, model.module),
                            ));
                        }
                    }
                    for premise in &claim.premises {
                        match self.claims.get(premise).map(|premise| &premise.subject) {
                            None => return Err(Refusal::unknown(&at, "claim", premise)),
                            Some(Subject::Model { .. }) => {}
                            Some(Subject::Implementation { .. }) => {
                                return Err(Refusal::rule(
                                    &at,
                                    format!(
                                        "premise {premise} is about an implementation, not a model"
                                    ),
                                ));
                            }
                        }
                    }
                }
            }
        }
        self.check_premise_cycles()
    }

    fn check_implementation_support(
        &self,
        at: &str,
        component: &Component,
        support: &ImplementationSupport,
    ) -> Result<(), Refusal> {
        match support {
            ImplementationSupport::Checked(id) => {
                let evidence = self
                    .evidence
                    .get(id)
                    .ok_or_else(|| Refusal::unknown(at, "evidence", id))?;
                let Check::Kani(kani) = &evidence.check else {
                    return Err(Refusal::rule(
                        at,
                        format!(
                            "{id} checks {}, not the implementation; use a model claim and a correspondence",
                            evidence.check.checker()
                        ),
                    ));
                };
                if component.file.as_ref() != Some(&kani.file) {
                    return Err(Refusal::rule(
                        at,
                        format!(
                            "{id} checks {}, not the file of {}",
                            kani.file, component.id
                        ),
                    ));
                }
            }
            ImplementationSupport::ViaModel {
                claim,
                correspondence,
            } => {
                let link = self
                    .correspondences
                    .get(correspondence)
                    .ok_or_else(|| Refusal::unknown(at, "correspondence", correspondence))?;
                let Some(Subject::Model { model, .. }) =
                    self.claims.get(claim).map(|claim| &claim.subject)
                else {
                    return Err(Refusal::rule(at, format!("{claim} is not a model claim")));
                };
                if link.component != component.id || link.model != *model {
                    return Err(Refusal::rule(
                        at,
                        format!(
                            "{correspondence} links {} to {}, not {} to {model}",
                            link.component, link.model, component.id
                        ),
                    ));
                }
            }
        }
        Ok(())
    }

    fn check_premise_cycles(&self) -> Result<(), Refusal> {
        // Depth-first search with colors: 1 on the stack, 2 finished.
        let mut color: BTreeMap<&ClaimId, u8> = BTreeMap::new();
        for root in &self.claims.items {
            if color.contains_key(&root.id) {
                continue;
            }
            let mut stack = vec![(&root.id, 0usize)];
            color.insert(&root.id, 1);
            while let Some((id, next)) = stack.pop() {
                let premises = &self.claims.get(id).expect("validated").premises;
                if let Some(premise) = premises.get(next) {
                    stack.push((id, next + 1));
                    match color.get(premise) {
                        Some(1) => {
                            return Err(Refusal::rule(
                                format!("claim {id}"),
                                format!("premise {premise} closes a cycle"),
                            ));
                        }
                        Some(_) => {}
                        None => {
                            color.insert(premise, 1);
                            stack.push((premise, 0));
                        }
                    }
                } else {
                    color.insert(id, 2);
                }
            }
        }
        Ok(())
    }

    /// `component` and every component it reaches by software edges.
    #[must_use]
    pub fn uses_closure(&self, component: &ComponentId) -> BTreeSet<ComponentId> {
        let mut reach = BTreeSet::from([component.clone()]);
        let mut pending = vec![component];
        while let Some(id) = pending.pop() {
            for used in self.components.get(id).map_or(&[][..], |unit| &unit.uses) {
                if reach.insert(used.clone()) {
                    pending.push(used);
                }
            }
        }
        reach
    }

    /// Configurations in manifest order.
    pub fn configurations(&self) -> impl Iterator<Item = &Configuration> {
        self.configurations.items.iter()
    }

    /// Components in manifest order.
    pub fn components(&self) -> impl Iterator<Item = &Component> {
        self.components.items.iter()
    }

    /// Models in manifest order.
    pub fn models(&self) -> impl Iterator<Item = &Model> {
        self.models.items.iter()
    }

    /// Assumptions in manifest order.
    pub fn assumptions(&self) -> impl Iterator<Item = &Assumption> {
        self.assumptions.items.iter()
    }

    /// Evidence in manifest order.
    pub fn evidence(&self) -> impl Iterator<Item = &Evidence> {
        self.evidence.items.iter()
    }

    /// Correspondences in manifest order.
    pub fn correspondences(&self) -> impl Iterator<Item = &Correspondence> {
        self.correspondences.items.iter()
    }

    /// Claims in manifest order.
    pub fn claims(&self) -> impl Iterator<Item = &Claim> {
        self.claims.items.iter()
    }

    /// One configuration.
    #[must_use]
    pub fn configuration(&self, id: &ConfigurationId) -> Option<&Configuration> {
        self.configurations.get(id)
    }

    /// One component.
    #[must_use]
    pub fn component(&self, id: &ComponentId) -> Option<&Component> {
        self.components.get(id)
    }

    /// One model.
    #[must_use]
    pub fn model(&self, id: &ModelId) -> Option<&Model> {
        self.models.get(id)
    }

    /// One assumption.
    #[must_use]
    pub fn assumption(&self, id: &AssumptionId) -> Option<&Assumption> {
        self.assumptions.get(id)
    }

    /// One piece of evidence.
    #[must_use]
    pub fn evidence_item(&self, id: &EvidenceId) -> Option<&Evidence> {
        self.evidence.get(id)
    }

    /// One correspondence.
    #[must_use]
    pub fn correspondence(&self, id: &CorrespondenceId) -> Option<&Correspondence> {
        self.correspondences.get(id)
    }

    /// One claim.
    #[must_use]
    pub fn claim(&self, id: &ClaimId) -> Option<&Claim> {
        self.claims.get(id)
    }

    /// The definition digest of one piece of evidence under its configuration.
    #[must_use]
    pub fn definition(&self, evidence: &Evidence) -> Sha256 {
        let configuration = self
            .configurations
            .get(&evidence.configuration)
            .expect("validated configuration");
        evidence.definition(configuration)
    }
}

fn validate_component(component: raw::Component, pin: &Pin) -> Result<Component, Refusal> {
    let at = format!("component {}", component.id);
    let item = match component.kind {
        ComponentKind::Module | ComponentKind::Function => RustPath::new(&component.item)?,
        ComponentKind::Crate | ComponentKind::External => {
            RustIdent::new(&component.item)?;
            RustPath::new(&component.item)?
        }
    };
    if let Some(anchor) = &component.anchor {
        if component.file.is_none() {
            return Err(Refusal::rule(&at, "an anchor needs a file"));
        }
        if anchor.is_empty() || anchor.len() > 200 || anchor.contains('\n') {
            return Err(Refusal::rule(
                &at,
                "an anchor is one non-empty line of at most 200 bytes",
            ));
        }
    }
    if let Some(file) = &component.file
        && !pin.files.contains_key(file)
    {
        return Err(Refusal::rule(
            &at,
            format!("{file} is not a file at the pinned revision"),
        ));
    }
    Ok(Component {
        id: component.id,
        kind: component.kind,
        item,
        file: component.file,
        anchor: component.anchor,
        uses: component.uses,
        relies: component.relies,
    })
}

fn shape_claim(claim: raw::Claim) -> Result<Claim, Refusal> {
    let at = format!("claim {}", claim.id);
    let subject = match (claim.component, claim.model) {
        (Some(component), None) => Subject::Implementation {
            component,
            supports: claim
                .supports
                .into_iter()
                .map(|support| match support {
                    raw::Support {
                        evidence: Some(evidence),
                        theorem: None,
                        claim: None,
                        correspondence: None,
                    } => Ok(ImplementationSupport::Checked(evidence)),
                    raw::Support {
                        evidence: None,
                        theorem: None,
                        claim: Some(claim),
                        correspondence: Some(correspondence),
                    } => Ok(ImplementationSupport::ViaModel {
                        claim,
                        correspondence,
                    }),
                    _ => Err(Refusal::rule(
                        &at,
                        "an implementation support is {evidence} or {claim, correspondence}",
                    )),
                })
                .collect::<Result<_, _>>()?,
        },
        (None, Some(model)) => Subject::Model {
            model,
            supports: claim
                .supports
                .into_iter()
                .map(|support| match support {
                    raw::Support {
                        evidence: Some(evidence),
                        theorem: Some(theorem),
                        claim: None,
                        correspondence: None,
                    } => Ok(ModelSupport { evidence, theorem }),
                    _ => Err(Refusal::rule(&at, "a model support is {evidence, theorem}")),
                })
                .collect::<Result<_, _>>()?,
        },
        _ => {
            return Err(Refusal::rule(
                &at,
                "a claim names exactly one of component or model",
            ));
        }
    };
    Ok(Claim {
        id: claim.id,
        statement: claim.statement,
        subject,
        premises: claim.premises,
        assumes: claim.assumes,
    })
}

#[cfg(test)]
pub(crate) mod tests;
