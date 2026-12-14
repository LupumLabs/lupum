//! The minerva instantiation of the marcellus watch. Two posts, one
//! sentry, read-only over everything it guards.
//!
//! The capability gate (ruling R-159): the private `VersionVector`
//! representation stays one private field inside a closed module tree,
//! and every source line naming it is classified in
//! `proofs/MinervaExtract/capabilities.tsv`. The gate covers source text
//! as parsed; macro expansion and `cfg` resolution are out of scope, and
//! the tree test refuses the constructions that would need them. A
//! Charon-level capability query remains the recorded future
//! strengthening.
//!
//! The ledger sentry (the `ledger` module): the structured watch over
//! `ledger/claims.json`. It speaks six verdicts and no
//! essays: Drifted, Dangling, Stale, Unrenewed, Incoherent, Overclaim,
//! each naming a claim and a site. Every duty is decidable: recompute
//! every digest, resolve every reference, require declared defeaters,
//! couple every touchpoint change to a dated review renewal, and hold
//! the vocabulary law (gates audit, anchor, invalidate; gates never
//! prove). The sentry never repairs the ledger; it fails closed and
//! summons a session. R-160 states the gate's logical role; the same
//! sentence binds this module.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use merci::audit as marcellus;

const MODULE: &str = "src/metis/version_vector";
const REPRESENTATION: &str = "counters";
const MANIFEST: &str = include_str!("../../MinervaExtract/capabilities.tsv");
const DOT_SET_PRODUCERS: &str = include_str!("../../MinervaExtract/dot-set-producers.tsv");

fn minerva_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("proofs/native sits under proofs")
        .parent()
        .expect("proofs sits under the workspace root")
        .join("minerva")
}

fn module_dir() -> PathBuf {
    minerva_root().join(MODULE)
}

fn tree() -> marcellus::ModuleTree {
    match marcellus::load_module_tree(&module_dir()) {
        Ok(tree) => tree,
        Err(violations) => panic!(
            "the {MODULE} privacy cone is not closed:\n{}",
            violations.join("\n")
        ),
    }
}

/// rustc privacy is the gate's foundation, and privacy binds only safe
/// code: the crate must forbid unsafe unconditionally, or a union or
/// transmute elsewhere could forge a representation without ever
/// spelling the field.
#[test]
fn crate_forbids_unsafe_code() {
    let path = minerva_root().join("src/lib.rs");
    let source = std::fs::read_to_string(&path).expect("read src/lib.rs");
    let ast = marcellus::syn::parse_file(&source).expect("parse src/lib.rs");
    let forbids = ast
        .attrs
        .iter()
        .filter(|attribute| {
            attribute.path().is_ident("forbid")
                && attribute
                    .meta
                    .require_list()
                    .is_ok_and(|list| list.tokens.to_string() == "unsafe_code")
        })
        .count();
    assert_eq!(
        forbids, 1,
        "src/lib.rs must carry exactly one unconditional #![forbid(unsafe_code)]"
    );
}

/// The compiler's route into the audited directory is the whole ancestor
/// chain: `src/lib.rs` binds `metis` and `src/metis/mod.rs` binds
/// `version_vector`, each as one plain file module.
#[test]
fn parent_binding_is_the_audited_directory() {
    for (ancestor, binding) in [
        ("src/lib.rs", "metis"),
        ("src/metis/mod.rs", "version_vector"),
    ] {
        let path = minerva_root().join(ancestor);
        let source =
            std::fs::read_to_string(&path).unwrap_or_else(|error| panic!("{ancestor}: {error}"));
        let parent = marcellus::syn::parse_file(&source)
            .unwrap_or_else(|error| panic!("{ancestor}: {error}"));
        if let Err(violations) = marcellus::file_module_binding(&parent, binding) {
            panic!(
                "{ancestor}: the {binding} binding is not the audited route:\n{}",
                violations.join("\n")
            );
        }
    }
}

/// Ancestor files can reach the cone two ways: textual macro scope (a
/// `macro_rules!` definition or `macro_use`/`macro_export` widening
/// answers an allowlisted bare spelling inside the audited tree) and
/// item synthesis (an item-position macro or a redirected module
/// declaration re-routes a binding). Neither is admitted.
#[test]
fn ancestor_macro_scope_is_clean() {
    for ancestor in ["src/lib.rs", "src/metis/mod.rs"] {
        let path = minerva_root().join(ancestor);
        let source =
            std::fs::read_to_string(&path).unwrap_or_else(|error| panic!("{ancestor}: {error}"));
        let surface =
            marcellus::macro_surface(&source).unwrap_or_else(|error| panic!("{ancestor}: {error}"));
        // The ancestors' own expansion surface is allowlisted like the
        // cone's: a proc-macro attribute or derive on an ancestor item
        // could synthesize items visible below. `cfg_attr` can smuggle a
        // nested attribute, so only the crate's exact docs.rs feature
        // gate is admitted, whole on its line; any other payload,
        // including a wrapped `macro_use` or `derive`, fails here.
        let allowed_invocations = ["assert", "assert_eq", "include_str"];
        let allowed_attributes = ["cfg", "deny", "doc", "forbid", "no_std"];
        for (name, line) in &surface.invocations {
            assert!(
                allowed_invocations.contains(&name.as_str()),
                "{ancestor}:{line}: unclassified ancestor macro invocation {name}!"
            );
        }
        for (name, line) in &surface.attributes {
            if name == "cfg_attr" {
                let content = source.lines().nth(line - 1).map(str::trim);
                assert_eq!(
                    content,
                    Some("#![cfg_attr(docsrs, feature(doc_cfg))]"),
                    "{ancestor}:{line}: only the pinned docs.rs cfg_attr is admitted"
                );
                continue;
            }
            assert!(
                allowed_attributes.contains(&name.as_str()),
                "{ancestor}:{line}: unclassified ancestor attribute #[{name}]"
            );
        }
        assert!(
            surface.derives.is_empty(),
            "{ancestor}: ancestor derives need classification"
        );
        let ast = marcellus::syn::parse_file(&source)
            .unwrap_or_else(|error| panic!("{ancestor}: {error}"));
        let audit = marcellus::audit_module_items(&ast, true);
        assert!(
            audit.violations.is_empty(),
            "{ancestor}: item synthesis or module redirection reaches the cone:\n{}",
            audit.violations.join("\n")
        );
    }
}

/// The privacy cone is a closed flat tree with the known files.
#[test]
fn module_tree_is_closed() {
    let tree = tree();
    let names: Vec<&str> = tree.files.iter().map(|file| file.name.as_str()).collect();
    assert_eq!(
        names,
        [
            "mod.rs",
            "bounds.rs",
            "iter.rs",
            "lattice.rs",
            "proofs.rs",
            "relative.rs",
            "wire.rs"
        ],
        "the module tree changed; reclassify the capability surface"
    );
    for file in &tree.files {
        for banned in ["include", "include_bytes", "include_str"] {
            let occurrences = marcellus::identifier_lines(&file.source, banned)
                .unwrap_or_else(|error| panic!("{}: {error}", file.name));
            assert!(
                occurrences.is_empty(),
                "{}: the {banned} identifier can splice unscanned source",
                file.name
            );
        }
    }
}

/// Every macro reachable from the cone is on the expansion-safe
/// allowlist: expansion is the one route that could manufacture a
/// `counters` access without a token in parsed source, so an unlisted
/// invocation, attribute, or derive fails until it is classified.
#[test]
fn macro_surface_is_allowlisted() {
    let allowed_invocations = ["assert", "assert_eq", "debug_assert_eq"];
    let allowed_attributes = [
        "allow",
        "cfg",
        "derive",
        "doc",
        "error",
        "kani::proof",
        "kani::unwind",
        "must_use",
        "non_exhaustive",
        "test",
    ];
    let allowed_derives = [
        "Clone",
        "Copy",
        "Debug",
        "Default",
        "Eq",
        "Error",
        "Hash",
        "PartialEq",
        "thiserror::Error",
    ];
    for file in &tree().files {
        let surface = marcellus::macro_surface(&file.source)
            .unwrap_or_else(|error| panic!("{}: {error}", file.name));
        for (name, line) in &surface.invocations {
            assert!(
                allowed_invocations.contains(&name.as_str()),
                "{}:{line}: unclassified macro invocation {name}!",
                file.name
            );
        }
        for (name, line) in &surface.attributes {
            assert!(
                allowed_attributes.contains(&name.as_str()),
                "{}:{line}: unclassified attribute #[{name}]",
                file.name
            );
        }
        for (name, line) in &surface.derives {
            assert!(
                allowed_derives.contains(&name.as_str()),
                "{}:{line}: unclassified derive {name}",
                file.name
            );
        }

        // The unqualified allowlist names resolve to the prelude and to
        // the one approved import, and the qualified names resolve through
        // their crate roots; a use, rename, extern-crate alias, or glob
        // binding any protected name from anywhere else would let a
        // foreign macro answer an allowlisted spelling. Block-local
        // imports are refused wholesale by the token/statement census.
        let approved_imports = [("Error", "thiserror::Error")];
        let protected: Vec<&str> = allowed_invocations
            .iter()
            .chain(allowed_attributes.iter())
            .chain(allowed_derives.iter())
            .flat_map(|name| name.split("::"))
            .collect();
        for (name, path, line) in marcellus::use_bindings(&file.ast) {
            assert_ne!(
                name.as_str(),
                "*",
                "{}:{line}: glob import binds the unknowable ({path})",
                file.name
            );
            if protected.contains(&name.as_str()) {
                assert!(
                    approved_imports.contains(&(name.as_str(), path.as_str())),
                    "{}:{line}: import of {path} shadows allowlisted name {name}",
                    file.name
                );
            }
        }
        let statements = marcellus::use_statement_count(&file.ast);
        let tokens = marcellus::identifier_lines(&file.source, "use")
            .unwrap_or_else(|error| panic!("{}: {error}", file.name))
            .len();
        assert_eq!(
            statements, tokens,
            "{}: a use spelling outside the item-level walk (block-local \
             import or precise capture) needs classification",
            file.name
        );
    }
}

/// The representation stays exactly one private field of the known type.
#[test]
fn representation_stays_private_and_single_field() {
    let tree = tree();
    let root = &tree.files[0];
    let fields = marcellus::struct_fields(&root.ast, "VersionVector").expect("one declaration");
    let all: Vec<&marcellus::syn::Field> = fields.iter().collect();
    assert_eq!(all.len(), 1, "the representation must stay one field");
    let field = all[0];
    assert_eq!(
        field.ident.as_ref().map(ToString::to_string).as_deref(),
        Some(REPRESENTATION)
    );
    assert!(
        matches!(field.vis, marcellus::syn::Visibility::Inherited),
        "the {REPRESENTATION} field must stay private"
    );
    let expected: marcellus::syn::Type =
        marcellus::syn::parse_str("BTreeMap<u32, u64>").expect("type parses");
    assert_eq!(field.ty, expected, "the representation type changed");
}

/// Every code line naming the representation is classified with an exact
/// count, and no manifest row is stale.
#[test]
fn capability_surface_is_classified() {
    let mut classified = BTreeMap::new();
    for row in MANIFEST.lines() {
        let fields: Vec<&str> = row.split('\t').collect();
        assert_eq!(
            fields.len(),
            4,
            "capabilities.tsv rows are file<TAB>count<TAB>class<TAB>line: {row}"
        );
        let count: usize = fields[1].parse().expect("occurrence count");
        assert!(
            matches!(fields[2], "decl" | "construct" | "mutate" | "read"),
            "unknown capability class in: {row}"
        );
        let key = (fields[0].to_string(), fields[3].to_string());
        assert!(
            classified.insert(key, count).is_none(),
            "duplicate capabilities.tsv row: {row}"
        );
    }

    let mut observed = BTreeMap::new();
    for file in &tree().files {
        let census = marcellus::identifier_line_census(&file.source, REPRESENTATION)
            .unwrap_or_else(|error| panic!("{}: {error}", file.name));
        for (line, count) in census {
            let previous = observed.insert((format!("{MODULE}/{}", file.name), line), count);
            assert!(previous.is_none(), "line census collision in {}", file.name);
        }
    }

    for ((file, line), count) in &observed {
        match classified.get(&(file.clone(), line.clone())) {
            None => panic!(
                "unclassified {REPRESENTATION} site in {file}: `{line}`; classify \
                 it in proofs/MinervaExtract/capabilities.tsv and decide its \
                 proof obligations"
            ),
            Some(expected) => assert_eq!(
                expected, count,
                "occurrence count drifted for {file}: `{line}`"
            ),
        }
    }
    for (file, line) in classified.keys() {
        assert!(
            observed.contains_key(&(file.clone(), line.clone())),
            "stale capabilities.tsv row for {file}: `{line}`"
        );
    }
}

/// The closed producer boundary for `DotSet`. The census is deliberately
/// broader than the current proof relation: private extraction contacts and
/// store-role writes stay visible, but their classification cannot be mistaken
/// for proof admission.
#[test]
fn dot_set_producer_surface_is_classified() {
    use marcellus::syn::{
        FnArg, GenericArgument, ImplItem, Item, PathArguments, ReturnType, TraitItem, Type,
        TypeParamBound,
    };

    fn type_contains_owned(ty: &Type, target: &str, borrowed: bool) -> bool {
        match ty {
            Type::Array(ty) => type_contains_owned(&ty.elem, target, borrowed),
            Type::BareFn(ty) => match &ty.output {
                ReturnType::Default => false,
                ReturnType::Type(_, output) => type_contains_owned(output, target, borrowed),
            },
            Type::Group(ty) => type_contains_owned(&ty.elem, target, borrowed),
            Type::ImplTrait(ty) => ty.bounds.iter().any(|bound| match bound {
                TypeParamBound::Trait(bound) => bound.path.segments.iter().any(|segment| {
                    path_arguments_contain_owned(&segment.arguments, target, borrowed)
                }),
                _ => false,
            }),
            Type::Paren(ty) => type_contains_owned(&ty.elem, target, borrowed),
            Type::Path(ty) => {
                (!borrowed
                    && ty.qself.is_none()
                    && ty.path.segments.len() == 1
                    && ty.path.segments[0].ident == target)
                    || ty.path.segments.iter().any(|segment| {
                        path_arguments_contain_owned(&segment.arguments, target, borrowed)
                    })
            }
            Type::Ptr(ty) => type_contains_owned(&ty.elem, target, true),
            Type::Reference(ty) => type_contains_owned(&ty.elem, target, true),
            Type::Slice(ty) => type_contains_owned(&ty.elem, target, borrowed),
            Type::TraitObject(ty) => ty.bounds.iter().any(|bound| match bound {
                TypeParamBound::Trait(bound) => bound.path.segments.iter().any(|segment| {
                    path_arguments_contain_owned(&segment.arguments, target, borrowed)
                }),
                _ => false,
            }),
            Type::Tuple(ty) => ty
                .elems
                .iter()
                .any(|elem| type_contains_owned(elem, target, borrowed)),
            _ => false,
        }
    }

    fn path_arguments_contain_owned(
        arguments: &PathArguments,
        target: &str,
        borrowed: bool,
    ) -> bool {
        match arguments {
            PathArguments::None => false,
            PathArguments::Parenthesized(arguments) => {
                arguments
                    .inputs
                    .iter()
                    .any(|input| type_contains_owned(input, target, borrowed))
                    || match &arguments.output {
                        ReturnType::Default => false,
                        ReturnType::Type(_, output) => {
                            type_contains_owned(output, target, borrowed)
                        }
                    }
            }
            PathArguments::AngleBracketed(arguments) => {
                arguments.args.iter().any(|argument| match argument {
                    GenericArgument::Type(ty) => type_contains_owned(ty, target, borrowed),
                    GenericArgument::AssocType(binding) => {
                        type_contains_owned(&binding.ty, target, borrowed)
                    }
                    GenericArgument::Constraint(constraint) => {
                        constraint.bounds.iter().any(|bound| match bound {
                            TypeParamBound::Trait(bound) => {
                                bound.path.segments.iter().any(|segment| {
                                    path_arguments_contain_owned(
                                        &segment.arguments,
                                        target,
                                        borrowed,
                                    )
                                })
                            }
                            _ => false,
                        })
                    }
                    _ => false,
                })
            }
        }
    }

    fn simple_type_name(ty: &Type) -> Option<String> {
        let Type::Path(path) = ty else {
            return None;
        };
        Some(
            path.path
                .segments
                .iter()
                .map(|segment| segment.ident.to_string())
                .collect::<Vec<_>>()
                .join("::"),
        )
    }

    fn returns_dot_set(output: &ReturnType, owner_is_dot_set: bool) -> bool {
        match output {
            ReturnType::Default => false,
            ReturnType::Type(_, ty) => {
                type_contains_owned(ty, "DotSet", false)
                    || (owner_is_dot_set && type_contains_owned(ty, "Self", false))
            }
        }
    }

    fn mutates_dot_set(
        inputs: &marcellus::syn::punctuated::Punctuated<FnArg, marcellus::syn::token::Comma>,
        owner_is_dot_set: bool,
    ) -> bool {
        inputs.iter().any(|input| match input {
            FnArg::Receiver(receiver) => owner_is_dot_set && receiver.mutability.is_some(),
            FnArg::Typed(argument) => matches!(&*argument.ty, Type::Reference(reference)
                if reference.mutability.is_some()
                    && type_contains_owned(&reference.elem, "DotSet", false)),
        })
    }

    fn record(
        observed: &mut std::collections::BTreeSet<String>,
        key: String,
        returns: bool,
        mutates: bool,
    ) {
        if returns || mutates {
            assert!(
                observed.insert(key.clone()),
                "duplicate producer key: {key}"
            );
        }
    }

    fn visit_items(file: &str, items: &[Item], observed: &mut std::collections::BTreeSet<String>) {
        for item in items {
            match item {
                Item::Fn(function) => record(
                    observed,
                    format!("{file}::fn {}", function.sig.ident),
                    returns_dot_set(&function.sig.output, false),
                    mutates_dot_set(&function.sig.inputs, false),
                ),
                Item::Impl(implementation) => {
                    let owner = simple_type_name(&implementation.self_ty)
                        .unwrap_or_else(|| "<complex-self>".to_string());
                    let owner_is_dot_set =
                        type_contains_owned(&implementation.self_ty, "DotSet", false);
                    let trait_name = implementation.trait_.as_ref().map(|(_, path, _)| {
                        path.segments
                            .iter()
                            .map(|segment| segment.ident.to_string())
                            .collect::<Vec<_>>()
                            .join("::")
                    });
                    for child in &implementation.items {
                        if let ImplItem::Fn(function) = child {
                            let qualified_owner = trait_name.as_ref().map_or_else(
                                || owner.clone(),
                                |name| format!("{name} for {owner}"),
                            );
                            record(
                                observed,
                                format!("{file}::impl {qualified_owner}::{}", function.sig.ident),
                                returns_dot_set(&function.sig.output, owner_is_dot_set),
                                mutates_dot_set(&function.sig.inputs, owner_is_dot_set),
                            );
                        }
                    }
                }
                Item::Trait(trait_item) => {
                    for child in &trait_item.items {
                        if let TraitItem::Fn(function) = child {
                            record(
                                observed,
                                format!(
                                    "{file}::trait {}::{}",
                                    trait_item.ident, function.sig.ident
                                ),
                                returns_dot_set(&function.sig.output, false),
                                mutates_dot_set(&function.sig.inputs, false),
                            );
                        }
                    }
                }
                Item::Mod(module) => {
                    if let Some((_, children)) = &module.content {
                        visit_items(file, children, observed);
                    }
                }
                _ => {}
            }
        }
    }

    fn rust_files(root: &Path, files: &mut Vec<PathBuf>) {
        for entry in
            std::fs::read_dir(root).unwrap_or_else(|error| panic!("{}: {error}", root.display()))
        {
            let entry = entry.expect("directory entry");
            let path = entry.path();
            if path.is_dir() {
                if path.file_name().is_some_and(|name| name == "tests") {
                    continue;
                }
                rust_files(&path, files);
            } else if path.extension().is_some_and(|extension| extension == "rs")
                && path.file_name().is_none_or(|name| name != "tests.rs")
            {
                files.push(path);
            }
        }
    }

    let repo = minerva_root();
    let mut files = Vec::new();
    rust_files(&repo.join("src/metis"), &mut files);
    files.sort();

    let mut observed = std::collections::BTreeSet::new();
    for path in files {
        let relative = path.strip_prefix(&repo).expect("source beneath repository");
        let file = relative.to_string_lossy();
        let source = std::fs::read_to_string(&path)
            .unwrap_or_else(|error| panic!("{}: {error}", path.display()));
        let syntax = marcellus::syn::parse_file(&source)
            .unwrap_or_else(|error| panic!("{}: {error}", path.display()));
        visit_items(&file, &syntax.items, &mut observed);
    }

    for derived in ["Clone::clone", "Clone::clone_from", "Default::default"] {
        assert!(observed.insert(format!(
            "src/metis/dot_set/mod.rs::derive {derived} for DotSet"
        )));
    }

    let mut classified = std::collections::BTreeMap::new();
    for row in DOT_SET_PRODUCERS.lines().filter(|row| !row.is_empty()) {
        let fields: Vec<&str> = row.split('\t').collect();
        assert_eq!(
            fields.len(),
            3,
            "dot-set-producers.tsv rows are key<TAB>class<TAB>basis: {row}"
        );
        assert!(
            matches!(
                fields[1],
                "primitive" | "derived" | "transport" | "store-mutation" | "out-of-scope"
            ),
            "unknown DotSet producer class in: {row}"
        );
        assert!(
            !fields[2].trim().is_empty(),
            "DotSet producer classification needs a basis: {row}"
        );
        assert!(
            classified
                .insert(fields[0].to_string(), fields[1])
                .is_none(),
            "duplicate DotSet producer row: {row}"
        );
    }

    let unclassified: Vec<&str> = observed
        .iter()
        .filter(|key| !classified.contains_key(*key))
        .map(String::as_str)
        .collect();
    assert!(
        unclassified.is_empty(),
        "unclassified DotSet producers or mutations; classify each in \
         proofs/MinervaExtract/dot-set-producers.tsv and decide its proof obligations:\n{}",
        unclassified.join("\n")
    );
    let stale: Vec<&str> = classified
        .keys()
        .filter(|key| !observed.contains(*key))
        .map(String::as_str)
        .collect();
    assert!(
        stale.is_empty(),
        "stale dot-set-producers.tsv rows:\n{}",
        stale.join("\n")
    );
}

/// The ledger sentry: the structured watch over the assurance ledger.
///
/// The property under guard is falsifiability on schedule, not truth:
/// the Lean kernel owns truth. Each test recomputes what the ledger
/// records and reports typed verdicts; an empty report is the only
/// green. The sentry holds no pen: it never rewrites a digest or
/// mends an almost-match, so its subversion is worth nothing and its
/// refusal means something.
mod ledger {
    mod admission;
    mod history;
    mod reconcile;
    mod relocation;

    use std::fmt;
    use std::fs;
    use std::num::{NonZeroU64, NonZeroUsize};
    use std::path::{Path, PathBuf};

    use merci::audit as marcellus;
    use serde_json::Value;
    use sha2::{Digest as _, Sha256};
    use titania::jcs::{CanonicalJson, Canonicalizer, JcsInteger, JcsLimits};
    use titania::tree::{
        ConsistencyProof, HeadExtension, LeafHash, MAX_CONSISTENCY_PROOF_NODES, Sha256Digest,
        TreeHead, TreeSize,
    };

    const LEDGER: &str = "ledger/claims.json";
    const GATE_DIR: &str = "../merci";
    const GATE_PACKAGE: &str = "merci";
    const GATE_DEP_PATH: &str = "../../../merci";

    const GRADES: [&str; 8] = [
        "abstract-model",
        "independent-foundational-attestation",
        "generated-model",
        "algorithm",
        "contract-relative-source",
        "representation",
        "differential-or-property",
        "compiled-binary",
    ];
    const TOUCHPOINT_KINDS: [&str; 10] = [
        "rust-source-root",
        "rust-selection-root",
        "generated-definition",
        "lean-external-model",
        "lean-definition",
        "lean-theorem",
        "rust-test",
        "rust-harness",
        "translation-pipeline",
        "source-pin",
    ];
    const ASSUMPTION_KINDS: [&str; 5] = [
        "translation-adequacy",
        "translation-repair",
        "foreign-observational-conformance",
        "execution-envelope",
        "client-encapsulation",
    ];
    const EVIDENCE_RESULTS: [&str; 3] = ["supports", "contradicts", "not-run"];
    const CORROBORATION: [&str; 4] = ["current", "untested", "stale", "contradicted"];
    const DEFEATER_ACTIONS: [&str; 3] = ["stale", "contradicted", "withdraw"];
    const DECISIONS: [&str; 3] = ["established", "renewed", "withdrawn"];

    /// The sentry's whole grammar. Each verdict names a state, points at
    /// a claim and a site, and stops: detection without diagnosis.
    enum Verdict {
        /// A recomputed digest no longer matches the recorded one.
        Drifted {
            claim: String,
            site: String,
            recorded: String,
            actual: String,
        },
        /// A recorded reference resolves to nothing living, or a claim
        /// has lost the defeater that could kill it.
        Dangling { claim: String, reference: String },
        /// An anchored needle is no longer present in its file.
        Stale {
            claim: String,
            site: String,
            needle: String,
        },
        /// The touchpoint set moved without a dated review renewal.
        Unrenewed {
            claim: String,
            recorded: String,
            actual: String,
        },
        /// The ledger disagrees with its own schema or derivations.
        Incoherent { claim: String, detail: String },
        /// A status or structure claims more than audit, anchor,
        /// invalidate, the one verdict aimed at the sentry first.
        Overclaim { claim: String, site: String },
    }

    impl fmt::Display for Verdict {
        fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
            match self {
                Self::Drifted {
                    claim,
                    site,
                    recorded,
                    actual,
                } => write!(
                    out,
                    "Drifted: {claim}/{site}: recorded {recorded}, actual {actual}"
                ),
                Self::Dangling { claim, reference } => {
                    write!(out, "Dangling: {claim}: {reference}")
                }
                Self::Stale {
                    claim,
                    site,
                    needle,
                } => write!(out, "Stale: {claim}/{site}: needle `{needle}` absent"),
                Self::Unrenewed {
                    claim,
                    recorded,
                    actual,
                } => write!(
                    out,
                    "Unrenewed: {claim}: last review holds {recorded}, \
                     touchpoints hash to {actual}"
                ),
                Self::Incoherent { claim, detail } => {
                    write!(out, "Incoherent: {claim}: {detail}")
                }
                Self::Overclaim { claim, site } => write!(out, "Overclaim: {claim}: {site}"),
            }
        }
    }

    /// One watch: collected verdicts against one named post.
    struct Watch {
        claim: String,
        verdicts: Vec<Verdict>,
    }

    impl Watch {
        fn over(claim: &str) -> Self {
            Self {
                claim: claim.to_string(),
                verdicts: Vec::new(),
            }
        }

        fn incoherent(&mut self, detail: String) {
            self.verdicts.push(Verdict::Incoherent {
                claim: self.claim.clone(),
                detail,
            });
        }

        fn dangling(&mut self, reference: String) {
            self.verdicts.push(Verdict::Dangling {
                claim: self.claim.clone(),
                reference,
            });
        }

        fn overclaim(&mut self, site: String) {
            self.verdicts.push(Verdict::Overclaim {
                claim: self.claim.clone(),
                site,
            });
        }
    }

    /// The canonicalization identifier the history commitment must
    /// carry (R-169): one leaf is the RFC 8785 bytes of one review row
    /// joined with its claim id under the key `claim`, and the tree is
    /// the RFC 9162 profile over the `review_seq` order.
    const CANONICALIZATION: &str = "rfc8785-claim-row-v1";

    /// The pinned history checkpoint: the `tree_size` and `root_hash`
    /// of an accepted prior commitment, tab-separated after comment
    /// lines. The pin only moves forward, by review (R-169).
    const CHECKPOINT: &str = "ledger/history.pin";

    const JCS_LIMITS: JcsLimits = JcsLimits::new(
        16,
        NonZeroUsize::new(4_096).expect("nonzero node limit"),
        NonZeroUsize::new(256 * 1_024).expect("nonzero byte limit"),
    );

    /// Admits one parsed ledger value into Titania's bounded canonical domain.
    fn canonical_json(value: &Value) -> Result<CanonicalJson, String> {
        let canonicalizer = Canonicalizer::new(JCS_LIMITS);
        match value {
            Value::Null => canonicalizer.null().map_err(|error| error.to_string()),
            Value::Bool(value) => canonicalizer
                .boolean(*value)
                .map_err(|error| error.to_string()),
            Value::Number(value) => {
                let integer = if let Some(value) = value.as_u64() {
                    JcsInteger::try_from(value)
                } else if let Some(value) = value.as_i64() {
                    JcsInteger::try_from(value)
                } else {
                    return Err("non-integer JSON number".to_string());
                }
                .map_err(|error| error.to_string())?;
                canonicalizer
                    .integer(integer)
                    .map_err(|error| error.to_string())
            }
            Value::String(value) => canonicalizer
                .string(value)
                .map_err(|error| error.to_string()),
            Value::Array(values) => {
                let values = values
                    .iter()
                    .map(canonical_json)
                    .collect::<Result<Vec<_>, _>>()?;
                canonicalizer
                    .array(values)
                    .map_err(|error| error.to_string())
            }
            Value::Object(members) => {
                let members = members
                    .iter()
                    .map(|(name, value)| canonical_json(value).map(|value| (name.clone(), value)))
                    .collect::<Result<Vec<_>, _>>()?;
                canonicalizer
                    .object(members)
                    .map_err(|error| error.to_string())
            }
        }
    }

    /// Hex of an already-computed digest.
    fn hex(digest: Sha256Digest) -> String {
        format!("{digest:x}")
    }

    /// Every review row of the ledger as a history-tree leaf, in
    /// `review_seq` order, with the sequence laws enforced on the way:
    /// the field is a non-negative integer, strictly increasing within
    /// each claim, and a bijection onto `0..rows` across the ledger.
    /// `None` means a law failed and the tree has no defined shape;
    /// the failures are already on the watch.
    fn history_leaves(ledger: &Value, watch: &mut Watch) -> Option<Vec<LeafHash>> {
        let mut rows: Vec<(u64, LeafHash)> = Vec::new();
        let mut lawful = true;
        for (label, claim) in &claims(ledger) {
            let reviews = claim
                .get("review_history")
                .and_then(Value::as_array)
                .cloned()
                .unwrap_or_default();
            let mut previous: Option<u64> = None;
            for review in &reviews {
                let Some(sequence) = review.get("review_seq").and_then(Value::as_u64) else {
                    watch.incoherent(format!(
                        "{label} review row lacks a non-negative integer review_seq"
                    ));
                    lawful = false;
                    continue;
                };
                if previous.is_some_and(|earlier| sequence <= earlier) {
                    watch.incoherent(format!(
                        "{label} review_seq {sequence} does not increase within the claim"
                    ));
                    lawful = false;
                }
                previous = Some(sequence);
                let Some(fields) = review.as_object() else {
                    watch.incoherent(format!("{label} review row must be an object"));
                    lawful = false;
                    continue;
                };
                let mut leaf = fields.clone();
                leaf.insert("claim".to_string(), Value::String(label.clone()));
                match canonical_json(&Value::Object(leaf)) {
                    Ok(value) => rows.push((sequence, titania::tree::leaf_hash(value.as_bytes()))),
                    Err(refusal) => {
                        watch.incoherent(format!(
                            "{label} review row refuses canonicalization: {refusal}"
                        ));
                        lawful = false;
                    }
                }
            }
        }
        rows.sort_by_key(|(sequence, _)| *sequence);
        for (position, (sequence, _)) in rows.iter().enumerate() {
            if *sequence != position as u64 {
                watch.incoherent(format!(
                    "review_seq values are not the exact range 0..{}: \
                     {sequence} at position {position}",
                    rows.len()
                ));
                lawful = false;
                break;
            }
        }
        lawful.then(|| rows.into_iter().map(|(_, leaf)| leaf).collect())
    }

    /// The history commitment against the rows it commits to: closed
    /// keys, the pinned canonicalization id, the exact row count, and
    /// the recomputed RFC 9162 head. A moved head is Drifted, exactly
    /// like a touchpoint digest.
    fn audit_commitment(ledger: &Value, watch: &mut Watch) {
        let Some(commitment) = ledger.get("history_commitment") else {
            watch.incoherent("ledger lacks a history_commitment".to_string());
            return;
        };
        require_keys(
            commitment,
            &["canonicalization", "root_hash", "tree_size"],
            "history_commitment",
            watch,
        );
        if commitment.get("canonicalization").and_then(Value::as_str) != Some(CANONICALIZATION) {
            watch.incoherent(format!(
                "history_commitment canonicalization must be `{CANONICALIZATION}`"
            ));
        }
        let Some(leaves) = history_leaves(ledger, watch) else {
            return;
        };
        if commitment.get("tree_size").and_then(Value::as_u64) != Some(leaves.len() as u64) {
            watch.incoherent(format!(
                "history_commitment tree_size must be exactly {}",
                leaves.len()
            ));
        }
        let recorded = commitment
            .get("root_hash")
            .and_then(Value::as_str)
            .unwrap_or_default();
        if !is_sha256(recorded) {
            watch
                .incoherent("history_commitment root_hash is not a well-formed sha256".to_string());
            return;
        }
        let actual = hex(titania::tree::tree_head(&leaves).root());
        if recorded != actual {
            watch.verdicts.push(Verdict::Drifted {
                claim: watch.claim.clone(),
                site: "history_commitment".to_string(),
                recorded: recorded.to_string(),
                actual,
            });
        }
    }

    /// An empty report is the only green.
    fn stand(watches: Vec<Watch>) {
        let report: Vec<String> = watches
            .iter()
            .flat_map(|watch| &watch.verdicts)
            .map(ToString::to_string)
            .collect();
        assert!(
            report.is_empty(),
            "the ledger watch reports {} finding(s):\n{}",
            report.len(),
            report.join("\n")
        );
    }

    fn repo(relative: &str) -> PathBuf {
        Path::new(env!("CARGO_MANIFEST_DIR"))
            .parent()
            .expect("proofs/native sits under proofs")
            .parent()
            .expect("proofs sits below the workspace root")
            .join(relative)
    }

    /// Parses ledger text before duplicate names or numeric spellings are lost.
    fn parse_ledger(source: &str) -> Result<Value, Verdict> {
        admission::parse(source.as_bytes()).map_err(|error| Verdict::Incoherent {
            claim: "ledger".to_string(),
            detail: format!("JSON admission refused: {error}"),
        })
    }

    /// A missing or unreadable file is Dangling; invalid JSON is Incoherent.
    fn load_ledger(path: &Path) -> Result<Value, Verdict> {
        let source = fs::read_to_string(path).map_err(|error| Verdict::Dangling {
            claim: "ledger".to_string(),
            reference: format!("{}: {error}", path.display()),
        })?;
        parse_ledger(&source)
    }

    /// The sibling manifest judged semantically: `[package].build` must
    /// be exactly boolean `false`, so Cargo never runs a build script,
    /// a trimmed-line match would accept a decoy in a multiline string
    /// beside `build = "gate-build.rs"`.
    fn sibling_manifest_findings(manifest: &str) -> Vec<String> {
        let parsed: toml::Table = match manifest.parse() {
            Ok(parsed) => parsed,
            Err(error) => {
                return vec![format!(
                    "sibling Cargo.toml does not parse as TOML: {error}"
                )];
            }
        };
        let mut findings = Vec::new();
        if parsed
            .get("package")
            .and_then(|package| package.get("build"))
            != Some(&toml::Value::Boolean(false))
        {
            findings.push("sibling [package].build must be exactly false".to_string());
        }
        // Top-level tables are allowlisted: no [lib] or target table may point
        // cargo at source outside the workspace crate.
        for table in parsed.keys() {
            if ![
                "workspace",
                "package",
                "bin",
                "dependencies",
                "dev-dependencies",
                "target",
                "lints",
            ]
            .contains(&table.as_str())
            {
                findings.push(format!(
                    "gate manifest table [{table}] is not classified"
                ));
            }
        }
        findings
    }

    /// Token-level refusal of source-routing attributes in pinned
    /// source: `#[path]` moves a module outside the enumerated tree and
    /// `cfg_attr` can smuggle it, so neither is admitted, in any
    /// spelling or position.
    fn route_findings(name: &str, source: &str) -> Vec<String> {
        match marcellus::macro_surface(source) {
            Ok(surface) => surface
                .attributes
                .iter()
                .filter(|(attribute, _)| attribute == "path" || attribute == "cfg_attr")
                .map(|(attribute, line)| {
                    format!(
                        "{name}:{line}: the {attribute} attribute can route source \
                         outside the pin"
                    )
                })
                .collect(),
            Err(error) => vec![format!("{name}: {error}")],
        }
    }

    /// An acquisition identity row of the exact shape
    /// `# merci commit <40-hex> from https://github.com/LupumLabs/lupum`.
    fn acquisition_commit(pin: &str) -> Result<String, String> {
        let rows: Vec<&str> = pin.lines().filter(|row| row.starts_with('#')).collect();
        let [row] = rows.as_slice() else {
            return Err(format!(
                "expected exactly one acquisition row, found {}",
                rows.len()
            ));
        };
        if pin.lines().next() != Some(*row) {
            return Err("the acquisition row must be first".to_string());
        }
        let malformed = || format!("malformed acquisition row: {row}");
        let rest = row
            .strip_prefix("# merci commit ")
            .ok_or_else(malformed)?;
        let (commit, origin) = rest.split_once(' ').ok_or_else(malformed)?;
        if commit.len() == 40
            && commit
                .bytes()
                .all(|byte| matches!(byte, b'0'..=b'9' | b'a'..=b'f'))
            && origin == "from https://github.com/LupumLabs/lupum"
        {
            Ok(commit.to_string())
        } else {
            Err(malformed())
        }
    }

    /// Token-level refusal of the include family in pinned source: an
    /// `include!` can compile bytes the pin never enumerated.
    fn splice_findings(name: &str, source: &str) -> Vec<String> {
        let mut findings = Vec::new();
        for banned in ["include", "include_bytes", "include_str"] {
            match marcellus::identifier_lines(source, banned) {
                Ok(lines) => findings.extend(lines.iter().map(|line| {
                    format!("{name}:{line}: the {banned} identifier can splice unpinned source")
                })),
                Err(error) => findings.push(format!("{name}: {error}")),
            }
        }
        findings
    }

    /// Collects every dependency entry naming the audit crate or its
    /// previous package names, as a dependency key or a package rename.
    fn scan_dependency_tables(
        tables: &toml::Table,
        declarations: &mut Vec<(String, String, toml::Value)>,
    ) {
        for section in ["dependencies", "dev-dependencies", "build-dependencies"] {
            let Some(entries) = tables.get(section).and_then(toml::Value::as_table) else {
                continue;
            };
            for (name, spec) in entries {
                let package = spec
                    .get("package")
                    .and_then(toml::Value::as_str)
                    .unwrap_or(name);
                if matches!(name.as_str(), GATE_PACKAGE | "marcellus" | "marcellus-audit")
                    || matches!(package, GATE_PACKAGE | "marcellus" | "marcellus-audit")
                {
                    declarations.push((section.to_string(), name.clone(), spec.clone()));
                }
            }
        }
    }

    /// Every way the manifest could point Cargo at an unapproved audit crate,
    /// judged semantically over parsed TOML: a decoy in a string cannot satisfy
    /// it, and a quoted key, rename alias, or target-specific section cannot
    /// evade it. Exactly one declaration may resolve `merci`: the workspace
    /// dev-dependency. Any `[patch]` or `[replace]` table is refused wholesale.
    fn manifest_redirections(manifest: &str, workspace: Option<&str>, path: &str) -> Vec<String> {
        let mut findings = Vec::new();
        let mut declarations = Vec::new();
        for manifest in std::iter::once(manifest).chain(workspace) {
            let parsed: toml::Table = match manifest.parse() {
                Ok(parsed) => parsed,
                Err(error) => return vec![format!("Cargo.toml does not parse as TOML: {error}")],
            };
            for table in ["patch", "replace"] {
                if parsed.contains_key(table) {
                    findings.push(format!("a [{table}] table can redirect sources"));
                }
            }
            scan_dependency_tables(&parsed, &mut declarations);
            if let Some(workspace) = parsed.get("workspace").and_then(toml::Value::as_table) {
                scan_dependency_tables(workspace, &mut declarations);
            }
            if let Some(targets) = parsed.get("target").and_then(toml::Value::as_table) {
                for tables in targets.values().filter_map(toml::Value::as_table) {
                    scan_dependency_tables(tables, &mut declarations);
                }
            }
        }
        let pinned = toml::Value::Table(
            format!("path = \"{path}\"")
                .parse::<toml::Table>()
                .expect("the pinned spec parses"),
        );
        match declarations.as_slice() {
            [(section, name, spec)]
                if section == "dev-dependencies" && name == GATE_PACKAGE && *spec == pinned => {}
            _ => findings.push(format!(
                "package {GATE_PACKAGE} must resolve through exactly the workspace \
                 dev-dependency; found {} declaration(s)",
                declarations.len()
            )),
        }
        findings
    }

    fn ledger() -> Value {
        match load_ledger(&repo(LEDGER)) {
            Ok(ledger) => ledger,
            Err(verdict) => {
                let mut watch = Watch::over("ledger");
                watch.verdicts.push(verdict);
                stand(vec![watch]);
                unreachable!("stand refuses a non-empty report");
            }
        }
    }

    /// The ledger's claims with stable labels, fail-closed: a claim
    /// whose id is unusable is still watched, under a positional label.
    fn claims(ledger: &Value) -> Vec<(String, &Value)> {
        let rows = ledger
            .get("claims")
            .and_then(Value::as_array)
            .map_or(&[] as &[Value], Vec::as_slice);
        rows.iter()
            .enumerate()
            .map(|(index, claim)| {
                let label = claim
                    .get("id")
                    .and_then(Value::as_str)
                    .filter(|id| !id.is_empty())
                    .map_or_else(|| format!("claims[{index}]"), ToString::to_string);
                (label, claim)
            })
            .collect()
    }

    fn sha256_hex(bytes: &[u8]) -> String {
        use fmt::Write as _;
        Sha256::digest(bytes)
            .iter()
            .fold(String::new(), |mut hex, byte| {
                write!(hex, "{byte:02x}").expect("write to string");
                hex
            })
    }

    /// Exactly 64 lowercase hex digits, for any SHA-256 spelling.
    fn is_sha256(text: &str) -> bool {
        Sha256Digest::from_lower_hex(text).is_ok()
    }

    fn is_date(text: &str) -> bool {
        let bytes = text.as_bytes();
        bytes.len() == 10
            && bytes.iter().enumerate().all(|(index, byte)| {
                if index == 4 || index == 7 {
                    *byte == b'-'
                } else {
                    byte.is_ascii_digit()
                }
            })
    }

    /// A repository-relative path may not escape the tree.
    fn is_safe_path(path: &str) -> bool {
        !path.is_empty() && !path.starts_with('/') && !path.contains("..")
    }

    fn text(value: &Value, field: &str) -> Option<String> {
        value
            .get(field)
            .and_then(Value::as_str)
            .filter(|content| !content.is_empty())
            .map(ToString::to_string)
    }

    /// The rows of a field that must be a non-empty array.
    fn rows<'ledger>(value: &'ledger Value, field: &str, watch: &mut Watch) -> &'ledger [Value] {
        match value.get(field).and_then(Value::as_array) {
            Some(rows) if !rows.is_empty() => rows,
            _ => {
                watch.incoherent(format!("{field} must be a non-empty array"));
                &[]
            }
        }
    }

    /// The `id` fields of a row set, with uniqueness enforced.
    fn unique_ids(rows: &[Value], field: &str, watch: &mut Watch) -> Vec<String> {
        let mut ids = Vec::new();
        for row in rows {
            let Some(id) = text(row, "id") else {
                watch.incoherent(format!("{field} row lacks a non-empty id"));
                continue;
            };
            if ids.contains(&id) {
                watch.incoherent(format!("duplicate {field} id: {id}"));
            } else {
                ids.push(id);
            }
        }
        ids
    }

    fn require_membership(value: &str, family: &[&str], field: &str, watch: &mut Watch) {
        if !family.contains(&value) {
            watch.incoherent(format!("{field} `{value}` is outside the schema"));
        }
    }

    /// The closed-schema law: an object may carry exactly the known
    /// keys. An unrecognized field is how an overclaim rides past the
    /// vocabulary law unexamined.
    fn require_keys(value: &Value, allowed: &[&str], object: &str, watch: &mut Watch) {
        let Some(map) = value.as_object() else {
            watch.incoherent(format!("{object} must be an object"));
            return;
        };
        for key in map.keys() {
            if !allowed.contains(&key.as_str()) {
                watch.incoherent(format!("{object} key `{key}` is outside the closed schema"));
            }
        }
    }

    fn require_resolution(names: &[Value], targets: &[String], field: &str, watch: &mut Watch) {
        for name in names {
            let Some(name) = name.as_str() else {
                watch.incoherent(format!("{field} entries must be strings"));
                continue;
            };
            if !targets.iter().any(|target| target == name) {
                watch.dangling(format!("{field} names `{name}`, which does not exist"));
            }
        }
    }

    /// The jq `derived_status` rule: required evidence only, worst first.
    fn derived_status(evidence: &[Value], required: &[String]) -> &'static str {
        let considered: Vec<&Value> = evidence
            .iter()
            .filter(|row| {
                row.get("id")
                    .and_then(Value::as_str)
                    .is_some_and(|id| required.iter().any(|name| name == id))
            })
            .collect();
        let field = |row: &&Value, field: &str| -> String {
            row.get(field)
                .and_then(Value::as_str)
                .unwrap_or_default()
                .to_string()
        };
        if considered.iter().any(|row| {
            field(row, "result") == "contradicts"
                || field(row, "corroboration_status") == "contradicted"
        }) {
            "contradicted"
        } else if considered
            .iter()
            .any(|row| field(row, "corroboration_status") == "stale")
        {
            "stale"
        } else if required.iter().any(|name| {
            // Membership, not counting: jq's `$required - [ids]` is set
            // subtraction, so duplicate required names must not read as
            // missing evidence.
            !evidence
                .iter()
                .any(|row| row.get("id").and_then(Value::as_str) == Some(name.as_str()))
        }) || considered.iter().any(|row| {
            field(row, "result") == "not-run" || field(row, "corroboration_status") == "untested"
        }) {
            "untested"
        } else {
            "current"
        }
    }

    /// The canonical touchpoint-set digest, byte-compatible with the
    /// lane's jq recipe: each touchpoint as a compact JSON array of its
    /// five fields, sorted, joined by newlines, hashed without a
    /// trailing newline.
    fn touchpoint_set_digest(touchpoints: &[Value]) -> String {
        let mut lines: Vec<String> = touchpoints
            .iter()
            .map(|touchpoint| {
                let row: Vec<&str> = ["id", "kind", "file", "needle", "sha256"]
                    .iter()
                    .map(|field| {
                        touchpoint
                            .get(*field)
                            .and_then(Value::as_str)
                            .unwrap_or_default()
                    })
                    .collect();
                serde_json::to_string(&row).expect("strings serialize")
            })
            .collect();
        lines.sort();
        sha256_hex(lines.join("\n").as_bytes())
    }

    #[derive(Debug)]
    struct TouchpointDrift {
        id: String,
        file: String,
        recorded: String,
        actual: String,
    }

    #[derive(Debug)]
    struct Renewal {
        touchpoints: Vec<Value>,
        drifted: Vec<TouchpointDrift>,
    }

    /// Returns updated touchpoints only when at least one digest moved.
    fn renewal(repository: &Path, claim: &Value) -> Result<Option<Renewal>, String> {
        renewal_with_relocations(repository, claim, &[])
    }

    fn renewal_with_relocations(
        repository: &Path,
        claim: &Value,
        requests: &[relocation::Request],
    ) -> Result<Option<Renewal>, String> {
        let root = fs::canonicalize(repository)
            .map_err(|error| format!("{}: {error}", repository.display()))?;
        let mut touchpoints = claim
            .get("touchpoints")
            .and_then(Value::as_array)
            .cloned()
            .ok_or_else(|| "claim lacks a touchpoint array".to_string())?;
        let reviewed = claim
            .get("review_history")
            .and_then(Value::as_array)
            .and_then(|reviews| reviews.last())
            .and_then(|review| text(review, "touchpoint_set_sha256"))
            .ok_or_else(|| "claim lacks a reviewed touchpoint-set sha256".to_string())?;
        let recorded = touchpoint_set_digest(&touchpoints);
        if reviewed != recorded {
            return Err(format!(
                "touchpoint set changed before renewal: reviewed {reviewed}, recorded {recorded}"
            ));
        }
        let changed = relocation::apply(claim, &mut touchpoints, requests)?;
        let mut drifted = Vec::new();
        for touchpoint in &mut touchpoints {
            let id = text(touchpoint, "id")
                .ok_or_else(|| "touchpoint lacks a non-empty id".to_string())?;
            let file = text(touchpoint, "file")
                .ok_or_else(|| format!("touchpoint {id} lacks a non-empty file"))?;
            let recorded = text(touchpoint, "sha256")
                .ok_or_else(|| format!("touchpoint {id} lacks a recorded sha256"))?;
            let needle = text(touchpoint, "needle")
                .ok_or_else(|| format!("touchpoint {id} lacks a non-empty needle"))?;
            if !is_safe_path(&file) {
                return Err(format!("touchpoint {id} path escapes the tree: {file}"));
            }
            let path = fs::canonicalize(repository.join(&file))
                .map_err(|error| format!("touchpoint {id} ({file}): {error}"))?;
            if !path.starts_with(&root) {
                return Err(format!("touchpoint {id} escapes the tree: {file}"));
            }
            let bytes =
                fs::read(&path).map_err(|error| format!("touchpoint {id} ({file}): {error}"))?;
            let actual = sha256_hex(&bytes);
            if !String::from_utf8_lossy(&bytes).contains(&needle) {
                return Err(format!(
                    "touchpoint {id} ({file}) no longer contains `{needle}`"
                ));
            }
            if actual != recorded || changed.contains(&id) {
                let fields = touchpoint
                    .as_object_mut()
                    .ok_or_else(|| format!("touchpoint {id} must be an object"))?;
                fields.insert("sha256".to_string(), Value::String(actual.clone()));
                drifted.push(TouchpointDrift {
                    id,
                    file,
                    recorded,
                    actual,
                });
            }
        }
        if drifted.is_empty() {
            return Ok(None);
        }
        Ok(Some(Renewal {
            touchpoints,
            drifted,
        }))
    }

    fn renewal_row(
        claim: &Value,
        review_seq: u64,
        date: &str,
        touchpoints: &[Value],
    ) -> Result<Value, String> {
        let latest_date = claim
            .get("review_history")
            .and_then(Value::as_array)
            .and_then(|reviews| reviews.last())
            .and_then(|review| text(review, "date"))
            .ok_or_else(|| "claim lacks a dated review row".to_string())?;
        if latest_date.as_str() > date {
            return Err(format!(
                "renewal date {date} precedes the latest review date {latest_date}"
            ));
        }
        let evidence_reviewed = claim
            .get("evidence_policy")
            .and_then(|policy| policy.get("required"))
            .and_then(Value::as_array)
            .cloned()
            .ok_or_else(|| "claim lacks evidence_policy.required".to_string())?;
        Ok(serde_json::json!({
            "review_seq": review_seq,
            "date": date,
            "decision": "renewed",
            "touchpoint_set_sha256": touchpoint_set_digest(touchpoints),
            "evidence_reviewed": evidence_reviewed,
            "rationale": "RENEWAL RATIONALE"
        }))
    }

    /// Prepare a new claim without recording a review or changing a file. Existing
    /// claims must use renewal. The draft owns its semantic assertions; this helper
    /// only anchors their live artifacts and checks the existing closed schema.
    fn establishment_candidate(
        repository: &Path,
        ledger: &Value,
        draft: &Value,
        date: &str,
    ) -> Result<Value, String> {
        let id = text(draft, "id").ok_or("draft lacks a claim id")?;
        if claims(ledger).iter().any(|(known, _)| known == &id) {
            return Err(format!("{id} already exists; use renewal"));
        }
        if draft
            .get("review_history")
            .and_then(Value::as_array)
            .is_none_or(|rows| !rows.is_empty())
        {
            return Err("a new claim draft must have an empty review history".to_string());
        }
        let mut watch = Watch::over("establishment");
        audit_commitment(ledger, &mut watch);
        if !watch.verdicts.is_empty() {
            return Err(format!(
                "current ledger commitment is not valid: {}",
                watch
                    .verdicts
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join("; ")
            ));
        }
        let sequence = ledger["history_commitment"]["tree_size"]
            .as_u64()
            .ok_or("ledger lacks a history size")?;
        let root = fs::canonicalize(repository).map_err(|error| error.to_string())?;
        let mut candidate = draft.clone();
        let touchpoints = candidate["touchpoints"]
            .as_array_mut()
            .ok_or("draft lacks touchpoints")?;
        for touchpoint in touchpoints.iter_mut() {
            let file = text(touchpoint, "file").ok_or("touchpoint lacks a file")?;
            let needle = text(touchpoint, "needle").ok_or("touchpoint lacks a needle")?;
            if !is_safe_path(&file) {
                return Err(format!("touchpoint path escapes the tree: {file}"));
            }
            let path = fs::canonicalize(root.join(&file)).map_err(|error| error.to_string())?;
            if !path.starts_with(&root) {
                return Err(format!("touchpoint resolves outside the tree: {file}"));
            }
            let bytes = fs::read(path).map_err(|error| error.to_string())?;
            if !String::from_utf8_lossy(&bytes).contains(&needle) {
                return Err(format!("touchpoint needle is absent: {file}"));
            }
            touchpoint["sha256"] = Value::String(sha256_hex(&bytes));
        }
        let digest = touchpoint_set_digest(touchpoints);
        candidate["review_history"] = serde_json::json!([{
            "date": date,
            "decision": "established",
            "evidence_reviewed": candidate["evidence_policy"]["required"],
            "rationale": "ESTABLISHMENT RATIONALE",
            "review_seq": sequence,
            "touchpoint_set_sha256": digest
        }]);
        audit_claim(&candidate, &mut watch);
        domain_findings(&candidate, "candidate", &mut watch);
        if !watch.verdicts.is_empty() {
            return Err(format!(
                "invalid claim draft: {}",
                watch
                    .verdicts
                    .iter()
                    .map(ToString::to_string)
                    .collect::<Vec<_>>()
                    .join("; ")
            ));
        }
        Ok(candidate)
    }

    /// Print-only establishment maintenance. Supply a complete claim draft with
    /// empty review_history through MINERVA_CLAIM_DRAFT. No evidence is run or
    /// endorsed; inspect it and replace ESTABLISHMENT RATIONALE before adoption.
    #[test]
    #[ignore = "claim establishment maintenance tool, run on demand"]
    fn emit_establishment_candidate() {
        let path = std::env::var_os("MINERVA_CLAIM_DRAFT").expect("set MINERVA_CLAIM_DRAFT");
        let bytes = fs::read(path).expect("read claim draft");
        let draft = admission::parse(&bytes).expect("admit claim draft");
        let date = utc_date(std::time::SystemTime::now()).expect("a UTC date");
        let candidate = establishment_candidate(&repo(""), &ledger(), &draft, &date)
            .expect("a new, anchored, schema-valid candidate");
        println!(
            "claim\t{}",
            serde_json::to_string(&candidate).expect("serialize candidate")
        );
    }

    fn fixture_claim() -> Value {
        serde_json::from_str(include_str!("ledger/fixture-claim.json"))
            .expect("valid synthetic claim fixture")
    }

    #[test]
    fn establishment_candidates_anchor_live_files_and_refuse_invalid_drafts() {
        let current = serde_json::json!({
            "schema": 3,
            "history_law": HISTORY_LAW,
            "history_commitment": {
                "canonicalization": CANONICALIZATION,
                "tree_size": 0,
                "root_hash": hex(TreeHead::empty().root()),
            },
            "claims": [],
        });
        let draft = fixture_claim();
        let unchanged = draft.clone();
        let candidate = establishment_candidate(&repo(""), &current, &draft, "2026-09-05")
            .expect("anchored candidate");
        assert_eq!(draft, unchanged, "the draft is never mutated");
        assert_eq!(
            candidate["review_history"][0]["rationale"],
            "ESTABLISHMENT RATIONALE"
        );
        assert_eq!(
            candidate["review_history"][0]["review_seq"],
            current["history_commitment"]["tree_size"]
        );
        for touchpoint in candidate["touchpoints"].as_array().expect("touchpoints") {
            let file = text(touchpoint, "file").expect("file");
            assert_eq!(
                touchpoint["sha256"],
                sha256_hex(&fs::read(repo(&file)).expect("live file"))
            );
        }
        let mut occupied = current.clone();
        occupied["claims"].as_array_mut().unwrap().push(candidate);
        assert!(
            establishment_candidate(&repo(""), &occupied, &draft, "2026-09-05")
                .expect_err("existing claim is refused")
                .contains("already exists")
        );
        let mut invalid = draft.clone();
        invalid["review_history"] = serde_json::json!([{}]);
        assert!(establishment_candidate(&repo(""), &current, &invalid, "2026-09-05").is_err());
        invalid = draft.clone();
        invalid["touchpoints"][0]["needle"] =
            Value::String("missing-establishment-fixture-needle".to_string());
        assert!(establishment_candidate(&repo(""), &current, &invalid, "2026-09-05").is_err());
        invalid = draft.clone();
        invalid["touchpoints"][0]["file"] = Value::String("../Cargo.toml".to_string());
        assert!(establishment_candidate(&repo(""), &current, &invalid, "2026-09-05").is_err());
        invalid = draft;
        invalid["contract"]["unexpected"] = Value::Bool(true);
        assert!(establishment_candidate(&repo(""), &current, &invalid, "2026-09-05").is_err());
        let mut broken_head = current;
        broken_head["history_commitment"]["tree_size"] = Value::from(1);
        assert!(
            establishment_candidate(&repo(""), &broken_head, &unchanged, "2026-09-05").is_err()
        );
    }

    /// Formats a post-epoch system time as a UTC civil date.
    fn utc_date(now: std::time::SystemTime) -> Result<String, String> {
        let days = now
            .duration_since(std::time::UNIX_EPOCH)
            .map_err(|error| format!("system time precedes the Unix epoch: {error}"))?
            .as_secs()
            / 86_400;
        let days = i64::try_from(days).map_err(|error| format!("date is out of range: {error}"))?;
        let z = days
            .checked_add(719_468)
            .ok_or_else(|| "date is out of range".to_string())?;
        let era = z / 146_097;
        let day_of_era = z - era * 146_097;
        let year_of_era =
            (day_of_era - day_of_era / 1_460 + day_of_era / 36_524 - day_of_era / 146_096) / 365;
        let mut year = year_of_era + era * 400;
        let day_of_year = day_of_era - (365 * year_of_era + year_of_era / 4 - year_of_era / 100);
        let month_prime = (5 * day_of_year + 2) / 153;
        let day = day_of_year - (153 * month_prime + 2) / 5 + 1;
        let month = month_prime + if month_prime < 10 { 3 } else { -9 };
        year += i64::from(month <= 2);
        Ok(format!("{year:04}-{month:02}-{day:02}"))
    }

    /// Duty: the ledger agrees with its own schema, every reference
    /// resolves to a living entry, every claim declares its defeater
    /// actions, and the vocabulary law holds. The checks mirror
    /// `claims-schema.jq` exactly and then exceed it; jq stays beside
    /// the sentry as an independent witness, never a substitute.
    #[test]
    fn ledger_coheres_and_references_resolve() {
        stand(audit_ledger(&ledger()));
    }

    fn audit_ledger(ledger: &Value) -> Vec<Watch> {
        let mut root = Watch::over("ledger");
        if ledger.get("schema").and_then(Value::as_i64) != Some(3) {
            root.incoherent("schema must be exactly 3".to_string());
        }
        if ledger.get("history_law").and_then(Value::as_str) != Some(HISTORY_LAW) {
            root.incoherent(format!("history_law must be `{HISTORY_LAW}`"));
        }
        require_keys(
            ledger,
            &["schema", "history_law", "history_commitment", "claims"],
            "ledger",
            &mut root,
        );
        audit_commitment(ledger, &mut root);
        let claims = claims(ledger);
        if !ledger.get("claims").is_some_and(Value::is_array) {
            root.incoherent("claims must be an array".to_string());
        }
        let mut seen = Vec::new();
        for (index, (label, claim)) in claims.iter().enumerate() {
            if claim
                .get("id")
                .and_then(Value::as_str)
                .is_none_or(str::is_empty)
            {
                root.incoherent(format!("claims[{index}] lacks a non-empty string id"));
            }
            if seen.contains(label) {
                root.incoherent(format!("duplicate claim id: {label}"));
            } else {
                seen.push(label.clone());
            }
        }

        let mut watches = vec![root];
        for (label, claim) in &claims {
            let mut watch = Watch::over(label);
            audit_claim(claim, &mut watch);
            watches.push(watch);
        }
        watches
    }

    fn audit_claim(claim: &Value, watch: &mut Watch) {
        require_keys(
            claim,
            &[
                "id",
                "grade",
                "contract",
                "scope",
                "excluded_behaviors",
                "assumptions",
                "touchpoints",
                "evidence_policy",
                "evidence",
                "defeaters",
                "status",
                "review_history",
            ],
            "claim",
            watch,
        );
        if let Some(grade) = text(claim, "grade") {
            require_membership(&grade, &GRADES, "grade", watch);
        } else {
            watch.incoherent("grade must be a non-empty string".to_string());
        }

        let contract = claim.get("contract").unwrap_or(&Value::Null);
        require_keys(
            contract,
            &["declaration", "version", "clauses"],
            "contract",
            watch,
        );
        if text(contract, "declaration").is_none() {
            watch.incoherent("contract.declaration must be a non-empty string".to_string());
        }
        if contract
            .get("version")
            .and_then(Value::as_i64)
            .is_none_or(|version| version < 1)
        {
            watch.incoherent("contract.version must be an integer >= 1".to_string());
        }
        let clauses = rows(contract, "clauses", watch);
        let clause_ids = unique_ids(clauses, "contract.clauses", watch);
        for clause in clauses {
            require_keys(clause, &["id", "statement"], "clause", watch);
            if text(clause, "statement").is_none() {
                watch.incoherent("clause lacks a non-empty statement".to_string());
            }
        }

        let scope = claim.get("scope").unwrap_or(&Value::Null);
        require_keys(
            scope,
            &[
                "source_roots",
                "operations",
                "observations",
                "execution_envelope",
            ],
            "scope",
            watch,
        );
        for field in ["source_roots", "operations", "observations"] {
            for entry in rows(scope, field, watch) {
                if entry.as_str().is_none_or(str::is_empty) {
                    watch.incoherent(format!("scope.{field} entries must be non-empty strings"));
                }
            }
        }
        if text(scope, "execution_envelope").is_none() {
            watch.incoherent("scope.execution_envelope must be a non-empty string".to_string());
        }

        let excluded = rows(claim, "excluded_behaviors", watch);
        let _ = unique_ids(excluded, "excluded_behaviors", watch);
        for behavior in excluded {
            require_keys(behavior, &["id", "treatment"], "excluded behavior", watch);
            if text(behavior, "treatment").is_none() {
                watch.incoherent("excluded behavior lacks a treatment".to_string());
            }
        }

        let assumptions = rows(claim, "assumptions", watch);
        let assumption_ids = unique_ids(assumptions, "assumptions", watch);
        let requires_external_model = assumptions.iter().any(|assumption| {
            assumption.get("kind").and_then(Value::as_str)
                == Some("foreign-observational-conformance")
        });
        for assumption in assumptions {
            let site = text(assumption, "id").unwrap_or_else(|| "assumption".to_string());
            require_keys(
                assumption,
                &["id", "kind", "logical_status", "statement"],
                "assumption",
                watch,
            );
            if let Some(kind) = text(assumption, "kind") {
                require_membership(&kind, &ASSUMPTION_KINDS, "assumption kind", watch);
            } else {
                watch.incoherent(format!("assumption {site} lacks a kind"));
            }
            if text(assumption, "statement").is_none() {
                watch.incoherent(format!("assumption {site} lacks a statement"));
            }
            // The vocabulary law: nothing in this ledger may hold a
            // logical status above `assumed`. A promoted status is the
            // ledger describing its gates as provers.
            if assumption.get("logical_status").and_then(Value::as_str) != Some("assumed") {
                watch.overclaim(format!("assumption {site} claims more than `assumed`"));
            }
        }

        let touchpoints = rows(claim, "touchpoints", watch);
        if !touchpoints.is_empty() && touchpoints.len() < 5 {
            watch.incoherent(format!(
                "touchpoints must number at least 5, found {}",
                touchpoints.len()
            ));
        }
        let touchpoint_ids = unique_ids(touchpoints, "touchpoints", watch);
        let mut kinds = Vec::new();
        for touchpoint in touchpoints {
            let site = text(touchpoint, "id").unwrap_or_else(|| "touchpoint".to_string());
            require_keys(
                touchpoint,
                &["id", "kind", "file", "needle", "sha256"],
                "touchpoint",
                watch,
            );
            match text(touchpoint, "kind") {
                Some(kind) => {
                    require_membership(&kind, &TOUCHPOINT_KINDS, "touchpoint kind", watch);
                    kinds.push(kind);
                }
                None => watch.incoherent(format!("touchpoint {site} lacks a kind")),
            }
            if text(touchpoint, "file").is_none() || text(touchpoint, "needle").is_none() {
                watch.incoherent(format!("touchpoint {site} lacks a file or needle"));
            }
            if !touchpoint
                .get("sha256")
                .and_then(Value::as_str)
                .is_some_and(is_sha256)
            {
                watch.incoherent(format!("touchpoint {site} lacks a well-formed sha256"));
            }
        }
        if !touchpoints.is_empty() {
            let holds = |kind: &str| kinds.iter().any(|found| found == kind);
            if !(holds("rust-source-root") || holds("rust-selection-root")) {
                watch.incoherent(
                    "no rust-source-root or rust-selection-root touchpoint".to_string(),
                );
            }
            for kind in [
                "generated-definition",
                "lean-theorem",
                "rust-test",
                "translation-pipeline",
            ] {
                if !holds(kind) {
                    watch.incoherent(format!("no {kind} touchpoint"));
                }
            }
            if requires_external_model && !holds("lean-external-model") {
                watch.incoherent(
                    "foreign-observational-conformance lacks a lean-external-model touchpoint"
                        .to_string(),
                );
            }
        }

        let evidence = rows(claim, "evidence", watch);
        let evidence_ids = unique_ids(evidence, "evidence", watch);
        for entry in evidence {
            let site = text(entry, "id").unwrap_or_else(|| "evidence".to_string());
            require_keys(
                entry,
                &[
                    "id",
                    "type",
                    "supports_clauses",
                    "supports_assumptions",
                    "touchpoints",
                    "result",
                    "corroboration_status",
                    "independence",
                ],
                "evidence",
                watch,
            );
            if text(entry, "type").is_none() {
                watch.incoherent(format!("evidence {site} lacks a type"));
            }
            // jq requires both support fields to be arrays; a missing
            // field must not pass because its sibling is populated.
            let (clauses_supported, assumptions_supported) = {
                let mut supports = |field: &str| match entry.get(field).and_then(Value::as_array) {
                    Some(names) => names.clone(),
                    None => {
                        watch.incoherent(format!("evidence {site} {field} must be an array"));
                        Vec::new()
                    }
                };
                (
                    supports("supports_clauses"),
                    supports("supports_assumptions"),
                )
            };
            require_resolution(
                &clauses_supported,
                &clause_ids,
                &format!("evidence {site} supports_clauses"),
                watch,
            );
            require_resolution(
                &assumptions_supported,
                &assumption_ids,
                &format!("evidence {site} supports_assumptions"),
                watch,
            );
            if clauses_supported.len() + assumptions_supported.len() == 0 {
                watch.incoherent(format!("evidence {site} supports nothing"));
            }
            match entry.get("touchpoints").and_then(Value::as_array) {
                Some(anchors) if !anchors.is_empty() => require_resolution(
                    anchors,
                    &touchpoint_ids,
                    &format!("evidence {site} touchpoints"),
                    watch,
                ),
                _ => watch.incoherent(format!("evidence {site} anchors no touchpoints")),
            }
            if let Some(result) = text(entry, "result") {
                require_membership(&result, &EVIDENCE_RESULTS, "evidence result", watch);
            } else {
                watch.incoherent(format!("evidence {site} lacks a result"));
            }
            if let Some(status) = text(entry, "corroboration_status") {
                require_membership(&status, &CORROBORATION, "evidence corroboration", watch);
            } else {
                watch.incoherent(format!("evidence {site} lacks a corroboration status"));
            }
            let independence = entry.get("independence").unwrap_or(&Value::Null);
            require_keys(independence, &["class", "rationale"], "independence", watch);
            if text(independence, "class").is_none() || text(independence, "rationale").is_none() {
                watch.incoherent(format!("evidence {site} lacks an independence record"));
            }
        }

        require_keys(
            claim.get("evidence_policy").unwrap_or(&Value::Null),
            &["required"],
            "evidence_policy",
            watch,
        );
        let mut required = Vec::new();
        match claim
            .get("evidence_policy")
            .and_then(|policy| policy.get("required"))
            .and_then(Value::as_array)
        {
            Some(names) if !names.is_empty() => {
                for name in names {
                    match name.as_str().filter(|name| !name.is_empty()) {
                        Some(name) => required.push(name.to_string()),
                        None => watch.incoherent(
                            "evidence_policy.required entries must be non-empty strings"
                                .to_string(),
                        ),
                    }
                }
            }
            _ => watch.incoherent("evidence_policy.required must be a non-empty array".to_string()),
        }
        for name in &required {
            if !evidence_ids.iter().any(|id| id == name) {
                watch.dangling(format!(
                    "evidence_policy requires `{name}`, which does not exist"
                ));
            }
        }

        let defeaters = rows(claim, "defeaters", watch);
        let _ = unique_ids(defeaters, "defeaters", watch);
        let mut actions = Vec::new();
        for defeater in defeaters {
            let site = text(defeater, "id").unwrap_or_else(|| "defeater".to_string());
            require_keys(defeater, &["id", "when", "action"], "defeater", watch);
            if text(defeater, "when").is_none() {
                watch.incoherent(format!("defeater {site} lacks a firing condition"));
            }
            match text(defeater, "action") {
                Some(action) => {
                    require_membership(&action, &DEFEATER_ACTIONS, "defeater action", watch);
                    actions.push((site, action));
                }
                None => watch.incoherent(format!("defeater {site} lacks an action")),
            }
        }
        // Declared defeater coverage: a claim that cannot be staled by drift or
        // withdrawn by overclaim is unfalsifiable, the rot that can no
        // longer be smelled. This outranks every other finding.
        if !defeaters.is_empty() {
            if !actions.iter().any(|(_, action)| action == "stale") {
                watch.dangling("no stale-action defeater is declared".to_string());
            }
            if !actions.iter().any(|(_, action)| action == "withdraw") {
                watch.dangling("no withdraw-action defeater is declared".to_string());
            }
        }
        // Gate evidence must stay killable by the overclaim family, and
        // an encapsulation premise must keep its gate evidence: the
        // syntactic preconditions of a typed assumption are audited,
        // never presumed.
        let gate_evidence: Vec<&Value> = evidence
            .iter()
            .filter(|entry| {
                entry.get("type").and_then(Value::as_str) == Some("source-inventory-gate")
            })
            .collect();
        if !gate_evidence.is_empty()
            && !actions
                .iter()
                .any(|(site, action)| action == "withdraw" && site.ends_with("-overclaim"))
        {
            watch
                .overclaim("gate evidence without a live -overclaim withdraw defeater".to_string());
        }
        for assumption in assumptions {
            if assumption.get("kind").and_then(Value::as_str) != Some("client-encapsulation") {
                continue;
            }
            let name = text(assumption, "id").unwrap_or_default();
            let audited = gate_evidence.iter().any(|entry| {
                entry
                    .get("supports_assumptions")
                    .and_then(Value::as_array)
                    .is_some_and(|supported| {
                        supported
                            .iter()
                            .any(|id| id.as_str() == Some(name.as_str()))
                    })
            });
            if !audited {
                watch.dangling(format!(
                    "client-encapsulation assumption `{name}` has no \
                     source-inventory-gate evidence"
                ));
            }
        }

        let status = claim.get("status").unwrap_or(&Value::Null);
        require_keys(
            status,
            &["logical_status", "corroboration_status"],
            "status",
            watch,
        );
        if status.get("logical_status").and_then(Value::as_str) != Some("assumed") {
            watch.overclaim("status claims more than `assumed`".to_string());
        }
        match text(status, "corroboration_status") {
            Some(recorded) => {
                require_membership(&recorded, &CORROBORATION, "status corroboration", watch);
                let derived = derived_status(evidence, &required);
                if recorded != derived {
                    watch.incoherent(format!(
                        "status.corroboration_status is `{recorded}`, \
                         evidence derives `{derived}`"
                    ));
                }
            }
            None => watch.incoherent("status lacks a corroboration status".to_string()),
        }

        let reviews = rows(claim, "review_history", watch);
        let mut previous_date = String::new();
        for review in reviews {
            require_keys(
                review,
                &[
                    "date",
                    "decision",
                    "review_seq",
                    "touchpoint_set_sha256",
                    "evidence_reviewed",
                    "rationale",
                ],
                "review row",
                watch,
            );
            let date = text(review, "date").unwrap_or_default();
            if !is_date(&date) {
                watch.incoherent(format!("review date `{date}` is not YYYY-MM-DD"));
            }
            if date < previous_date {
                watch.incoherent(format!("review dates out of order at `{date}`"));
            }
            previous_date = date;
            if let Some(decision) = text(review, "decision") {
                require_membership(&decision, &DECISIONS, "review decision", watch);
            } else {
                watch.incoherent("review row lacks a decision".to_string());
            }
            if !review
                .get("touchpoint_set_sha256")
                .and_then(Value::as_str)
                .is_some_and(is_sha256)
            {
                watch
                    .incoherent("review row lacks a well-formed touchpoint-set sha256".to_string());
            }
            match review.get("evidence_reviewed").and_then(Value::as_array) {
                Some(reviewed) if !reviewed.is_empty() => {
                    require_resolution(reviewed, &evidence_ids, "review evidence_reviewed", watch)
                }
                _ => watch.incoherent("review row reviews no evidence".to_string()),
            }
            if text(review, "rationale").is_none() {
                watch.incoherent("review row lacks a rationale".to_string());
            }
        }
    }

    /// Every anchor must resolve inside the repository and match its recorded bytes.
    #[test]
    fn ledger_touchpoints_are_anchored() {
        stand(anchor_findings(&repo(""), &ledger()));
    }

    fn anchor_findings(root: &Path, ledger: &Value) -> Vec<Watch> {
        let root = match fs::canonicalize(root) {
            Ok(root) => root,
            Err(error) => {
                let mut watch = Watch::over("ledger");
                watch.dangling(format!("repository root: {error}"));
                return vec![watch];
            }
        };
        let mut watches = Vec::new();
        for (label, claim) in &claims(ledger) {
            let mut watch = Watch::over(label);
            let touchpoints: Vec<Value> = claim
                .get("touchpoints")
                .and_then(Value::as_array)
                .cloned()
                .unwrap_or_default();
            for touchpoint in &touchpoints {
                let id = text(touchpoint, "id").unwrap_or_else(|| "touchpoint".to_string());
                let (Some(file), Some(needle), Some(recorded)) = (
                    text(touchpoint, "file"),
                    text(touchpoint, "needle"),
                    text(touchpoint, "sha256"),
                ) else {
                    watch.incoherent(format!("touchpoint {id} is not fully recorded"));
                    continue;
                };
                let site = format!("{id} ({file})");
                if !is_safe_path(&file) {
                    watch.incoherent(format!("touchpoint {id} path escapes the tree: {file}"));
                    continue;
                }
                // Symlinks resolve before containment is judged: an
                // apparently repository-relative path may not read
                // bytes from outside the canonical repository root.
                let Ok(canonical) = fs::canonicalize(root.join(&file)) else {
                    watch.dangling(format!("touchpoint {site} resolves to no file"));
                    continue;
                };
                if !canonical.starts_with(&root) {
                    watch.incoherent(format!("touchpoint {id} escapes the tree: {file}"));
                    continue;
                }
                let Ok(bytes) = fs::read(&canonical) else {
                    watch.dangling(format!("touchpoint {site} resolves to no file"));
                    continue;
                };
                if !String::from_utf8_lossy(&bytes).contains(&needle) {
                    watch.verdicts.push(Verdict::Stale {
                        claim: label.clone(),
                        site: site.clone(),
                        needle,
                    });
                }
                let actual = sha256_hex(&bytes);
                if actual != recorded {
                    watch.verdicts.push(Verdict::Drifted {
                        claim: label.clone(),
                        site,
                        recorded,
                        actual,
                    });
                }
            }
            watches.push(watch);
        }
        watches
    }

    /// Changed touchpoint sets require a matching review renewal.
    #[test]
    fn ledger_renewals_match_the_touchpoint_sets() {
        stand(renewal_findings(&ledger()));
    }

    fn renewal_findings(ledger: &Value) -> Vec<Watch> {
        let mut watches = Vec::new();
        for (label, claim) in &claims(ledger) {
            let mut watch = Watch::over(label);
            let touchpoints: Vec<Value> = claim
                .get("touchpoints")
                .and_then(Value::as_array)
                .cloned()
                .unwrap_or_default();
            let recorded = claim
                .get("review_history")
                .and_then(Value::as_array)
                .and_then(|reviews| reviews.last())
                .and_then(|review| text(review, "touchpoint_set_sha256"));
            match recorded {
                Some(recorded) => {
                    let actual = touchpoint_set_digest(&touchpoints);
                    if recorded != actual {
                        watch.verdicts.push(Verdict::Unrenewed {
                            claim: label.clone(),
                            recorded,
                            actual,
                        });
                    }
                }
                None => {
                    watch.incoherent("no review row carries a touchpoint-set sha256".to_string())
                }
            }
            watches.push(watch);
        }
        watches
    }

    /// One committed row against its working counterpart. Equal rows
    /// always pass. Only on the minting transition, the single
    /// v1-to-v2 boundary, a committed row without `review_seq` may
    /// pass when the working row with the field removed equals it:
    /// the R-169 migration adds the field and changes nothing else.
    /// Every other transition compares rows whole.
    fn row_preserved(then: &Value, current: &Value, minting: bool) -> bool {
        if then == current {
            return true;
        }
        if !minting || then.get("review_seq").is_some() {
            return false;
        }
        match current.as_object() {
            Some(fields) if fields.contains_key("review_seq") => {
                let mut stripped = fields.clone();
                stripped.remove("review_seq");
                Value::Object(stripped) == *then
            }
            _ => false,
        }
    }

    /// True when `now` does not extend `prior` row-for-row: a review
    /// history may only append, never rewrite what a commit recorded.
    fn history_rewritten(prior: &[Value], now: &[Value], minting: bool) -> bool {
        prior.len() > now.len()
            || prior
                .iter()
                .zip(now)
                .any(|(then, current)| !row_preserved(then, current, minting))
    }

    /// The append-only epoch markers, in adoption order. The committed
    /// history before the first marker contains in-place row edits
    /// (the schema-v2 migration era), and historical records are never
    /// edited or judged retroactively; the law arms at the first
    /// committed version carrying a marker and may never be repealed
    /// or downgraded after it. The second marker (R-169) mints
    /// `review_seq`: its single adoption boundary compares rows modulo
    /// the minted field, and nothing else.
    const HISTORY_LAW_V1: &str = "append-only-v1";
    const HISTORY_LAW: &str = "append-only-v2";

    /// Where a ledger version stands on the epoch chain.
    fn law_level(version: &Value) -> u8 {
        match version.get("history_law").and_then(Value::as_str) {
            Some(law) if law == HISTORY_LAW => 2,
            Some(law) if law == HISTORY_LAW_V1 => 1,
            _ => 0,
        }
    }

    /// The chain law for one ancestry transition of ledger versions: inert
    /// only while BOTH sides predate every epoch marker. The pair that
    /// introduces or upgrades a marker is already checked. The
    /// adoption transition may not delete a claim or rewrite a row,
    /// and once adopted a marker may only persist or strengthen.
    fn chain_findings(older: &Value, newer: &Value) -> Vec<(String, String)> {
        if law_level(older) == 0 && law_level(newer) == 0 {
            return Vec::new();
        }
        let mut findings = Vec::new();
        if law_level(newer) < law_level(older) {
            findings.push((
                "ledger".to_string(),
                "the append-only law may not be repealed or downgraded".to_string(),
            ));
        }
        findings.extend(append_only_findings(older, newer));
        findings
    }

    /// Every committed version of `file` under `root` as raw bytes,
    /// oldest first. `Err` is a verdict-worthy failure (git
    /// unavailable, a shallow repository whose chain is incomplete, a
    /// commit unreadable); `Ok` with an empty list is a file with no
    /// committed history.
    fn committed_versions(git: &str, root: &Path, file: &str) -> Result<Vec<Vec<u8>>, String> {
        let shallow = std::process::Command::new(git)
            .arg("-C")
            .arg(root)
            .args(["rev-parse", "--is-shallow-repository"])
            .output()
            .map_err(|error| format!("git is unavailable for the chain walk: {error}"))?;
        if !shallow.status.success() {
            return Err("the repository refuses rev-parse".to_string());
        }
        if String::from_utf8_lossy(&shallow.stdout).trim() != "false" {
            return Err("the repository is shallow; the committed chain is incomplete".to_string());
        }
        let log = std::process::Command::new(git)
            .arg("-C")
            .arg(root)
            .args(["log", "--reverse", "--format=%H", "--"])
            .arg(root.join(file))
            .output()
            .map_err(|error| format!("git is unavailable for the chain walk: {error}"))?;
        if !log.status.success() {
            return Err(format!("the commit chain of {file} is unreadable"));
        }
        let mut versions = Vec::new();
        for commit in String::from_utf8_lossy(&log.stdout).lines() {
            let shown = std::process::Command::new(git)
                .arg("-C")
                .arg(root)
                .args(["show", &format!("{commit}:{file}")])
                .output()
                .map_err(|error| format!("git is unavailable for the chain walk: {error}"))?;
            if !shown.status.success() {
                return Err(format!("committed {file} at {commit} is unreadable"));
            }
            versions.push(shown.stdout);
        }
        Ok(versions)
    }

    /// The append-only law, iterated over the COMMITTED claims: a
    /// committed claim may not vanish (deletion or rename would erase
    /// its history while a current-side walk stays green), and its
    /// recorded rows must be a prefix of the working ones.
    fn append_only_findings(committed: &Value, current: &Value) -> Vec<(String, String)> {
        let mut findings = Vec::new();
        // The modulo-field exception exists on exactly one transition:
        // the pair where the marker steps from v1 to v2.
        let minting = law_level(committed) == 1 && law_level(current) == 2;
        let current_claims = claims(current);
        for (label, prior) in &claims(committed) {
            let Some(then) = prior.get("review_history").and_then(Value::as_array) else {
                continue;
            };
            match current_claims
                .iter()
                .find(|(now_label, _)| now_label == label)
            {
                None => findings.push((
                    label.clone(),
                    "committed claim is gone; withdrawal appends a withdrawn row, \
                     never removes the claim"
                        .to_string(),
                )),
                Some((_, now)) => {
                    let now_rows = now
                        .get("review_history")
                        .and_then(Value::as_array)
                        .cloned()
                        .unwrap_or_default();
                    if history_rewritten(then, &now_rows, minting) {
                        findings.push((
                            label.clone(),
                            "review_history rewrites the committed record; rows may \
                             only append"
                                .to_string(),
                        ));
                    }
                }
            }
        }
        findings
    }

    /// Every committed transition and the working ledger obey the append-only law.
    /// Missing Git metadata permits bootstrap; unreadable or shallow history does not.
    #[test]
    fn ledger_review_history_appends_only() {
        if repo(".git").exists() {
            stand(history_findings(&repo(""), &ledger()));
        }
    }

    fn history_findings(root: &Path, ledger: &Value) -> Vec<Watch> {
        match history::committed_findings("git", root, ledger) {
            Ok(watches) => watches,
            Err(finding) => {
                let mut watch = Watch::over("ledger");
                watch.dangling(finding);
                vec![watch]
            }
        }
    }

    /// Hex back to a digest; refuses anything but 64 lowercase hex.
    fn unhex(text: &str) -> Option<Sha256Digest> {
        Sha256Digest::from_lower_hex(text).ok()
    }

    /// The checkpoint file: one `tree_size<TAB>root_hash` header, then
    /// one `proof<TAB>hash` line per consistency-proof element, after
    /// comment lines. The size is canonical decimal, untrimmed. Any other
    /// content refuses the whole pin.
    fn parse_checkpoint(pin: &str) -> Option<(usize, String, Vec<Sha256Digest>)> {
        let mut header: Option<(usize, String)> = None;
        let mut proof = Vec::new();
        for line in pin.lines() {
            if line.trim_start().starts_with('#') || line.trim().is_empty() {
                continue;
            }
            let (left, right) = line.split_once('\t')?;
            let right = right.trim();
            if left == "proof" {
                header.as_ref()?;
                proof.push(unhex(right)?);
            } else {
                if header.is_some() {
                    return None;
                }
                let size = usize::try_from(left.parse::<TreeSize>().ok()?.get()).ok()?;
                if !is_sha256(right) {
                    return None;
                }
                header = Some((size, right.to_string()));
            }
        }
        header.map(|(size, root)| (size, root, proof))
    }

    /// Equal checkpoints and the empty checkpoint carry no proof. Strict
    /// growth requires Titania's bounded consistency-proof carrier and
    /// verifier. An empty slice is no proof. A slice past the carrier's
    /// bound is refused before it is copied.
    fn checkpoint_extends(earlier: TreeHead, later: TreeHead, nodes: &[Sha256Digest]) -> bool {
        let proof = if nodes.is_empty() {
            None
        } else if nodes.len() > MAX_CONSISTENCY_PROOF_NODES {
            return false;
        } else {
            let Ok(proof) = ConsistencyProof::try_from(nodes.to_vec()) else {
                return false;
            };
            Some(proof)
        };
        HeadExtension::try_new(earlier, later, proof.as_ref()).is_ok()
    }

    /// The size field admits only `TreeSize`'s canonical decimal: no
    /// sign, padding, or leading zero. The hash field stays trimmed.
    #[test]
    fn checkpoint_size_is_canonical_decimal() {
        let root = hex(TreeHead::empty().root());
        let pin = format!("# comment\n\n0\t {root} \n");
        assert_eq!(parse_checkpoint(&pin), Some((0, root.clone(), Vec::new())));
        for size in ["+0", "00", " 0", "0 ", "+1", "01", " 1", "1 "] {
            let pin = format!("{size}\t{root}\n");
            assert_eq!(parse_checkpoint(&pin), None, "size {size:?}");
            let watch = checkpoint_findings(&Value::Null, &pin);
            assert!(
                watch
                    .verdicts
                    .iter()
                    .any(|verdict| verdict.to_string().contains("does not parse")),
                "size {size:?} must draw the parse finding"
            );
        }
    }

    #[test]
    fn empty_checkpoint_is_a_prefix_of_the_first_review() {
        let empty = TreeHead::empty();
        let first = titania::tree::tree_head(&[titania::tree::leaf_hash(b"first review")]);
        assert!(checkpoint_extends(empty, first, &[]));
        assert!(!checkpoint_extends(empty, first, &[first.root()]));
    }

    #[test]
    fn equal_checkpoint_requires_the_same_head_and_no_proof() {
        let head = titania::tree::tree_head(&[titania::tree::leaf_hash(b"accepted row")]);
        assert!(checkpoint_extends(head, head, &[]));
        assert!(!checkpoint_extends(head, head, &[head.root()]));

        let other_root = Sha256Digest::from_bytes([0x5a; 32]);
        let other = TreeHead::try_from_parts(head.size(), other_root).expect("nonempty head");
        assert!(!checkpoint_extends(head, other, &[]));
    }

    #[test]
    fn oversized_proof_is_refused_for_every_head_pair() {
        let rows = [
            titania::tree::leaf_hash(b"row 0"),
            titania::tree::leaf_hash(b"row 1"),
        ];
        let earlier = titania::tree::tree_head(&rows[..1]);
        let later = titania::tree::tree_head(&rows);
        let nodes = vec![later.root(); MAX_CONSISTENCY_PROOF_NODES + 1];
        for (earlier, later) in [(TreeHead::empty(), later), (later, later), (earlier, later)] {
            assert!(!checkpoint_extends(earlier, later, &nodes));
        }
    }

    /// The supplied proof must extend the pinned head to the recorded commitment.
    /// The pinned head must also match the corresponding ledger prefix.
    #[test]
    fn ledger_history_extends_the_pinned_checkpoint() {
        let pin = match fs::read_to_string(repo(CHECKPOINT)) {
            Ok(pin) => pin,
            Err(error) => {
                let mut watch = Watch::over("ledger");
                watch.dangling(format!("{CHECKPOINT}: {error}"));
                return stand(vec![watch]);
            }
        };
        stand(vec![checkpoint_findings(&ledger(), &pin)]);
    }

    fn checkpoint_findings(ledger: &Value, pin: &str) -> Watch {
        let mut watch = Watch::over("ledger");
        let Some((pinned_size, pinned_root, proof)) = parse_checkpoint(pin) else {
            watch.incoherent(format!(
                "{CHECKPOINT} does not parse: one `tree_size<TAB>root_hash` \
                 header, then `proof<TAB>hash` lines"
            ));
            return watch;
        };
        let commitment = ledger.get("history_commitment");
        let recorded_root = commitment
            .and_then(|object| object.get("root_hash"))
            .and_then(Value::as_str)
            .unwrap_or_default();
        let recorded_size = commitment
            .and_then(|object| object.get("tree_size"))
            .and_then(Value::as_u64)
            .unwrap_or_default() as usize;
        match (unhex(&pinned_root), unhex(recorded_root)) {
            (Some(earlier_root), Some(later_root)) => {
                let earlier =
                    TreeHead::try_from_parts(TreeSize::new(pinned_size as u64), earlier_root);
                let later =
                    TreeHead::try_from_parts(TreeSize::new(recorded_size as u64), later_root);
                if !matches!(
                    (earlier, later),
                    (Ok(earlier), Ok(later)) if checkpoint_extends(earlier, later, &proof)
                ) {
                    watch.incoherent(
                        "the pinned consistency proof does not carry the \
                         checkpoint to the recorded commitment"
                            .to_string(),
                    );
                }
            }
            _ => watch.incoherent(
                "the checkpoint or the recorded commitment root is not a \
                 well-formed sha256"
                    .to_string(),
            ),
        }
        if let Some(leaves) = history_leaves(ledger, &mut watch) {
            if pinned_size > leaves.len() {
                watch.incoherent(format!(
                    "pinned checkpoint size {pinned_size} exceeds the ledger's \
                     {} rows",
                    leaves.len()
                ));
            } else {
                let prefix_head = hex(titania::tree::tree_head(&leaves[..pinned_size]).root());
                if prefix_head != pinned_root {
                    watch.verdicts.push(Verdict::Drifted {
                        claim: "ledger".to_string(),
                        site: format!("{CHECKPOINT} (first {pinned_size} rows)"),
                        recorded: pinned_root,
                        actual: prefix_head,
                    });
                }
            }
        }
        watch
    }

    /// Historical checkpoints remain prefixes of the current ledger and never shrink.
    #[test]
    fn ledger_checkpoint_moves_only_forward() {
        if repo(".git").exists() {
            stand(vec![checkpoint_chain_findings(
                &repo(""),
                &ledger(),
                &fs::read_to_string(repo(CHECKPOINT)).unwrap_or_default(),
            )]);
        }
    }

    fn checkpoint_chain_findings(root: &Path, ledger: &Value, pin: &str) -> Watch {
        let mut watch = Watch::over("ledger");
        let committed = match committed_versions("git", root, CHECKPOINT) {
            Ok(versions) => versions,
            Err(finding) => {
                watch.dangling(finding);
                Vec::new()
            }
        };
        let mut pins = Vec::new();
        for (index, bytes) in committed.iter().enumerate() {
            match parse_checkpoint(&String::from_utf8_lossy(bytes)) {
                Some((size, root, _)) => {
                    pins.push((format!("committed version {index}"), size, root));
                }
                None => watch.incoherent(format!(
                    "committed {CHECKPOINT} version {index} does not parse"
                )),
            }
        }
        // The working pin joins the chain's end; the checkpoint duty
        // above already refuses an unparseable working pin.
        if let Some((size, root, _)) = parse_checkpoint(pin) {
            pins.push(("working".to_string(), size, root));
        }
        for pair in pins.windows(2) {
            if pair[1].1 < pair[0].1 {
                watch.incoherent(format!(
                    "the checkpoint moved backward: {} pinned {}, {} pins {}",
                    pair[0].0, pair[0].1, pair[1].0, pair[1].1
                ));
            }
        }
        if let Some(leaves) = history_leaves(ledger, &mut watch) {
            for (place, size, root) in &pins {
                if *size > leaves.len() {
                    watch.incoherent(format!(
                        "{place} checkpoint size {size} exceeds the ledger's {} rows",
                        leaves.len()
                    ));
                } else {
                    let prefix_head = hex(titania::tree::tree_head(&leaves[..*size]).root());
                    if prefix_head != *root {
                        watch.verdicts.push(Verdict::Drifted {
                            claim: "ledger".to_string(),
                            site: format!("{place} of {CHECKPOINT} (first {size} rows)"),
                            recorded: root.clone(),
                            actual: prefix_head,
                        });
                    }
                }
            }
        }
        watch
    }

    /// Ledger maintenance, never a duty. Run renewal rows and edit the
    /// ledger, run the history commitment and edit the ledger, then run
    /// the checkpoint proof and edit the pin.
    #[test]
    #[ignore = "ledger maintenance tool, run on demand"]
    fn emit_renewal_rows() {
        let ledger = ledger();
        let tree_size = ledger
            .get("history_commitment")
            .and_then(|commitment| commitment.get("tree_size"))
            .and_then(Value::as_u64)
            .expect("history_commitment.tree_size is a non-negative integer");
        let mut watch = Watch::over("ledger");
        let row_count = history_leaves(&ledger, &mut watch)
            .expect("the current review sequence is lawful")
            .len();
        assert_eq!(
            usize::try_from(tree_size).expect("tree_size fits usize"),
            row_count,
            "history_commitment.tree_size must equal the current row count"
        );
        let renewals: Vec<(String, &Value, Renewal)> = claims(&ledger)
            .into_iter()
            .filter_map(|(label, claim)| {
                renewal(&repo(""), claim)
                    .unwrap_or_else(|error| panic!("{label}: {error}"))
                    .map(|renewal| (label, claim, renewal))
            })
            .collect();
        if renewals.is_empty() {
            println!("no drift");
            return;
        }
        let date = utc_date(std::time::SystemTime::now()).expect("current UTC date");
        for (offset, (label, claim, renewal)) in renewals.iter().enumerate() {
            let offset = u64::try_from(offset).expect("renewal count fits u64");
            let review_seq = tree_size.checked_add(offset).expect("review_seq fits u64");
            println!("claim\t{label}");
            for drift in &renewal.drifted {
                println!(
                    "touchpoint\t{}\t{}\t{}\t{}",
                    drift.id, drift.file, drift.recorded, drift.actual
                );
            }
            let row = renewal_row(claim, review_seq, &date, &renewal.touchpoints)
                .unwrap_or_else(|error| panic!("{label}: {error}"));
            println!(
                "row\t{}",
                serde_json::to_string(&row).expect("renewal row serializes")
            );
        }
        let renewal_count = u64::try_from(renewals.len()).expect("renewal count fits u64");
        let new_tree_size = tree_size
            .checked_add(renewal_count)
            .expect("tree_size fits u64");
        println!("tree_size\t{new_tree_size}");
    }

    #[test]
    fn renewal_rows_commit_to_live_touchpoints() {
        let nonce = std::time::SystemTime::now()
            .duration_since(std::time::UNIX_EPOCH)
            .expect("current time follows the Unix epoch")
            .as_nanos();
        let scratch =
            std::env::temp_dir().join(format!("minerva-renewal-{}-{nonce}", std::process::id()));
        fs::create_dir(&scratch).expect("create renewal scratch directory");
        let file = scratch.join("touchpoint.txt");
        fs::write(&file, b"new bytes").expect("write drifted touchpoint");
        let claim = serde_json::json!({
            "touchpoints": [{
                "id": "source",
                "kind": "rust-source-root",
                "file": "touchpoint.txt",
                "needle": "new",
                "sha256": sha256_hex(b"old bytes")
            }],
            "evidence_policy": { "required": ["formal-proof", "rust-test"] },
            "review_history": [{
                "date": "2026-09-02",
                "touchpoint_set_sha256": touchpoint_set_digest(&[serde_json::json!({
                    "id": "source",
                    "kind": "rust-source-root",
                    "file": "touchpoint.txt",
                    "needle": "new",
                    "sha256": sha256_hex(b"old bytes")
                })])
            }]
        });

        let candidate = renewal(&scratch, &claim)
            .expect("drift detection succeeds")
            .expect("the touchpoint drifted");
        assert_eq!(candidate.drifted.len(), 1);
        assert_eq!(candidate.drifted[0].id, "source");
        let live_digest = sha256_hex(b"new bytes");
        assert_eq!(candidate.drifted[0].actual, live_digest);
        let row = renewal_row(&claim, 41, "2026-09-03", &candidate.touchpoints)
            .expect("renewal row is complete");
        assert_eq!(
            row["touchpoint_set_sha256"],
            touchpoint_set_digest(&candidate.touchpoints)
        );
        assert_eq!(candidate.touchpoints[0]["sha256"], live_digest);
        assert_eq!(
            utc_date(std::time::UNIX_EPOCH).expect("epoch date"),
            "1970-01-01"
        );
        assert_eq!(
            utc_date(std::time::UNIX_EPOCH + std::time::Duration::from_secs(951_782_400))
                .expect("leap date"),
            "2000-02-29"
        );

        let second_file = scratch.join("second.txt");
        fs::write(&second_file, b"second new bytes").expect("write second drifted touchpoint");
        let mut partially_updated = serde_json::json!({
            "touchpoints": [
                {
                    "id": "first",
                    "kind": "rust-source-root",
                    "file": "touchpoint.txt",
                    "needle": "new",
                    "sha256": sha256_hex(b"first old bytes")
                },
                {
                    "id": "second",
                    "kind": "rust-source-root",
                    "file": "second.txt",
                    "needle": "second",
                    "sha256": sha256_hex(b"second old bytes")
                }
            ]
        });
        let reviewed = touchpoint_set_digest(
            partially_updated["touchpoints"]
                .as_array()
                .expect("touchpoint array"),
        );
        partially_updated["review_history"] = serde_json::json!([{
            "touchpoint_set_sha256": reviewed
        }]);
        partially_updated["touchpoints"][0]["sha256"] = Value::String(sha256_hex(b"new bytes"));
        let refusal = renewal(&scratch, &partially_updated)
            .expect_err("a partial digest update must refuse despite remaining drift");
        assert!(refusal.contains("touchpoint set changed before renewal"));

        fs::write(&file, b"anchor removed").expect("replace touchpoint without its needle");
        let refusal = renewal(&scratch, &claim).expect_err("a missing needle must refuse");
        assert!(refusal.contains("no longer contains"));
        fs::remove_dir_all(&scratch).expect("remove renewal scratch directory");
    }

    /// Pin maintenance, never a duty: prints the pin-ready
    /// consistency-proof lines from the pinned checkpoint to the
    /// current head. Run on demand when a review moves the pin
    /// forward: `cargo test --test marcellus -- --ignored emit_`.
    #[test]
    #[ignore = "pin maintenance tool, run on demand"]
    fn emit_checkpoint_consistency_proof() {
        let ledger = ledger();
        let mut watch = Watch::over("ledger");
        let leaves = history_leaves(&ledger, &mut watch).expect("a lawful sequence");
        let pin = fs::read_to_string(repo(CHECKPOINT)).expect("a checkpoint");
        let (pinned_size, _, _) = parse_checkpoint(&pin).expect("a parseable checkpoint");
        if pinned_size == 0 || pinned_size == leaves.len() {
            return;
        }
        let prefix = NonZeroU64::new(pinned_size as u64).expect("positive checkpoint size");
        let proof =
            titania::tree::consistency_proof(&leaves, prefix).expect("a strict checkpoint prefix");
        for element in proof.nodes() {
            println!("proof\t{}", hex(*element));
        }
    }

    /// Pin maintenance, never a duty: prints the commitment for the current
    /// lawful review sequence. This remains separate from the consistency
    /// proof so neither recorded root is trusted while computing the other.
    #[test]
    #[ignore = "commitment maintenance tool, run on demand"]
    fn emit_history_commitment() {
        let ledger = ledger();
        let mut watch = Watch::over("ledger");
        let leaves = history_leaves(&ledger, &mut watch).expect("a lawful sequence");
        println!(
            "{}\t{}",
            leaves.len(),
            hex(titania::tree::tree_head(&leaves).root())
        );
    }

    /// Every decoded string in the value, including object keys and string
    /// values, stays printable ASCII. The raw-byte leg cannot
    /// see an escaped spelling such as `é`: all-ASCII bytes that
    /// decode to a non-ASCII string, which jq's decoded-string law
    /// refuses; the two validators must refuse the same domain.
    fn domain_findings(value: &Value, place: &str, watch: &mut Watch) {
        let printable = |text: &str| text.bytes().all(|byte| matches!(byte, 0x20..=0x7e));
        match value {
            Value::String(text) => {
                if !printable(text) {
                    watch.incoherent(format!(
                        "{place}: decoded string leaves the printable-ASCII domain"
                    ));
                }
            }
            Value::Array(items) => {
                for (index, item) in items.iter().enumerate() {
                    domain_findings(item, &format!("{place}[{index}]"), watch);
                }
            }
            Value::Object(fields) => {
                for (key, item) in fields {
                    if !printable(key) {
                        watch.incoherent(format!(
                            "{place}: decoded key leaves the printable-ASCII domain"
                        ));
                    }
                    domain_findings(item, &format!("{place}.{key}"), watch);
                }
            }
            _ => {}
        }
    }

    /// Raw bytes and decoded strings stay in the shared jq/JCS canonicalization domain.
    #[test]
    fn ledger_bytes_stay_in_the_canonical_domain() {
        let path = repo(LEDGER);
        let mut watch = Watch::over("ledger");
        match fs::read(&path) {
            Err(error) => watch.dangling(format!("{}: {error}", path.display())),
            Ok(bytes) => {
                byte_findings(&bytes, &mut watch);
            }
        }
        domain_findings(&ledger(), "ledger", &mut watch);
        stand(vec![watch]);
    }

    fn byte_findings(bytes: &[u8], watch: &mut Watch) {
        if let Some(position) = bytes
            .iter()
            .position(|byte| !matches!(byte, 0x20..=0x7e | b'\n'))
        {
            watch.incoherent(format!(
                "byte 0x{:02x} at offset {position} leaves the \
                 printable-ASCII domain",
                bytes[position]
            ));
        }
    }

    fn audit_selected(root: &Path, raw: &[u8], pin: &str) -> Result<(), String> {
        let ledger = admission::parse(raw).map_err(|error| format!("candidate ledger: {error}"))?;
        let mut watches = audit_ledger(&ledger);
        let mut domain = Watch::over("ledger");
        byte_findings(raw, &mut domain);
        domain_findings(&ledger, "ledger", &mut domain);
        watches.push(domain);
        watches.extend(renewal_findings(&ledger));
        watches.extend(anchor_findings(root, &ledger));
        watches.extend(history_findings(root, &ledger));
        watches.push(checkpoint_findings(&ledger, pin));
        watches.push(checkpoint_chain_findings(root, &ledger, pin));
        let findings = watches
            .iter()
            .flat_map(|watch| &watch.verdicts)
            .map(ToString::to_string)
            .collect::<Vec<_>>();
        if findings.is_empty() {
            Ok(())
        } else {
            Err(findings.join("; "))
        }
    }

    /// Duty: the workspace `merci` audit gate surface. The audit crate lives
    /// in the workspace under `merci/` with `build = false`, no `build.rs`,
    /// no manifest redirections, and no include/path-routing escapes in its
    /// audit source surface.
    #[test]
    fn sibling_gate_source_matches_the_pin() {
        let mut watch = Watch::over("merci");
        let gate_root = repo(GATE_DIR);
        if fs::symlink_metadata(&gate_root).is_ok_and(|metadata| metadata.is_symlink()) {
            watch.incoherent("the merci crate root must not be a symlink".to_string());
            return stand(vec![watch]);
        }

        let workspace_manifest = repo("Cargo.toml");
        let member_manifest = repo("proofs/native/Cargo.toml");
        match (
            fs::read_to_string(&member_manifest),
            fs::read_to_string(&workspace_manifest),
        ) {
            (Ok(package), Ok(workspace)) => {
                for finding in manifest_redirections(&package, Some(&workspace), GATE_DEP_PATH) {
                    watch.incoherent(finding);
                }
            }
            (Err(error), _) | (_, Err(error)) => watch.dangling(format!("Cargo.toml: {error}")),
        }
        for config_name in [".cargo/config.toml", ".cargo/config"] {
            if let Ok(config) = fs::read_to_string(repo(config_name)) {
                match config.parse::<toml::Table>() {
                    Ok(parsed) => {
                        if parsed.contains_key("paths") {
                            watch.incoherent(format!("{config_name} carries a paths override"));
                        }
                    }
                    Err(error) => {
                        watch.incoherent(format!("{config_name} does not parse: {error}"));
                    }
                }
            }
        }
        let cargo = std::env::var_os("CARGO").unwrap_or_else(|| "cargo".into());
        let metadata = std::process::Command::new(cargo)
            .args(["metadata", "--offline", "--format-version", "1"])
            .current_dir(repo("proofs/native"))
            .output();
        match metadata {
            Ok(output) if output.status.success() => {
                let parsed = serde_json::from_slice::<Value>(&output.stdout).ok();
                let packages: Vec<&Value> = parsed
                    .as_ref()
                    .and_then(|metadata| metadata.get("packages"))
                    .and_then(Value::as_array)
                    .map(|packages| {
                        packages
                            .iter()
                            .filter(|package| {
                                matches!(
                                    package.get("name").and_then(Value::as_str),
                                    Some(GATE_PACKAGE | "marcellus" | "marcellus-audit")
                                )
                            })
                            .collect()
                    })
                    .unwrap_or_default();
                let expected_manifest = fs::canonicalize(gate_root.join("Cargo.toml")).ok();
                let expected_lib = fs::canonicalize(gate_root.join("src/lib.rs")).ok();
                let resolves_workspace = |package: &&Value| {
                    let manifest = package
                        .get("manifest_path")
                        .and_then(Value::as_str)
                        .and_then(|path| fs::canonicalize(path).ok());
                    let targets: Vec<&Value> = package
                        .get("targets")
                        .and_then(Value::as_array)
                        .map(|targets| targets.iter().collect())
                        .unwrap_or_default();
                    let has_expected_lib = targets.iter().any(|target| {
                        target.get("kind") == Some(&serde_json::json!(["lib"]))
                            && target
                                .get("src_path")
                                .and_then(Value::as_str)
                                .and_then(|path| fs::canonicalize(path).ok())
                                == expected_lib
                            && expected_lib.is_some()
                    });
                    package.get("name").and_then(Value::as_str) == Some(GATE_PACKAGE)
                        && manifest == expected_manifest
                        && expected_manifest.is_some()
                        && has_expected_lib
                };
                match packages.as_slice() {
                    [package] if resolves_workspace(package) => {}
                    _ => watch.incoherent(
                        "cargo resolves merci off the workspace root or target".to_string(),
                    ),
                }
            }
            _ => {
                watch.dangling("cargo metadata is unavailable for the resolution check".to_string())
            }
        }

        for surface_entry in ["build.rs", ".cargo"] {
            if gate_root.join(surface_entry).exists() {
                watch.dangling(format!("merci/{surface_entry} is outside the audited surface"));
            }
        }
        match fs::read_to_string(gate_root.join("Cargo.toml")) {
            Ok(manifest) => {
                for finding in sibling_manifest_findings(&manifest) {
                    watch.incoherent(finding);
                }
            }
            Err(error) => watch.dangling(format!("merci/Cargo.toml: {error}")),
        }
        let mut sources = Vec::new();
        sibling_sources(&gate_root, "src", &mut sources, &mut watch);
        sources.sort();
        for path in &sources {
            if (path == "src/audit.rs" || path.starts_with("src/audit/")) && path.ends_with(".rs") {
                match fs::read(gate_root.join(path)) {
                    Ok(bytes) => {
                        let source = String::from_utf8_lossy(&bytes);
                        for finding in splice_findings(path, &source) {
                            watch.incoherent(finding);
                        }
                        for finding in route_findings(path, &source) {
                            watch.incoherent(finding);
                        }
                    }
                    Err(error) => watch.dangling(format!("{path}: {error}")),
                }
            }
        }
        stand(vec![watch]);
    }

    /// Every regular file under the sibling's source tree, any
    /// extension, as pin-relative paths: a custom target path or an
    /// include route could compile non-`.rs` bytes, so everything under
    /// `src/` is pinned. Symlinks are refused, never followed, per the
    /// gate's own doctrine.
    fn sibling_sources(root: &Path, relative: &str, found: &mut Vec<String>, watch: &mut Watch) {
        let directory = root.join(relative);
        let entries = match fs::read_dir(&directory) {
            Ok(entries) => entries,
            Err(error) => {
                watch.dangling(format!("{relative}: {error}"));
                return;
            }
        };
        for entry in entries {
            let Ok(entry) = entry else {
                watch.dangling(format!("{relative}: unreadable directory entry"));
                continue;
            };
            let name = entry.file_name().to_string_lossy().into_owned();
            let child = format!("{relative}/{name}");
            let path = entry.path();
            if fs::symlink_metadata(&path).is_ok_and(|meta| meta.file_type().is_symlink()) {
                watch.incoherent(format!("{child}: symlink escapes the pin"));
                continue;
            }
            if path.is_dir() {
                sibling_sources(root, &child, found, watch);
            } else {
                found.push(child);
            }
        }
    }

    /// The sentry's own defeaters: probes crafted to slip a closed gap
    /// must each draw their verdict, and jq-valid shapes must draw
    /// none. Each pin here answers a review finding.
    mod refusals {
        use super::{Value, audit_ledger};

        fn report(ledger: &Value) -> Vec<String> {
            audit_ledger(ledger)
                .iter()
                .flat_map(|watch| &watch.verdicts)
                .map(ToString::to_string)
                .collect()
        }

        #[test]
        fn a_claim_without_a_string_id_is_incoherent() {
            let ledger = serde_json::json!({ "schema": 2, "claims": [{ "id": 7 }] });
            assert!(
                report(&ledger)
                    .iter()
                    .any(|verdict| verdict.contains("lacks a non-empty string id")),
                "a numeric claim id must be refused"
            );
        }

        #[test]
        fn a_missing_support_array_is_incoherent() {
            let ledger = serde_json::json!({ "schema": 2, "claims": [{
                "id": "PROBE",
                "evidence": [{ "id": "lone", "supports_clauses": [] }]
            }] });
            assert!(
                report(&ledger)
                    .iter()
                    .any(|verdict| { verdict.contains("supports_assumptions must be an array") }),
                "a missing support field must not pass on its sibling"
            );
        }

        #[test]
        fn a_non_string_required_entry_is_incoherent() {
            let ledger = serde_json::json!({ "schema": 2, "claims": [{
                "id": "PROBE",
                "evidence_policy": { "required": ["real", 3] }
            }] });
            assert!(
                report(&ledger).iter().any(|verdict| {
                    verdict.contains("required entries must be non-empty strings")
                }),
                "a non-string required entry must be refused, never dropped"
            );
        }

        #[test]
        fn foreign_conformance_without_an_external_model_is_incoherent() {
            let ledger = serde_json::json!({ "schema": 2, "claims": [{
                "id": "PROBE",
                "assumptions": [{
                    "id": "external",
                    "kind": "foreign-observational-conformance",
                    "logical_status": "assumed",
                    "statement": "the external operation conforms"
                }],
                "touchpoints": [
                    { "id": "source", "kind": "rust-source-root" },
                    { "id": "generated", "kind": "generated-definition" },
                    { "id": "theorem", "kind": "lean-theorem" },
                    { "id": "test", "kind": "rust-test" },
                    { "id": "pipeline", "kind": "translation-pipeline" }
                ]
            }] });
            assert!(
                report(&ledger).iter().any(|verdict| verdict.contains(
                    "foreign-observational-conformance lacks a lean-external-model touchpoint"
                )),
                "foreign conformance must govern the corresponding Lean model"
            );
        }

        #[test]
        fn a_lean_definition_does_not_satisfy_theorem_evidence() {
            let ledger = serde_json::json!({ "schema": 2, "claims": [{
                "id": "PROBE",
                "touchpoints": [
                    { "id": "source", "kind": "rust-source-root" },
                    { "id": "generated", "kind": "generated-definition" },
                    { "id": "definition", "kind": "lean-definition" },
                    { "id": "test", "kind": "rust-test" },
                    { "id": "pipeline", "kind": "translation-pipeline" }
                ]
            }] });
            assert!(
                report(&ledger)
                    .iter()
                    .any(|verdict| verdict.contains("no lean-theorem touchpoint")),
                "a semantic definition must not masquerade as proof evidence"
            );
        }

        /// Differential pin against the jq authority: `$required - [ids]`
        /// is set subtraction, so a duplicated required name with its one
        /// evidence row present derives `current`, never `untested`.
        #[test]
        fn duplicate_required_names_derive_by_membership() {
            let ledger = serde_json::json!({ "schema": 2, "claims": [{
                "id": "PROBE",
                "evidence_policy": { "required": ["e", "e"] },
                "evidence": [{
                    "id": "e", "type": "probe",
                    "supports_clauses": [], "supports_assumptions": [],
                    "touchpoints": [], "result": "supports",
                    "corroboration_status": "current",
                    "independence": { "class": "c", "rationale": "r" }
                }],
                "status": { "logical_status": "assumed", "corroboration_status": "current" }
            }] });
            assert!(
                !report(&ledger)
                    .iter()
                    .any(|verdict| verdict.contains("evidence derives")),
                "duplicate required names must not read as missing evidence"
            );
        }

        #[test]
        fn a_missing_ledger_is_dangling_and_garbage_is_incoherent() {
            // The missing-path probe creates nothing on disk, and the
            // parse probe never touches it.
            let absent = super::repo("proofs/MinervaExtract/no-such-ledger.probe.json");
            assert!(!absent.exists(), "the probe path must not exist");
            let missing = super::load_ledger(&absent).expect_err("a missing ledger must refuse");
            assert!(
                missing.to_string().starts_with("Dangling: ledger:"),
                "missing ledger verdict: {missing}"
            );
            let refusal = super::parse_ledger("{ not json").expect_err("garbage must refuse");
            assert!(
                refusal
                    .to_string()
                    .starts_with("Incoherent: ledger: JSON admission refused"),
                "garbled ledger verdict: {refusal}"
            );
        }

        #[test]
        fn ambiguous_raw_ledger_is_incoherent() {
            for raw in [
                r#"{"claims":[],"claims":[]}"#,
                r#"{"claims":[],"\u0063laims":[]}"#,
                r#"{"claims":[{"review_seq":1.0}]}"#,
            ] {
                let refusal = super::parse_ledger(raw).expect_err("ambiguous JSON must refuse");
                assert!(
                    matches!(refusal, super::Verdict::Incoherent { .. }),
                    "{raw}: {refusal}"
                );
            }
        }

        /// The gate guards what Cargo resolves, semantically: redirected
        /// paths, quoted-key spellings, rename aliases, target-specific
        /// sections, string decoys, and patch/replace tables must all be
        /// refused; only the workspace `merci` dev-dependency passes.
        #[test]
        fn a_redirected_manifest_is_refused() {
            let pinned = "[dev-dependencies]\nmerci = { path = \"../merci\" }\n";
            let wrong_path = pinned.replace("../merci", "../elsewhere");
            let refused = [
                wrong_path.clone(),
                wrong_path.replace("merci =", "\"merci\" ="),
                format!(
                    "{pinned}[dependencies]\nredirected = {{ package = \"merci\", path = \"../elsewhere\" }}\n"
                ),
                format!(
                    "{pinned}[dependencies]\nlegacy = {{ package = \"marcellus-audit\", path = \"../elsewhere\" }}\n"
                ),
                format!(
                    "{pinned}[target.'cfg(unix)'.dependencies]\nmerci = {{ path = \"../elsewhere\" }}\n"
                ),
                format!("[package]\ndescription = \"\"\"\n{pinned}\"\"\"\n{wrong_path}"),
                format!("{pinned}[patch.crates-io]\nsyn = {{ path = \"../elsewhere\" }}\n"),
                format!("{pinned}[\"patch\".\"crates-io\"]\nsyn = {{ path = \"../elsewhere\" }}\n"),
                format!("{pinned}[replace]\n\"syn:2.0.0\" = {{ path = \"../elsewhere\" }}\n"),
            ];
            for manifest in refused {
                assert!(
                    !super::manifest_redirections(&manifest, None, super::GATE_DEP_PATH).is_empty(),
                    "must refuse: {manifest}"
                );
            }
            assert!(
                super::manifest_redirections(pinned, None, super::GATE_DEP_PATH).is_empty(),
                "the workspace spelling must pass"
            );
            assert!(
                super::manifest_redirections(
                    pinned,
                    Some("[workspace]\nmembers = []"),
                    super::GATE_DEP_PATH,
                )
                .is_empty()
            );
            assert!(
                !super::manifest_redirections(
                    pinned,
                    Some("[workspace]\nmembers = []\n[patch.crates-io]"),
                    super::GATE_DEP_PATH,
                )
                .is_empty()
            );
        }

        /// The acquisition row is a validated identity, never a skipped
        /// comment: absent, doubled, or malformed rows are refused.
        #[test]
        fn acquisition_rows_are_validated_not_skipped() {
            let well_formed = format!(
                "# merci commit {} from https://github.com/LupumLabs/lupum\nCargo.toml\tdeadbeef\n",
                "1".repeat(40),
            );
            assert_eq!(
                super::acquisition_commit(&well_formed).as_deref(),
                Ok("1".repeat(40).as_str()),
                "a well-formed row must yield its commit"
            );
            for pin in [
                "Cargo.toml\tdeadbeef\n".to_string(),
                format!("Cargo.toml\tdeadbeef\n{well_formed}"),
                "# merci commit tooshort from https://github.com/LupumLabs/lupum\n".to_string(),
                format!(
                    "# merci commit {} from https://example.com/elsewhere\n",
                    "1".repeat(40)
                ),
                format!(
                    "# merci commit {sha} from https://github.com/LupumLabs/lupum\n# merci commit {sha} from https://github.com/LupumLabs/lupum\n",
                    sha = "1".repeat(40),
                ),
            ] {
                assert!(
                    super::acquisition_commit(&pin).is_err(),
                    "must refuse acquisition row in: {pin}"
                );
            }
        }

        /// A committed claim may not vanish: deleting or renaming it
        /// would erase its review history while a current-side walk
        /// stays green. The committed side drives the iteration.
        #[test]
        fn a_deleted_committed_claim_is_refused() {
            let committed = serde_json::json!({ "schema": 2, "claims": [
                { "id": "KEEP", "review_history": [{ "date": "2026-08-15" }] },
                { "id": "GONE", "review_history": [{ "date": "2026-08-15" }] }
            ] });
            let current = serde_json::json!({ "schema": 2, "claims": [
                { "id": "KEEP", "review_history": [{ "date": "2026-08-15" }] }
            ] });
            let findings = super::append_only_findings(&committed, &current);
            assert!(
                findings
                    .iter()
                    .any(|(label, finding)| label == "GONE" && finding.contains("gone")),
                "a deleted committed claim must be refused"
            );
            assert!(
                super::append_only_findings(&committed, &committed).is_empty(),
                "an unchanged ledger must pass"
            );
        }

        /// An unavailable git is a verdict for the chain walk, never
        /// silence, and a build-script manifest is refused semantically
        /// even beside a multiline-string decoy.
        #[test]
        fn chain_and_manifest_failures_are_verdicts() {
            assert!(
                super::history::committed_findings(
                    "/nonexistent-git-binary",
                    &super::repo(""),
                    &Value::Null,
                )
                .is_err(),
                "an unavailable git must refuse, not pass"
            );
            let scripted = "[package]\nname = \"marcellus\"\n\
                 description = \"\"\"\nbuild = false\n\"\"\"\n\
                 build = \"gate-build.rs\"\n";
            assert!(
                super::sibling_manifest_findings(scripted)
                    .iter()
                    .any(|finding| finding.contains("must be exactly false")),
                "a custom build path must be refused despite the decoy"
            );
            let honest = "[package]\nname = \"marcellus\"\nbuild = false\n";
            assert!(
                super::sibling_manifest_findings(honest).is_empty(),
                "the honest manifest passes"
            );
        }

        /// Source routing is refused token-level in any spelling, and a
        /// manifest target table cannot point cargo elsewhere.
        #[test]
        fn source_and_target_routing_are_refused() {
            for routed in [
                "#[path = \"../elsewhere.rs\"]\nmod extra;\n",
                "# [ path = \"../elsewhere.rs\" ]\nmod extra;\n",
                "#[cfg_attr(unix, path = \"../elsewhere.rs\")]\nmod extra;\n",
            ] {
                assert!(
                    !super::route_findings("probe.rs", routed).is_empty(),
                    "must refuse: {routed}"
                );
            }
            assert!(
                super::route_findings("probe.rs", "// #[path]\nfn f() {}\n").is_empty(),
                "comments are not routes"
            );
            let redirected_lib = "[package]\nname = \"marcellus\"\nbuild = false\n\
                 [lib]\npath = \"../elsewhere/lib.rs\"\n";
            assert!(
                super::sibling_manifest_findings(redirected_lib)
                    .iter()
                    .any(|finding| finding.contains("[lib] is not classified")),
                "a lib target table must be refused"
            );
        }

        /// An unrecognized field is how an overclaim rides past the
        /// vocabulary law unexamined: every object's keys are closed.
        #[test]
        fn unknown_keys_are_refused_everywhere() {
            let ledger = serde_json::json!({
                "schema": 2, "history_law": "append-only-v1",
                "proof_status": "proved",
                "claims": [{
                    "id": "PROBE",
                    "proof_status": "proved",
                    "status": { "logical_status": "assumed",
                                "corroboration_status": "untested",
                                "proof_status": "proved" },
                    "evidence": [{ "id": "e", "proof_status": "proved",
                                   "supports_clauses": [],
                                   "supports_assumptions": [] }],
                    "review_history": [{ "date": "2026-08-16",
                                         "proof_status": "proved" }]
                }]
            });
            let report = report(&ledger);
            for site in [
                "ledger key `proof_status`",
                "claim key `proof_status`",
                "status key `proof_status`",
                "evidence key `proof_status`",
                "review row key `proof_status`",
            ] {
                assert!(
                    report.iter().any(|verdict| verdict.contains(site)),
                    "{site} must be refused"
                );
            }
        }

        /// A shallow clone's chain is incomplete history, never a green
        /// walk: the refusal is probed against a real depth-1 clone.
        #[test]
        fn a_shallow_repository_is_refused() {
            let scratch = std::env::temp_dir()
                .join(format!("marcellus-shallow-probe-{}", std::process::id()));
            let _ = std::fs::remove_dir_all(&scratch);
            let origin = scratch.join("origin");
            std::fs::create_dir_all(
                origin.join(std::path::Path::new(super::LEDGER).parent().unwrap()),
            )
            .expect("scratch");
            let git = |dir: &std::path::Path, args: &[&str]| {
                let ran = std::process::Command::new("git")
                    .arg("-C")
                    .arg(dir)
                    .args([
                        "-c",
                        "user.name=probe",
                        "-c",
                        "user.email=probe@invalid",
                        "-c",
                        "commit.gpgsign=false",
                    ])
                    .args(args)
                    .output()
                    .expect("git runs");
                assert!(ran.status.success(), "git {args:?}");
            };
            git(&origin, &["init", "-q"]);
            for round in ["one", "two"] {
                std::fs::write(
                    origin.join(super::LEDGER),
                    format!("{{\"round\":\"{round}\"}}"),
                )
                .expect("write probe ledger");
                git(&origin, &["add", "-A"]);
                git(&origin, &["commit", "-q", "-m", round]);
            }
            let clone = scratch.join("clone");
            git(
                &scratch,
                &[
                    "clone",
                    "-q",
                    "--depth",
                    "1",
                    &format!("file://{}", origin.display()),
                    "clone",
                ],
            );
            let refusal = super::history::committed_findings("git", &clone, &Value::Null)
                .err()
                .expect("a shallow clone must refuse");
            assert!(
                refusal.contains("shallow"),
                "shallow refusal names its cause: {refusal}"
            );
            let _ = std::fs::remove_dir_all(&scratch);
        }

        /// The append-only law is epochal: pairs wholly before the
        /// marker are never judged, the ADOPTION pair is already
        /// checked, and once armed the law may not be repealed.
        #[test]
        fn the_append_only_law_is_epochal_and_irrevocable() {
            let pre_law = serde_json::json!({ "schema": 2, "claims": [
                { "id": "OLD", "review_history": [{ "date": "2026-08-13" }] }
            ] });
            let older_pre_law = serde_json::json!({ "schema": 2, "claims": [
                { "id": "OLD", "review_history": [{ "date": "2026-08-12" }] }
            ] });
            let adoption = serde_json::json!({
                "schema": 2, "history_law": "append-only-v1", "claims": [
                    { "id": "OLD", "review_history": [
                        { "date": "2026-08-13" }, { "date": "2026-08-16" }
                    ] }
                ]
            });
            let erasing_adoption = serde_json::json!({
                "schema": 2, "history_law": "append-only-v1", "claims": []
            });
            assert!(
                super::chain_findings(&older_pre_law, &pre_law).is_empty(),
                "a wholly pre-law pair is inert"
            );
            assert!(
                super::chain_findings(&pre_law, &adoption).is_empty(),
                "a lawful adoption extends the preceding version"
            );
            assert!(
                super::chain_findings(&pre_law, &erasing_adoption)
                    .iter()
                    .any(|(_, finding)| finding.contains("gone")),
                "the adoption transition may not erase a claim"
            );
            assert!(
                super::chain_findings(&adoption, &pre_law)
                    .iter()
                    .any(|(_, finding)| finding.contains("repealed")),
                "dropping the marker must be refused"
            );
            assert!(
                super::chain_findings(&adoption, &adoption).is_empty(),
                "a lawful extension passes"
            );
        }

        /// The R-169 mint boundary: the one v1-to-v2 adoption pair
        /// compares rows modulo the minted `review_seq` field and
        /// nothing else. A rewrite cannot hide behind the mint, the
        /// law cannot downgrade, and a minted number is itself
        /// immutable afterwards.
        #[test]
        fn the_mint_boundary_compares_modulo_the_minted_field() {
            let row = |decision: &str, seq: Option<u64>| {
                let mut fields = serde_json::json!({
                    "date": "2026-08-13", "decision": decision
                });
                if let Some(sequence) = seq {
                    fields["review_seq"] = serde_json::json!(sequence);
                }
                fields
            };
            let version = |law: &str, rows: Vec<Value>| {
                serde_json::json!({
                    "history_law": law,
                    "claims": [{ "id": "A", "review_history": rows }]
                })
            };
            let v1 = version("append-only-v1", vec![row("established", None)]);
            let minted = version("append-only-v2", vec![row("established", Some(0))]);
            assert!(
                super::chain_findings(&v1, &minted).is_empty(),
                "the mint boundary must pass"
            );
            let rewritten = version("append-only-v2", vec![row("renewed", Some(0))]);
            assert!(
                super::chain_findings(&v1, &rewritten)
                    .iter()
                    .any(|(_, finding)| finding.contains("rewrites")),
                "a rewrite must not hide behind the mint"
            );
            assert!(
                super::chain_findings(&minted, &v1)
                    .iter()
                    .any(|(_, finding)| finding.contains("downgraded")),
                "a downgrade must be refused"
            );
            let renumbered = version("append-only-v2", vec![row("established", Some(5))]);
            assert!(
                super::chain_findings(&minted, &renumbered)
                    .iter()
                    .any(|(_, finding)| finding.contains("rewrites")),
                "a re-minted sequence number is a rewrite"
            );
            let v1_grown = version("append-only-v1", vec![row("established", Some(0))]);
            assert!(
                super::chain_findings(&v1, &v1_grown)
                    .iter()
                    .any(|(_, finding)| finding.contains("rewrites")),
                "the modulo-field exception exists only on the mint transition"
            );
        }

        /// The sequence laws hold the tree's shape: a non-integer, a
        /// within-claim decrease, and a global gap or duplicate are
        /// each their own refusal.
        #[test]
        fn review_sequence_laws_are_enforced() {
            let ledger = |histories: Vec<Vec<u64>>| {
                let claims: Vec<Value> = histories
                    .iter()
                    .enumerate()
                    .map(|(index, sequences)| {
                        let rows: Vec<Value> = sequences
                            .iter()
                            .map(|seq| {
                                serde_json::json!({
                                    "date": "2026-08-16", "review_seq": seq
                                })
                            })
                            .collect();
                        serde_json::json!({
                            "id": format!("C{index}"), "review_history": rows
                        })
                    })
                    .collect();
                serde_json::json!({
                    "schema": 3, "history_law": "append-only-v2",
                    "history_commitment": {
                        "canonicalization": "rfc8785-claim-row-v1",
                        "root_hash": "0".repeat(64), "tree_size": 0
                    },
                    "claims": claims
                })
            };
            assert!(
                report(&ledger(vec![vec![1, 0]]))
                    .iter()
                    .any(|verdict| verdict.contains("does not increase")),
                "a within-claim decrease must be refused"
            );
            assert!(
                report(&ledger(vec![vec![0], vec![2]]))
                    .iter()
                    .any(|verdict| verdict.contains("not the exact range")),
                "a global gap must be refused"
            );
            assert!(
                report(&ledger(vec![vec![0], vec![0]]))
                    .iter()
                    .any(|verdict| verdict.contains("not the exact range")),
                "a duplicate sequence number must be refused"
            );
        }

        /// The decoded-domain walk sees what a byte scan cannot: an
        /// escaped non-ASCII spelling is all ASCII bytes, and both
        /// keys and values must refuse it.
        #[test]
        fn escaped_non_ascii_is_refused_in_decoded_form() {
            let value: Value =
                serde_json::from_str("{\"caf\\u00e9\": 1, \"k\": \"caf\\u00e9\"}").expect("parses");
            let mut watch = super::Watch::over("probe");
            super::domain_findings(&value, "probe", &mut watch);
            assert_eq!(
                watch.verdicts.len(),
                2,
                "an escaped non-ASCII key and value must each be refused"
            );
            let mut clean = super::Watch::over("probe");
            super::domain_findings(
                &serde_json::json!({ "k": ["plain", 3, null] }),
                "probe",
                &mut clean,
            );
            assert!(clean.verdicts.is_empty(), "the plain domain passes");
        }

        /// The commitment head is recomputed from the rows, never
        /// trusted: the honest head draws no verdict and a moved head
        /// is Drifted, exactly like a touchpoint digest.
        #[test]
        fn the_history_commitment_is_recomputed() {
            let row = |date: &str, seq: u64| serde_json::json!({ "date": date, "review_seq": seq });
            let ledger = |root_hash: &str| {
                serde_json::json!({
                    "schema": 3, "history_law": "append-only-v2",
                    "history_commitment": {
                        "canonicalization": "rfc8785-claim-row-v1",
                        "root_hash": root_hash, "tree_size": 3
                    },
                    "claims": [
                        { "id": "A", "review_history": [
                            row("2026-08-16", 0), row("2026-08-17", 2)
                        ] },
                        { "id": "B", "review_history": [row("2026-08-16", 1)] }
                    ]
                })
            };
            let leaf = |claim: &str, date: &str, seq: u64| {
                let value = serde_json::json!({
                    "claim": claim, "date": date, "review_seq": seq
                });
                let canonical = super::canonical_json(&value).expect("canonical");
                titania::tree::leaf_hash(canonical.as_bytes())
            };
            let head = titania::tree::tree_head(&[
                leaf("A", "2026-08-16", 0),
                leaf("B", "2026-08-16", 1),
                leaf("A", "2026-08-17", 2),
            ]);
            let honest = report(&ledger(&super::hex(head.root())));
            assert!(
                !honest
                    .iter()
                    .any(|verdict| verdict.contains("history_commitment")),
                "an honest head must draw no commitment verdict: {honest:?}"
            );
            let mut moved = super::hex(head.root());
            let flipped = if moved.starts_with('0') { "1" } else { "0" };
            moved.replace_range(0..1, flipped);
            assert!(
                report(&ledger(&moved)).iter().any(|verdict| {
                    verdict.starts_with("Drifted") && verdict.contains("history_commitment")
                }),
                "a moved head must be Drifted"
            );
        }

        /// A committed review row is immutable: rewriting or dropping
        /// one is refused; appending is the only legal extension.
        #[test]
        fn review_histories_may_only_append() {
            let then = serde_json::json!([{ "date": "2026-08-15", "decision": "established" }]);
            let rewritten = serde_json::json!([{ "date": "2026-08-15", "decision": "renewed" }]);
            let appended = serde_json::json!([
                { "date": "2026-08-15", "decision": "established" },
                { "date": "2026-08-16", "decision": "renewed" }
            ]);
            let prior = then.as_array().expect("array");
            assert!(
                super::history_rewritten(prior, rewritten.as_array().expect("array"), false),
                "a rewritten row must be refused"
            );
            assert!(
                super::history_rewritten(prior, &[], false),
                "a dropped row must be refused"
            );
            assert!(
                !super::history_rewritten(prior, appended.as_array().expect("array"), false),
                "an appended row must pass"
            );
            let minted = serde_json::json!([{
                "date": "2026-08-15", "decision": "established", "review_seq": 0
            }]);
            let minted = minted.as_array().expect("array");
            assert!(
                super::history_rewritten(prior, minted, false),
                "minting outside the boundary is a rewrite"
            );
            assert!(
                !super::history_rewritten(prior, minted, true),
                "the mint boundary admits exactly the added field"
            );
        }

        /// The include family cannot splice unpinned bytes into pinned
        /// source, and comments or strings cannot fake an occurrence.
        #[test]
        fn include_splicing_is_refused_token_level() {
            let spliced = "fn f() { include!(\"../elsewhere.rs\"); }\n";
            assert!(
                !super::splice_findings("probe.rs", spliced).is_empty(),
                "an include token must be refused"
            );
            let clean = "// include\nfn f() { let _ = \"include_str\"; }\n";
            assert!(
                super::splice_findings("probe.rs", clean).is_empty(),
                "comments and strings are not occurrences"
            );
        }
    }
}
