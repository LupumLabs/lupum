//! Controls run against raw extraction as well as the standalone Rust test lane.

use super::*;

fn require(condition: bool, message: impl Into<String>) -> Result<(), Error> {
    if condition {
        Ok(())
    } else {
        Err(Error::Control(message.into()))
    }
}

const QUALIFIER_SOURCE: &str = "import Aeneas\nnamespace affectio\n@[discriminant isize]\ninductive desc.Refusal where\n| Foreign | Stale\n@[discriminant u8 [3, 7]]\ninductive desc.Kind where\n| Append | Fault\nend affectio\n";

pub(super) fn qualifier_controls() -> Result<(), Error> {
    let result = qualify(QUALIFIER_SOURCE)?;
    require(
        result.matches("@[desc_discriminant ").count() == 2,
        "qualifier lost an attribute",
    )?;
    require(
        result.matches(SUPPORT_IMPORT).count() == 1,
        "qualifier support import count",
    )?;
    require(
        result
            .replace(SUPPORT_IMPORT, "")
            .replace("@[desc_discriminant ", "@[discriminant ")
            == QUALIFIER_SOURCE,
        "qualifier changed bytes beyond import and attribute names",
    )?;
    for scalar in [
        "u8", "u16", "u32", "u64", "u128", "usize", "i8", "i16", "i32", "i64", "i128", "isize",
    ] {
        require(
            qualify(&QUALIFIER_SOURCE.replace("isize", scalar))?
                .contains(&format!("@[desc_discriminant {scalar}]")),
            format!("qualifier rejected pinned scalar {scalar}"),
        )?;
    }
    let mut refused = vec![
        QUALIFIER_SOURCE.replace(AENEAS_IMPORT, ""),
        format!("{AENEAS_IMPORT}{QUALIFIER_SOURCE}"),
        QUALIFIER_SOURCE.replace("isize", "i256"),
        QUALIFIER_SOURCE.replace("[3, 7]", "[3, -7]"),
        QUALIFIER_SOURCE.replace(
            "@[discriminant isize]\ninductive",
            "@[discriminant isize]\ndef",
        ),
        AENEAS_IMPORT.to_owned(),
        result,
        format!("{SUPPORT_IMPORT}{QUALIFIER_SOURCE}"),
        QUALIFIER_SOURCE.replace(
            "@[discriminant isize]",
            "@[discriminant isize]\n@[discriminant isize]",
        ),
        QUALIFIER_SOURCE.replace("\ninductive desc.Refusal", "\n\ninductive desc.Refusal"),
        QUALIFIER_SOURCE.replace("u8 [3, 7]", "u8 []"),
        QUALIFIER_SOURCE.replace("u8 [3, 7]", "u8 [3,7]"),
        QUALIFIER_SOURCE.replace("u8 [3, 7]", "u8 [3, 7,]"),
        QUALIFIER_SOURCE.replace("u8 [3, 7]", "u8 [３, 7]"),
        QUALIFIER_SOURCE.replace("isize", "isize, simp"),
        QUALIFIER_SOURCE.replace("@[discriminant isize]", " @[discriminant isize]"),
        QUALIFIER_SOURCE.replace('\n', "\r\n"),
    ];
    refused.push(format!(
        "{QUALIFIER_SOURCE}\n@[discriminant unknown]\ninductive Bad where\n"
    ));
    for (index, source) in refused.iter().enumerate() {
        require(
            qualify(source).is_err(),
            format!("qualifier accepted negative control {index}"),
        )?;
    }
    // Discriminant magnitudes are tokens, not host-sized integers.
    let large = QUALIFIER_SOURCE.replace("[3, 7]", "[0003, 184467440737095516160000000000000]");
    require(
        qualify(&large)?
            .replace(SUPPORT_IMPORT, "")
            .replace("@[desc_discriminant ", "@[discriminant ")
            == large,
        "qualifier changed explicit discriminant tokens",
    )?;
    let unicode = format!("-- λ α 中文\n{QUALIFIER_SOURCE}-- trailing bytes\n\n");
    require(
        qualify(&unicode)?
            .replace(SUPPORT_IMPORT, "")
            .replace("@[desc_discriminant ", "@[discriminant ")
            == unicode,
        "qualifier changed unrelated UTF-8 bytes",
    )
}

fn changed_inputs(
    inputs: &WriterInputs<'_>,
    carrier: &Carrier,
    side: Side,
    replacement: &str,
) -> Result<(String, String, String, String), Error> {
    let source = match side {
        Side::Local => inputs.local,
        Side::Canonical => inputs.canonical(carrier),
    };
    let block = declaration(source, carrier, side)?;
    let mut changed = source.to_owned();
    changed.replace_range(block.start..block.end, replacement);
    Ok(match (side, carrier.canonical_owner) {
        (Side::Local, _) => (
            changed,
            inputs.dependent.to_owned(),
            inputs.issy.to_owned(),
            inputs.runtime.to_owned(),
        ),
        (Side::Canonical, CanonicalOwner::DependentPayload) => (
            inputs.local.to_owned(),
            changed,
            inputs.issy.to_owned(),
            inputs.runtime.to_owned(),
        ),
        (Side::Canonical, CanonicalOwner::IssyLifecycle) => (
            inputs.local.to_owned(),
            inputs.dependent.to_owned(),
            changed,
            inputs.runtime.to_owned(),
        ),
        (Side::Canonical, CanonicalOwner::IssyLifecycleRuntime) => (
            inputs.local.to_owned(),
            inputs.dependent.to_owned(),
            inputs.issy.to_owned(),
            changed,
        ),
    })
}

pub(super) fn sharing_controls(
    inputs: &WriterInputs<'_>,
    provenance: &Provenance,
    root: &Path,
) -> Result<(), Error> {
    let result = share_writer(inputs, provenance)?;
    let mut spans = CARRIERS
        .iter()
        .map(|carrier| declaration(inputs.local, carrier, Side::Local).map(|d| (d.start, d.end)))
        .collect::<Result<Vec<_>, _>>()?;
    spans.push(phantom_declaration(inputs.local)?);
    spans.sort_unstable();
    let mut expected = String::new();
    let mut copied = 0;
    for (start, end) in spans {
        expected.push_str(&inputs.local[copied..start]);
        copied = end;
    }
    expected.push_str(&inputs.local[copied..]);
    require(
        result == expected,
        "sharing changed bytes outside nine carrier and standard marker blocks",
    )?;
    for carrier in &CARRIERS {
        require(
            !result.contains(&marker(carrier, Side::Local)),
            format!("sharing retained {}", carrier.local_rust),
        )?;
    }
    for source in [inputs.local, inputs.runtime] {
        let (start, end) = phantom_declaration(source)?;
        for replacement in [
            String::new(),
            format!("{PHANTOM_DECLARATION}{PHANTOM_DECLARATION}"),
            PHANTOM_DECLARATION.replace("811:0-811:39", "812:0-812:39"),
            PHANTOM_DECLARATION.replace(
                "Name pattern: [core::marker::PhantomData]",
                "Name pattern: [foreign::Marker]",
            ),
            PHANTOM_DECLARATION.replace("Visibility: public", "Visibility: private"),
            PHANTOM_DECLARATION.replace("@[reducible, rust_type", "@[simp, rust_type"),
            PHANTOM_DECLARATION.replace(" := Unit", " := Bool"),
            format!("{PHANTOM_DECLARATION}UnexpectedBodyToken\n"),
        ] {
            let mut changed = source.to_owned();
            changed.replace_range(start..end, &replacement);
            require(
                phantom_declaration(&changed).is_err(),
                "sharing accepted a changed standard marker",
            )?;
        }
    }
    for retained in [
        "/-- [dependent_writer::Packet]",
        "/-- [dependent_writer::Produced]",
        "/-- [dependent_writer::Written]",
        "/-- [dependent_writer::WriteOutcome]",
        "/-- [dependent_writer::ReleaseOutcome]",
        "end dependent_writer",
    ] {
        require(
            result.contains(retained),
            format!("sharing lost retained declaration {retained}"),
        )?;
    }
    for carrier in &CARRIERS {
        let rust = read_text(&root.join(carrier.rust_file))?;
        validate_rust_source(carrier, &rust)?;
        let mut lines: Vec<_> = rust.lines().map(str::to_owned).collect();
        lines[carrier.span.start - 1] =
            lines[carrier.span.start - 1].replacen("pub ", "private ", 1);
        require(
            validate_rust_source(carrier, &lines.join("\n")).is_err(),
            format!(
                "sharing accepted a private Rust item: {}",
                carrier.local_rust
            ),
        )?;
        require(
            validate_rust_source(carrier, "").is_err(),
            format!(
                "sharing accepted an absent Rust span: {}",
                carrier.local_rust
            ),
        )?;
        let mut lines: Vec<_> = rust.lines().map(str::to_owned).collect();
        lines[carrier.span.end - 1] = "not a closing brace".into();
        require(
            validate_rust_source(carrier, &lines.join("\n")).is_err(),
            format!(
                "sharing accepted a changed Rust span end: {}",
                carrier.local_rust
            ),
        )?;
        for side in [Side::Local, Side::Canonical] {
            let (name, source_path, attribute) = match side {
                Side::Local => (carrier.local_rust, carrier.local_source, carrier.attribute),
                Side::Canonical => (
                    carrier.canonical_rust,
                    carrier.canonical_source,
                    carrier.canonical_attribute,
                ),
            };
            let declaration = declaration(
                match side {
                    Side::Local => inputs.local,
                    Side::Canonical => inputs.canonical(carrier),
                },
                carrier,
                side,
            )?;
            let block = declaration.block;
            let member = block
                .lines()
                .find(|line| line.trim() == carrier.member_line)
                .ok_or_else(|| {
                    Error::Control(format!(
                        "sharing fixture missing member {}",
                        carrier.member_line
                    ))
                })?;
            let wrong_kind = if carrier.lean_header.starts_with("inductive ") {
                carrier.lean_header.replacen("inductive ", "structure ", 1)
            } else {
                carrier.lean_header.replacen("structure ", "inductive ", 1)
            };
            let wrong_attribute = match attribute {
                Some(attribute) => block.replacen(&format!("@[{attribute}]"), "@[simp]", 1),
                None => block.replacen(
                    carrier.lean_header,
                    &format!("@[simp]\n{}", carrier.lean_header),
                    1,
                ),
            };
            let wrong_marker = if carrier.trait_header {
                format!("/-- [{name}]\n")
            } else {
                format!("/-- Trait declaration: [{name}]\n")
            };
            let mutations = [
                ("missing declaration", String::new()),
                ("duplicate declaration", format!("{block}{block}")),
                (
                    "body token",
                    format!("{}\nUnexpectedBodyToken\n\n", block.trim_end()),
                ),
                (
                    "extra member",
                    format!("{}\n{}\n\n", block.trim_end(), carrier.extra_member),
                ),
                (
                    "missing member",
                    block.replacen(&format!("{member}\n"), "", 1),
                ),
                (
                    "duplicate member",
                    format!("{}\n{member}\n\n", block.trim_end()),
                ),
                (
                    "owner",
                    block.replacen(
                        name,
                        &format!(
                            "foreign_crate::{}",
                            name.split_once("::").expect("qualified carrier").1
                        ),
                        1,
                    ),
                ),
                (
                    "source",
                    block.replacen(
                        &format!("Source: '{source_path}'"),
                        &format!("Source: 'Foreign/{source_path}'"),
                        1,
                    ),
                ),
                (
                    "span",
                    block.replacen(&format!("lines {}", carrier.span), "lines 999:0-999:1", 1),
                ),
                (
                    "visibility",
                    block.replacen("Visibility: public", "Visibility: private", 1),
                ),
                ("kind", block.replacen(carrier.lean_header, &wrong_kind, 1)),
                ("attribute", wrong_attribute),
                (
                    "trait header",
                    block.replacen(&marker(carrier, side), &wrong_marker, 1),
                ),
            ];
            for (label, replacement) in mutations {
                let (local, dependent, issy, runtime) =
                    changed_inputs(inputs, carrier, side, &replacement)?;
                require(
                    share_writer(
                        &WriterInputs {
                            local: &local,
                            dependent: &dependent,
                            issy: &issy,
                            runtime: &runtime,
                        },
                        provenance,
                    )
                    .is_err(),
                    format!("sharing accepted {label}: {name}"),
                )?;
            }
            // Canonical bodies compare tokens, while retained local bytes stay exact.
            let whitespace = block.replacen(member, &member.replace(" : ", "  :  "), 1);
            let (local, dependent, issy, runtime) =
                changed_inputs(inputs, carrier, side, &whitespace)?;
            share_writer(
                &WriterInputs {
                    local: &local,
                    dependent: &dependent,
                    issy: &issy,
                    runtime: &runtime,
                },
                provenance,
            )?;
        }
    }
    Ok(())
}

pub(super) fn public_sharing_controls(inputs: &PublicWriterInputs<'_>) -> Result<(), Error> {
    let result = share_public_writer(inputs)?;
    let mut spans = PUBLIC_CARRIERS
        .iter()
        .map(|carrier| {
            public_declaration(inputs.local, carrier, Side::Local).map(|d| (d.start, d.end))
        })
        .collect::<Result<Vec<_>, _>>()?;
    spans.sort_unstable();
    let mut expected = String::new();
    let mut copied = 0;
    for (start, end) in spans {
        expected.push_str(&inputs.local[copied..start]);
        copied = end;
    }
    expected.push_str(&inputs.local[copied..]);
    require(
        result == expected,
        "public sharing changed bytes beyond checked canonical carriers",
    )?;
    for retained in [
        "public_writer.Key",
        "public_writer.Cell",
        "public_writer.HeldGrant",
        "public_writer.Store",
        "public_writer.UseResult",
        "public_writer.RemovedOwner",
    ] {
        require(
            result.contains(retained),
            format!("public sharing lost {retained}"),
        )?;
    }
    for carrier in &PUBLIC_CARRIERS {
        for side in [Side::Local, Side::Canonical] {
            let source = match side {
                Side::Local => inputs.local,
                Side::Canonical => inputs.canonical(carrier),
            };
            let declaration = public_declaration(source, carrier, side)?;
            let block = declaration.block;
            let (name, path, header) = match side {
                Side::Local => (
                    carrier.local_rust,
                    carrier.local_source,
                    carrier.local_header,
                ),
                Side::Canonical => (
                    carrier.canonical_rust,
                    carrier.canonical_source,
                    carrier.canonical_header,
                ),
            };
            let member = if matches!(
                (carrier.provider, side),
                (PublicProvider::Controller, Side::Canonical)
            ) {
                carrier.member_line.replace("public_controller.", "")
            } else {
                carrier.member_line.to_owned()
            };
            require(
                block.lines().any(|line| line.trim() == member),
                format!("public fixture lacks member {member}"),
            )?;
            let wrong_kind = if header.starts_with("inductive ") {
                header.replacen("inductive ", "structure ", 1)
            } else {
                header.replacen("structure ", "inductive ", 1)
            };
            for (label, replacement) in [
                ("absent", String::new()),
                ("duplicated", format!("{block}{block}")),
                ("owner", block.replacen(name, "foreign::Carrier", 1)),
                (
                    "source",
                    block.replacen(
                        &format!("Source: '{path}'"),
                        "Source: 'Foreign/source.rs'",
                        1,
                    ),
                ),
                (
                    "span",
                    block.replacen(&format!("lines {}", carrier.span), "lines 999:0-999:1", 1),
                ),
                (
                    "visibility",
                    block.replacen("Visibility: public", "Visibility: private", 1),
                ),
                ("kind", block.replacen(header, &wrong_kind, 1)),
                (
                    "attribute",
                    block.replacen(header, &format!("@[simp]\n{header}"), 1),
                ),
                ("member missing", block.replacen(&member, "", 1)),
                (
                    "member changed",
                    block.replacen(&member, &format!("{member} ExtraToken"), 1),
                ),
                (
                    "member duplicated",
                    format!("{}\n{member}\n\n", block.trim_end()),
                ),
                (
                    "body",
                    format!("{}\nUnexpectedBodyToken\n\n", block.trim_end()),
                ),
            ] {
                let mut changed = source.to_owned();
                changed.replace_range(declaration.start..declaration.end, &replacement);
                let local = if matches!(side, Side::Local) {
                    changed.as_str()
                } else {
                    inputs.local
                };
                let writer = if matches!(
                    (side, carrier.provider),
                    (Side::Canonical, PublicProvider::Writer)
                ) {
                    changed.as_str()
                } else {
                    inputs.writer
                };
                let lifecycle = if matches!(
                    (side, carrier.provider),
                    (Side::Canonical, PublicProvider::Lifecycle)
                ) {
                    changed.as_str()
                } else {
                    inputs.lifecycle
                };
                let controller = if matches!(
                    (side, carrier.provider),
                    (Side::Canonical, PublicProvider::Controller)
                ) {
                    changed.as_str()
                } else {
                    inputs.controller
                };
                require(
                    share_public_writer(&PublicWriterInputs {
                        local,
                        writer,
                        lifecycle,
                        controller,
                    })
                    .is_err(),
                    format!("public sharing accepted {label}: {name}"),
                )?;
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    fn root() -> PathBuf {
        PathBuf::from(
            std::env::var_os("MINERVA_REPLAY_ROOT").expect("test launcher supplies repository"),
        )
    }

    fn scratch() -> writer_controls::Scratch {
        writer_controls::Scratch::new().expect("isolated test directory")
    }

    #[test]
    fn discriminant_positive_and_negative_controls() {
        qualifier_controls().unwrap();
    }

    #[test]
    fn carrier_mutation_and_provenance_controls() {
        let root = root();
        let dependent =
            read_text(&root.join("proofs/MinervaExtract/DependentPayload/Types.lean")).unwrap();
        let issy = read_text(&root.join("proofs/Issy/Issy/Lifecycle/Types.lean")).unwrap();
        let runtime = read_text(&root.join("proofs/Issy/Issy/Lifecycle/Runtime.lean")).unwrap();
        let mut local =
            read_text(&root.join("proofs/MinervaExtract/DependentPayload/Writer/Types.lean"))
                .unwrap();
        let mut carriers = PHANTOM_DECLARATION.to_owned();
        for carrier in &CARRIERS {
            let canonical = match carrier.canonical_owner {
                CanonicalOwner::DependentPayload => &dependent,
                CanonicalOwner::IssyLifecycle => &issy,
                CanonicalOwner::IssyLifecycleRuntime => &runtime,
            };
            let declaration = declaration(canonical, carrier, Side::Canonical).unwrap();
            let mut block = declaration
                .block
                .replace(carrier.canonical_rust, carrier.local_rust)
                .replace(carrier.canonical_source, carrier.local_source);
            if let (Some(from), Some(to)) = (carrier.canonical_attribute, carrier.attribute) {
                block = block.replace(&format!("@[{from}]"), &format!("@[{to}]"));
            }
            carriers.push_str(&block);
        }
        local = local.replacen(
            "namespace dependent_writer\n",
            &format!("namespace dependent_writer\n\n{carriers}"),
            1,
        );
        local = format!("-- untouched UTF-8 λ\n{local}\n-- retained suffix\n");
        sharing_controls(
            &WriterInputs {
                local: &local,
                dependent: &dependent,
                issy: &issy,
                runtime: &runtime,
            },
            &load_provenance(&root).unwrap(),
            &root,
        )
        .unwrap();
    }

    #[test]
    fn definition_controls_reject_missing_duplicate_and_prefix_names() {
        let source = "def value\n def value\ndef produce (x : Nat) := x\ndef Produced.write\ndef Written.release\ndef write_from_retiring\n";
        check_writer_funs(source).unwrap();
        for name in [
            "value",
            "produce",
            "Produced.write",
            "Written.release",
            "write_from_retiring",
        ] {
            let prefix = format!("def {name}");
            assert!(
                check_writer_funs(&source.replacen(&prefix, &format!("{prefix}Extra"), 1)).is_err()
            );
            assert!(check_writer_funs(&format!("{source}{prefix}\n")).is_err());
        }
    }

    #[test]
    fn public_carriers_reject_local_and_provider_mutations() {
        let root = root();
        let writer =
            read_text(&root.join("proofs/MinervaExtract/DependentPayload/Writer/Types.lean"))
                .unwrap();
        let lifecycle = read_text(&root.join("proofs/Issy/Issy/Lifecycle/Types.lean")).unwrap();
        let controller = read_text(
            &root.join("proofs/MinervaExtract/DependentPayload/PublicController/Types.lean"),
        )
        .unwrap();
        let retained =
            read_text(&root.join("proofs/MinervaExtract/DependentPayload/PublicWriter/Types.lean"))
                .unwrap();
        let mut blocks = String::new();
        for carrier in &PUBLIC_CARRIERS {
            let source = match carrier.provider {
                PublicProvider::Writer => &writer,
                PublicProvider::Lifecycle => &lifecycle,
                PublicProvider::Controller => &controller,
            };
            let d = public_declaration(source, carrier, Side::Canonical).unwrap();
            let (_, body) = d.block.split_once(carrier.canonical_header).unwrap();
            let mut body = format!("{}{}", carrier.canonical_header, body);
            if matches!(carrier.provider, PublicProvider::Controller) {
                for name in [
                    "Control",
                    "Store",
                    "Request",
                    "ReturnView",
                    "RetireView",
                    "Query",
                    "UseView",
                    "Boundary",
                    "ReplyCode",
                ] {
                    body = body
                        .split_inclusive(char::is_whitespace)
                        .map(|part| {
                            if part.trim_end_matches(char::is_whitespace) == name {
                                format!("public_controller.{part}")
                            } else {
                                part.to_owned()
                            }
                        })
                        .collect::<Vec<_>>()
                        .join("");
                }
            }
            blocks.push_str(&format!(
                "/-- [{}]\n    Source: '{}', lines {}\n    Visibility: public -/\n{}{}\n\n",
                carrier.local_rust,
                carrier.local_source,
                carrier.span,
                if carrier.discriminant {
                    "@[discriminant isize]\n"
                } else {
                    ""
                },
                body.trim()
            ));
            let rust = read_text(&root.join(carrier.rust_file)).unwrap();
            validate_public_rust(carrier, &rust).unwrap();
            assert!(validate_public_rust(carrier, "").is_err());
            let mut lines: Vec<_> = rust.lines().map(str::to_owned).collect();
            lines[carrier.span.start - 1] = "private item".to_owned();
            assert!(validate_public_rust(carrier, &lines.join("\n")).is_err());
            let mut lines: Vec<_> = rust.lines().map(str::to_owned).collect();
            lines[carrier.span.end - 1] = "wrong span end".to_owned();
            assert!(validate_public_rust(carrier, &lines.join("\n")).is_err());
        }
        let local = retained.replacen(
            "namespace dependent_writer\n",
            &format!("namespace dependent_writer\n\n{blocks}"),
            1,
        );
        public_sharing_controls(&PublicWriterInputs {
            local: &local,
            writer: &writer,
            lifecycle: &lifecycle,
            controller: &controller,
        })
        .unwrap();
    }

    #[test]
    fn public_definition_and_call_controls_fail_closed() {
        let mut source = String::new();
        for name in PUBLIC_FUNCTIONS {
            source.push_str(&format!("/-- extracted {name} -/\ndef {name}\n := do\n"));
            for (_, callee) in PUBLIC_CONTACTS.iter().filter(|(caller, _)| *caller == name) {
                source.push_str(&format!("  {callee} argument\n"));
            }
        }
        check_public_writer_funs(&source).unwrap();
        for name in PUBLIC_FUNCTIONS {
            let prefix = format!("def {name}");
            assert!(
                check_public_writer_funs(&source.replacen(&prefix, &format!("{prefix}Extra"), 1))
                    .is_err()
            );
            assert!(check_public_writer_funs(&format!("{source}\n{prefix}\n")).is_err());
        }
        for (name, callee) in PUBLIC_CONTACTS {
            let prefix = format!("def {name}\n");
            let start = source.find(&prefix).unwrap();
            let end = source[start..]
                .find("\n/-- ")
                .map_or(source.len(), |n| start + n);
            let mut changed = source.clone();
            changed.replace_range(
                start..end,
                &source[start..end].replace(callee, "foreign_call"),
            );
            assert!(
                check_public_writer_funs(&changed).is_err(),
                "accepted absent call {name} → {callee}"
            );
        }
    }

    #[test]
    fn template_normalization_preserves_all_other_bytes() {
        for (source, expected) in [
            ("", "\n"),
            ("a", "a\n"),
            ("λ  \n\n", "λ  \n"),
            ("a\r\n", "a\r\n"),
        ] {
            assert_eq!(normalize_template(source), expected);
        }
    }

    #[test]
    fn input_size_and_utf8_are_checked_before_transformation() {
        let path = Path::new("fixture");
        assert!(matches!(
            read_text_from(&[0xff][..], path),
            Err(Error::Utf8(_))
        ));
        assert!(matches!(
            read_text_from(io::repeat(b'a').take(MAX_INPUT + 1), path),
            Err(Error::InputTooLarge(_))
        ));
        assert_eq!(
            read_text_from(io::repeat(b'a').take(MAX_INPUT), path)
                .unwrap()
                .len() as u64,
            MAX_INPUT
        );
    }

    #[test]
    fn rejected_file_qualification_preserves_original_bytes() {
        let scratch = scratch();
        let path = scratch.path.join("Types.lean");
        for source in [b"import Aeneas\n".as_slice(), &[0xff]] {
            fs::write(&path, source).unwrap();
            assert!(run(&root(), "qualify", &[path.as_os_str().to_owned()]).is_err());
            assert_eq!(fs::read(&path).unwrap(), source);
            assert_eq!(fs::read_dir(&scratch.path).unwrap().count(), 1);
        }
    }

    #[test]
    fn rejected_sharing_preserves_original_bytes() {
        let scratch = scratch();
        let path = scratch.path.join("Types.lean");
        let source = "-- no carrier declarations λ\n";
        fs::write(&path, source).unwrap();
        assert!(run(&root(), "share-writer", &[path.as_os_str().to_owned()]).is_err());
        assert_eq!(read_text(&path).unwrap(), source);
        assert_eq!(fs::read_dir(&scratch.path).unwrap().count(), 1);
    }

    #[test]
    fn issy_checks_both_definitions_before_normalizing_either_template() {
        let scratch = scratch();
        for artifact in ["Types.lean", "Funs.lean"] {
            for name in ["Types.lean", "Funs.lean"] {
                fs::write(scratch.path.join(name), "clean\n").unwrap();
            }
            for name in TEMPLATES {
                fs::write(scratch.path.join(name), "template\n\n\n").unwrap();
            }
            fs::write(scratch.path.join(artifact), "unreachable MaybeUninit\n").unwrap();
            assert!(matches!(
                prepare_templates(&scratch.path, true),
                Err(Error::Transform(TransformError::MaybeUninit))
            ));
            for name in TEMPLATES {
                assert_eq!(
                    read_text(&scratch.path.join(name)).unwrap(),
                    "template\n\n\n"
                );
            }
        }
        fs::write(scratch.path.join("Types.lean"), "clean\n").unwrap();
        fs::write(scratch.path.join("Funs.lean"), "clean\n").unwrap();
        fs::write(scratch.path.join(TEMPLATES[1]), [0xff]).unwrap();
        assert!(matches!(
            prepare_templates(&scratch.path, true),
            Err(Error::Utf8(_))
        ));
        assert_eq!(
            read_text(&scratch.path.join(TEMPLATES[0])).unwrap(),
            "template\n\n\n"
        );
    }

    #[test]
    fn successful_files_are_published_and_staging_is_cleaned() {
        let scratch = scratch();
        let path = scratch.path.join("Types.lean");
        fs::write(&path, QUALIFIER_SOURCE).unwrap();
        run(&root(), "qualify", &[path.as_os_str().to_owned()]).unwrap();
        assert_eq!(
            read_text(&path).unwrap(),
            qualify(QUALIFIER_SOURCE).unwrap()
        );
        for name in TEMPLATES {
            fs::write(scratch.path.join(name), "template λ\n\n").unwrap();
        }
        prepare_templates(&scratch.path, false).unwrap();
        for name in TEMPLATES {
            assert_eq!(read_text(&scratch.path.join(name)).unwrap(), "template λ\n");
        }
        assert_eq!(fs::read_dir(&scratch.path).unwrap().count(), 3);
        let staged = StagedFile::new(&path, "not published").unwrap();
        let temporary = staged.temporary.clone();
        drop(staged);
        assert!(!temporary.exists());
        assert_eq!(
            read_text(&path).unwrap(),
            qualify(QUALIFIER_SOURCE).unwrap()
        );
    }

    #[test]
    fn optional_llbc_retention_preserves_bytes_and_rejects_collisions() {
        let scratch = scratch();
        let input = scratch.path.join("raw.llbc");
        let evidence = scratch.path.join("evidence");
        fs::create_dir(&evidence).unwrap();
        let raw = [0, b'\r', b'\n', 0xff, b' ', b'\n'];
        fs::write(&input, raw).unwrap();
        retain_llbc(None, "dependent-writer", &input).unwrap();
        retain_llbc(None, "dependent-writer", &scratch.path.join("absent.llbc")).unwrap();
        assert_eq!(fs::read_dir(&evidence).unwrap().count(), 0);
        for stage in [
            "dependent-payload",
            "public-controller",
            "public-writer",
            "issy",
            "issy-lifecycle",
            "dependent-writer",
            "dependent-writer-prepared",
        ] {
            retain_llbc(Some(&evidence), stage, &input).unwrap();
            let destination = evidence.join(format!("{stage}.llbc"));
            assert_eq!(fs::read(&destination).unwrap(), raw);
            assert!(matches!(
                retain_llbc(Some(&evidence), stage, &input),
                Err(Error::EvidenceCollision(_))
            ));
            fs::write(&input, b"different").unwrap();
            assert!(matches!(
                retain_llbc(Some(&evidence), stage, &input),
                Err(Error::EvidenceCollision(_))
            ));
            assert_eq!(fs::read(&destination).unwrap(), raw);
            fs::write(&input, raw).unwrap();
        }
        assert!(retain_llbc(Some(&evidence.join("absent")), "issy", &input).is_err());
        assert!(retain_llbc(Some(&evidence), "unknown-stage", &input).is_err());
        assert_eq!(fs::read_dir(&evidence).unwrap().count(), 7);
    }
}
