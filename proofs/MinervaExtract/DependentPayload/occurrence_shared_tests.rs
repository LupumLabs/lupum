use super::*;

const ALLOWANCE: usize = 1_000_000;

fn seed() -> Seed {
    Seed {
        root: Tri::Two,
        ordinal: Ordinal {
            descriptor: Tri::Two,
            child: 1,
        },
    }
}

fn even_level(first: bool) -> Level {
    Level {
        declaration: Decl::OrdinalRoot,
        emissions: vec![Term::OrdinalZero, Term::OrdinalLast],
        nodes: vec![
            Node::Emit {
                release: 0,
                slot: 0,
            },
            Node::Emit {
                release: 0,
                slot: 1,
            },
            Node::Empty,
            Node::Captured { entries: vec![0] },
            Node::Captured { entries: vec![1] },
            Node::Choice { left: 3, right: 4 },
            Node::Choice { left: 5, right: 2 },
        ],
        captures: vec![
            Capture {
                release: 0,
                child: 0,
            },
            Capture {
                release: 0,
                child: if first { 0 } else { 1 },
            },
        ],
        base: 6,
    }
}

fn odd_level(call: usize) -> Level {
    Level {
        declaration: Decl::BitsAt {
            ordinal_level: call,
        },
        emissions: vec![
            Term::BitsFill {
                ordinal_level: call,
                bit: false,
            },
            Term::BitsFill {
                ordinal_level: call,
                bit: true,
            },
        ],
        nodes: vec![
            Node::Emit {
                release: 0,
                slot: 0,
            },
            Node::Emit {
                release: 0,
                slot: 1,
            },
            Node::Captured {
                entries: vec![0, 1],
            },
        ],
        captures: vec![
            Capture {
                release: 0,
                child: 0,
            },
            Capture {
                release: 0,
                child: 1,
            },
        ],
        base: 2,
    }
}

fn first_word(second: bool) -> Vec<SiteTag> {
    vec![
        SiteTag::Left,
        if second {
            SiteTag::Right
        } else {
            SiteTag::Left
        },
        SiteTag::Capture(0),
        SiteTag::Emit,
    ]
}

fn family(n: usize) -> Source {
    let mut source = Source {
        scope: 433,
        seed: seed(),
        levels: Vec::new(),
        plans: Vec::new(),
        routes: Vec::new(),
        root_plan: 0,
    };
    for call in 0..n {
        source.levels.push(if call % 2 == 0 {
            even_level(call == 0)
        } else {
            odd_level(call)
        });
        source.plans.push(Plan {
            level: call,
            kind: PlanKind::Call {
                menu: Menu::Original,
                routes: vec![call, call],
            },
        });
        source.routes.push(Route {
            owner_call: call,
            kind: RouteKind::Closed(call + 1),
        });
    }
    source.plans.push(Plan {
        level: n,
        kind: PlanKind::Done,
    });
    if n >= 2 {
        let reverse = source.plans.len();
        source.plans.push(Plan {
            level: 1,
            kind: PlanKind::Call {
                menu: Menu::SwapCapturedPair,
                routes: vec![1, 1],
            },
        });
        source.routes[0].kind = RouteKind::Select {
            prior_call: 0,
            cases: vec![
                SiteCase {
                    key: SiteKey {
                        plan: 0,
                        word: first_word(false),
                    },
                    next: 1,
                },
                SiteCase {
                    key: SiteKey {
                        plan: 0,
                        word: first_word(true),
                    },
                    next: reverse,
                },
            ],
            otherwise: 1,
        };
    }
    source
}

fn address(n: usize, cut: usize, mask: usize, layout: Layout) -> Address {
    let mut tags = Vec::new();
    for call in 0..cut.min(n) {
        let second = mask.checked_shr(call as u32).unwrap_or(0) & 1 != 0;
        let word = if call % 2 == 0 {
            if call == 0 && layout == Layout::ReassociatedHead {
                if second {
                    vec![
                        SiteTag::Right,
                        SiteTag::Left,
                        SiteTag::Capture(0),
                        SiteTag::Emit,
                    ]
                } else {
                    vec![SiteTag::Left, SiteTag::Capture(0), SiteTag::Emit]
                }
            } else {
                first_word(second)
            }
        } else {
            vec![SiteTag::Capture(usize::from(second)), SiteTag::Emit]
        };
        tags.extend(word.into_iter().map(Tag::Site));
    }
    tags.push(Tag::Stop);
    Address {
        scope: 433,
        cut,
        tags,
    }
}

fn scratch(n: usize, tags: usize) -> Scratch {
    initialize_scratch(n, tags, ALLOWANCE).unwrap().0
}
fn checked(n: usize) -> CheckedSource {
    admit(family(n), ALLOWANCE).unwrap().checked
}
fn exported(view: &CutView<'_, '_>) -> Address {
    encode(view, vec![Tag::Stop; 128], ALLOWANCE)
        .unwrap()
        .address
}
fn sum(work: Work) -> usize {
    work.metadata
        + work.table_reads
        + work.nodes
        + work.input_tags
        + work.tag_writes
        + work.route_cases
        + work.key_tags
        + work.field_reads
        + work.packet_ops
        + work.frame_writes
}

#[test]
fn all_cuts_and_both_layouts_retain_exact_frames_and_restrict() {
    for n in 0..=6 {
        let source = checked(n);
        for mask in 0..(1 << n) {
            for cut in (0..=n + 1).chain([usize::MAX]) {
                for layout in [Layout::Source, Layout::ReassociatedHead] {
                    let input = address(n, cut, mask, layout);
                    let run =
                        select(&source, layout, &input, scratch(n, 4 * n + 1), ALLOWANCE).unwrap();
                    let current = view(&run, layout);
                    assert_eq!(frame_count(&current), cut.min(n));
                    assert_eq!(exported(&current), input);
                    assert!(std::ptr::eq(retained_source(&current), &source));
                    let moved = transport(&current);
                    let other = if layout == Layout::Source {
                        Layout::ReassociatedHead
                    } else {
                        Layout::Source
                    };
                    assert_eq!(exported(&moved), address(n, cut, mask, other));
                    assert_eq!(exported(&transport(&moved)), input);
                    if frame_count(&current) > 0 {
                        assert!(std::ptr::eq(
                            frame(&current, 0).unwrap(),
                            frame(&moved, 0).unwrap()
                        ));
                    }
                    let work = run_work(&run);
                    assert_eq!(work.0.spent, sum(work.0));
                    assert_eq!(work.0.spent + work.1, ALLOWANCE);
                    for m in 0..=cut.min(n) {
                        let prefix = restrict(&current, m).unwrap();
                        assert_eq!(exported(&prefix), address(n, m, mask, layout));
                        assert_eq!(
                            exported(&transport(&prefix)),
                            exported(&restrict(&moved, m).unwrap())
                        );
                        for earlier in 0..=m {
                            assert_eq!(
                                exported(&restrict(&prefix, earlier).unwrap()),
                                address(n, earlier, mask, layout)
                            );
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn equal_parent_packets_capture_opposite_ordered_actual_sources() {
    let source = checked(4);
    let left = select(
        &source,
        Layout::Source,
        &address(4, 4, 0, Layout::Source),
        scratch(4, 16),
        ALLOWANCE,
    )
    .unwrap();
    let right = select(
        &source,
        Layout::Source,
        &address(4, 4, 1, Layout::Source),
        scratch(4, 16),
        ALLOWANCE,
    )
    .unwrap();
    let l = view(&left, Layout::Source);
    let r = view(&right, Layout::Source);
    assert_eq!(frame(&l, 0).unwrap().packet, frame(&r, 0).unwrap().packet);
    assert_ne!(
        frame(&l, 0).unwrap().next.plan,
        frame(&r, 0).unwrap().next.plan
    );
    assert_eq!(frame(&l, 0).unwrap().next.capture_end, 1);
    assert_eq!(frame(&r, 0).unwrap().next.capture_end, 1);
    assert_eq!(
        frame(&l, 1).unwrap().packet,
        Packet::Bits {
            origin: Ordinal {
                descriptor: Tri::Two,
                child: 0
            },
            data: BitsData::One(false)
        }
    );
    assert_eq!(
        frame(&r, 1).unwrap().packet,
        Packet::Bits {
            origin: Ordinal {
                descriptor: Tri::Two,
                child: 0
            },
            data: BitsData::One(true)
        }
    );
    let last = select(
        &source,
        Layout::Source,
        &address(4, 4, 4, Layout::Source),
        scratch(4, 16),
        ALLOWANCE,
    )
    .unwrap();
    assert!(matches!(
        frame(&view(&last, Layout::Source), 3).unwrap().packet,
        Packet::Bits {
            origin: Ordinal { child: 3, .. },
            data: BitsData::Four(false, false, false, false)
        }
    ));
    assert!(matches!(
        frame(&l, 3).unwrap().packet,
        Packet::Bits {
            origin: Ordinal { child: 0, .. },
            data: BitsData::One(false)
        }
    ));
}

#[test]
fn dead_tail_retains_live_deeper_cuts_and_release_maxima() {
    let mut raw = family(6);
    raw.levels[4].base = 2; // Empty; later metadata is still present and checked.
    raw.levels[0].captures[0].release = 9;
    raw.levels[1].captures[0].release = 3;
    raw.levels[2].nodes[0] = Node::Emit {
        release: 12,
        slot: 0,
    };
    raw.levels[3].captures[0].release = 1;
    let source = admit(raw, ALLOWANCE).unwrap().checked;
    let run = select(
        &source,
        Layout::Source,
        &address(6, 4, 0, Layout::Source),
        scratch(6, 24),
        ALLOWANCE,
    )
    .unwrap();
    let live = view(&run, Layout::Source);
    assert_eq!(release(&live), 12);
    assert!(!available(&live, 11));
    assert!(available(&live, 12));
    let one = restrict(&restrict(&live, 3).unwrap(), 1).unwrap();
    assert_eq!(release(&one), 9);
    assert_eq!(exported(&one), exported(&restrict(&live, 1).unwrap()));
    assert!(matches!(
        select(
            &source,
            Layout::Source,
            &address(6, 5, 0, Layout::Source),
            scratch(6, 24),
            ALLOWANCE
        ),
        Err(Refusal {
            error: Error::Path,
            committed_frames: 4,
            ..
        })
    ));
    assert_eq!(restrict(&live, 5).unwrap_err(), Error::Restriction);
}

#[test]
fn every_query_budget_and_capacity_threshold_returns_owned_committed_scratch() {
    let source = checked(4);
    let input = address(4, 4, 1, Layout::ReassociatedHead);
    let reference = select(
        &source,
        Layout::ReassociatedHead,
        &input,
        scratch(4, 16),
        ALLOWANCE,
    )
    .unwrap();
    let needed = run_work(&reference).0.spent;
    for budget in 0..=needed {
        let initial = scratch(4, 16);
        let frame_backing = initial.frames.as_ptr();
        let tag_backing = initial.tags.as_ptr();
        match select(&source, Layout::ReassociatedHead, &input, initial, budget) {
            Ok(run) => {
                assert_eq!(budget, needed);
                assert_eq!(run.remaining, 0);
            }
            Err(refusal) => {
                assert_eq!(refusal.error, Error::Resource);
                assert_eq!(refusal.work.spent, budget);
                assert_eq!(refusal.remaining, 0);
                assert_eq!(refusal.work.spent, sum(refusal.work));
                let mut end = 0;
                for index in 0..refusal.committed_frames {
                    let current = frame_at(&refusal.scratch, index).unwrap();
                    assert_eq!(current.site_start, end);
                    end = current.site_end;
                    assert_eq!(current.next.capture_end, index + 1);
                }
                assert_eq!(end, refusal.committed_tags);
                let recovered = recover_refusal(refusal);
                assert_eq!(recovered.frames.as_ptr(), frame_backing);
                assert_eq!(recovered.tags.as_ptr(), tag_backing);
                // Reuse does not clear or scan old full slots.
                assert!(
                    select(&source, Layout::ReassociatedHead, &input, recovered, needed).is_ok()
                );
            }
        }
    }
    for frames in 0..4 {
        assert!(
            matches!(select(&source, Layout::ReassociatedHead, &input, scratch(frames, 16), ALLOWANCE), Err(Refusal { error: Error::Capacity, committed_frames, .. }) if committed_frames == frames)
        );
    }
    for tags in 0..12 {
        assert!(matches!(
            select(
                &source,
                Layout::ReassociatedHead,
                &input,
                scratch(4, tags),
                ALLOWANCE
            ),
            Err(Refusal {
                error: Error::Capacity,
                ..
            })
        ));
    }
    let run = select(
        &source,
        Layout::ReassociatedHead,
        &input,
        scratch(4, 12),
        needed,
    )
    .unwrap();
    let current = view(&run, Layout::ReassociatedHead);
    let emitted = input.tags.len();
    for budget in 0..emitted {
        let fail = encode(&current, vec![Tag::Stop; emitted], budget).unwrap_err();
        assert_eq!(fail.error, Error::Resource);
        assert_eq!(fail.written, budget);
        assert_eq!(fail.remaining, 0);
    }
    for capacity in 0..emitted {
        let fail = encode(&current, vec![Tag::Stop; capacity], emitted).unwrap_err();
        assert_eq!(fail.error, Error::Capacity);
        assert_eq!(fail.written, capacity);
    }
    assert_eq!(
        encode(&current, vec![Tag::Stop; emitted], emitted)
            .unwrap()
            .address,
        input
    );
    assert!(matches!(
        initialize_scratch(usize::MAX, 1, 0),
        Err(Error::Overflow)
    ));
    assert!(matches!(initialize_scratch(1, 1, 1), Err(Error::Resource)));
}

#[test]
fn admission_checks_unused_data_exact_origins_and_route_coordinates() {
    let base = family(4);
    let mut controls: Vec<(Source, fn(AdmissionError) -> bool)> = Vec::new();
    let mut bad = base.clone();
    bad.seed.ordinal.descriptor = Tri::One;
    controls.push((bad, |e| matches!(e, AdmissionError::Seed)));
    let mut bad = base.clone();
    bad.levels[3].declaration = Decl::BitsAt { ordinal_level: 5 };
    controls.push((bad, |e| {
        matches!(e, AdmissionError::Declaration { level: 3 })
    }));
    let mut bad = base.clone();
    bad.levels[3].emissions.push(Term::BitsFill {
        ordinal_level: 0,
        bit: false,
    });
    controls.push((bad, |e| {
        matches!(e, AdmissionError::Term { level: 3, slot: 2 })
    }));
    let mut bad = base.clone();
    bad.levels[2]
        .emissions
        .push(Term::OrdinalField { level: 2 });
    controls.push((bad, |e| matches!(e, AdmissionError::Term { level: 2, .. })));
    let mut bad = base.clone();
    bad.levels[3].captures.push(Capture {
        release: 0,
        child: usize::MAX,
    });
    controls.push((bad, |e| {
        matches!(e, AdmissionError::Capture { level: 3, .. })
    }));
    let mut bad = base.clone();
    bad.levels[2].nodes.push(Node::Gate {
        release: 0,
        child: 7,
    });
    controls.push((bad, |e| matches!(e, AdmissionError::Node { level: 2, .. })));
    let mut bad = base.clone();
    bad.plans.push(Plan {
        level: 0,
        kind: PlanKind::Done,
    });
    controls.push((bad, |e| matches!(e, AdmissionError::Plan { .. })));
    let mut bad = base.clone();
    bad.routes.push(Route {
        owner_call: 3,
        kind: RouteKind::Closed(0),
    });
    controls.push((bad, |e| matches!(e, AdmissionError::Route { .. })));
    for field in 0..4 {
        let mut bad = base.clone();
        if let RouteKind::Select { cases, .. } = &mut bad.routes[0].kind {
            match field {
                0 => cases[0].key.plan = 1,
                1 => cases[0].key.word.push(SiteTag::Emit),
                2 => cases[0].next = 0,
                _ => cases.push(cases[0].clone()),
            }
        }
        controls.push((bad, |e| {
            matches!(
                e,
                AdmissionError::CaseKey { .. } | AdmissionError::DuplicateKey { .. }
            )
        }));
    }
    for (bad, expected) in controls {
        let refusal = admit(bad, ALLOWANCE).unwrap_err();
        assert!(expected(refusal.error), "{:?}", refusal.error);
        assert_eq!(refusal.work.spent, sum(refusal.work));
    }
    let admitted = admit(base.clone(), ALLOWANCE).unwrap();
    for budget in 0..admitted.work.spent {
        let refusal = admit(base.clone(), budget).unwrap_err();
        assert_eq!(refusal.error, AdmissionError::Resource);
        assert_eq!(refusal.work.spent, budget);
        assert_eq!(refusal.source, base);
    }
}

#[test]
fn malformed_words_never_become_valid_prefixes_or_panics() {
    let source = checked(2);
    let alphabet = [
        Tag::Site(SiteTag::Left),
        Tag::Site(SiteTag::Right),
        Tag::Site(SiteTag::Gate),
        Tag::Site(SiteTag::Capture(0)),
        Tag::Site(SiteTag::Capture(1)),
        Tag::Site(SiteTag::Emit),
        Tag::Stop,
    ];
    for layout in [Layout::Source, Layout::ReassociatedHead] {
        for cut in 0..=3 {
            for len in 0..=5u32 {
                for mut word in 0..alphabet.len().pow(len) {
                    let tags = (0..len)
                        .map(|_| {
                            let tag = alphabet[word % alphabet.len()];
                            word /= alphabet.len();
                            tag
                        })
                        .collect();
                    let input = Address {
                        scope: 433,
                        cut,
                        tags,
                    };
                    match select(&source, layout, &input, scratch(2, 12), ALLOWANCE) {
                        Ok(run) => {
                            assert_eq!(exported(&view(&run, layout)), input);
                            assert!((0..4).any(|mask| address(2, cut, mask, layout) == input));
                        }
                        Err(refusal) => assert_eq!(refusal.error, Error::Path),
                    }
                }
            }
        }
    }
    let mut wrong_scope = address(2, 0, 0, Layout::Source);
    wrong_scope.scope = 434;
    assert!(matches!(
        select(&source, Layout::Source, &wrong_scope, scratch(0, 0), 0),
        Err(Refusal {
            error: Error::Scope,
            ..
        })
    ));
}

#[test]
fn admitted_irrelevant_branches_do_not_change_query_work_or_source_binding() {
    let first_raw = family(4);
    let mut more_raw = first_raw.clone();
    for _ in 0..2048 {
        more_raw.levels[2].nodes.push(Node::Emit {
            release: 999,
            slot: 0,
        });
    }
    let first = admit(first_raw, ALLOWANCE).unwrap();
    let more = admit(more_raw, ALLOWANCE).unwrap();
    assert_eq!(first.checked.source.scope, more.checked.source.scope);
    assert_eq!(more.work.metadata - first.work.metadata, 2048);
    let input = address(4, 4, 0, Layout::Source);
    let left = select(
        &first.checked,
        Layout::Source,
        &input,
        scratch(4, 16),
        ALLOWANCE,
    )
    .unwrap();
    let right = select(
        &more.checked,
        Layout::Source,
        &input,
        scratch(4, 16),
        ALLOWANCE,
    )
    .unwrap();
    assert_eq!(run_work(&left), run_work(&right));
    assert!(!std::ptr::eq(
        retained_source(&view(&left, Layout::Source)),
        retained_source(&view(&right, Layout::Source))
    ));
    assert_eq!(
        exported(&transport(&view(&left, Layout::Source))),
        exported(&transport(&view(&right, Layout::Source)))
    );
}

#[test]
fn gate_releases_actual_headassoc_menus_prior_routes_and_whole_field_reads() {
    let mut raw = family(4);
    // A real continuation HeadAssoc menu keeps its own word; only root rewrites.
    if let PlanKind::Call { menu, .. } = &mut raw.plans[2].kind {
        *menu = Menu::HeadAssoc;
    }
    raw.levels[2].emissions[0] = Term::OrdinalField { level: 1 };
    raw.levels[3].emissions[0] = Term::BitsPattern {
        ordinal_level: 3,
        head: true,
        rest: false,
    };
    raw.levels[3].emissions[1] = Term::BitsFill {
        ordinal_level: 3,
        bit: false,
    };
    let gate = raw.levels[1].nodes.len();
    raw.levels[1].nodes.push(Node::Gate {
        release: 17,
        child: 0,
    });
    raw.levels[1].captures[0].child = gate;
    // Captured base must have higher rank than the new gate.
    let base = raw.levels[1].nodes.len();
    raw.levels[1].nodes.push(Node::Captured {
        entries: vec![0, 1],
    });
    raw.levels[1].base = base;
    let fallback = raw.plans.len();
    raw.plans.push(Plan {
        level: 3,
        kind: PlanKind::Call {
            menu: Menu::SwapCapturedPair,
            routes: vec![3, 3],
        },
    });
    raw.routes[2].kind = RouteKind::Select {
        prior_call: 0,
        cases: vec![SiteCase {
            key: SiteKey {
                plan: 0,
                word: first_word(false),
            },
            next: 3,
        }],
        otherwise: fallback,
    };
    // The old captured node is unreachable but its rank obligation remains.
    raw.levels[1].nodes[2] = Node::Empty;
    let source = admit(raw, ALLOWANCE).unwrap().checked;
    let input = Address {
        scope: 433,
        cut: 4,
        tags: vec![
            Tag::Site(SiteTag::Left),
            Tag::Site(SiteTag::Left),
            Tag::Site(SiteTag::Capture(0)),
            Tag::Site(SiteTag::Emit),
            Tag::Site(SiteTag::Capture(0)),
            Tag::Site(SiteTag::Gate),
            Tag::Site(SiteTag::Emit),
            Tag::Site(SiteTag::Left),
            Tag::Site(SiteTag::Capture(0)),
            Tag::Site(SiteTag::Emit),
            Tag::Site(SiteTag::Capture(0)),
            Tag::Site(SiteTag::Emit),
            Tag::Stop,
        ],
    };
    let run = select(&source, Layout::Source, &input, scratch(4, 20), ALLOWANCE).unwrap();
    let current = view(&run, Layout::Source);
    assert_eq!(release(&current), 17);
    assert_eq!(
        frame(&current, 2).unwrap().packet,
        frame(&current, 0).unwrap().packet
    );
    assert!(matches!(
        frame(&current, 3).unwrap().packet,
        Packet::Bits {
            data: BitsData::One(true),
            ..
        }
    ));
    assert_eq!(exported(&current), input);
    assert_eq!(frame(&current, 2).unwrap().incoming.capture_end, 2);
    assert_eq!(frame(&current, 2).unwrap().next.plan, 3);
    assert_eq!(frame(&current, 3).unwrap().incoming.plan, 3);
    assert_eq!(frame(&current, 3).unwrap().emit_slot, 0);

    // Distinct equal-valued root sites reach the same current call with the
    // same packets, but the prior-call case selects a different next menu.
    let mut fallback_input = Address {
        scope: input.scope,
        cut: input.cut,
        tags: input.tags.clone(),
    };
    fallback_input.tags[1] = Tag::Site(SiteTag::Right);
    fallback_input.tags[4] = Tag::Site(SiteTag::Capture(1));
    let fallback_run = select(
        &source,
        Layout::Source,
        &fallback_input,
        scratch(4, 20),
        ALLOWANCE,
    )
    .unwrap();
    let fallback_view = view(&fallback_run, Layout::Source);
    for index in 0..3 {
        assert_eq!(
            frame(&current, index).unwrap().packet,
            frame(&fallback_view, index).unwrap().packet
        );
    }
    assert_eq!(frame(&fallback_view, 2).unwrap().incoming.plan, 2);
    assert_eq!(frame(&fallback_view, 2).unwrap().next.plan, fallback);
    assert_eq!(frame(&fallback_view, 3).unwrap().incoming.plan, fallback);
    assert_eq!(frame(&fallback_view, 3).unwrap().incoming.capture_end, 3);
    assert_eq!(frame(&fallback_view, 3).unwrap().emit_slot, 1);
    assert!(matches!(
        frame(&fallback_view, 3).unwrap().packet,
        Packet::Bits {
            data: BitsData::One(false),
            ..
        }
    ));
    assert_eq!(release(&fallback_view), 17);
    assert_eq!(exported(&fallback_view), fallback_input);
}

#[test]
fn finite_packets_keep_every_bit_and_refuse_bad_ordinals() {
    for root in [Tri::Zero, Tri::One, Tri::Two] {
        for child in 0..shared_seed::width(root) {
            let origin = Ordinal {
                descriptor: root,
                child,
            };
            let packet = shared_seed::bits(origin, true, false).unwrap();
            let expected = match child {
                0 => BitsData::One(true),
                1 => BitsData::Two(true, false),
                2 => BitsData::Three(true, false, false),
                _ => BitsData::Four(true, false, false, false),
            };
            assert_eq!(
                packet,
                Packet::Bits {
                    origin,
                    data: expected
                }
            );
        }
        assert_eq!(
            shared_seed::bits(
                Ordinal {
                    descriptor: root,
                    child: shared_seed::width(root)
                },
                true,
                false
            ),
            None
        );
    }
}

#[test]
fn family_source_and_selected_path_charges_scale_with_lexical_depth() {
    for n in [0, 1, 2, 3, 4, 8, 16, 32, 64, 128, 256, 512] {
        let raw = family(n);
        let mut stored = 2 + raw.plans.len() + raw.routes.len();
        for level in &raw.levels {
            stored += 1 + level.emissions.len() + level.nodes.len() + level.captures.len();
            for node in &level.nodes {
                if let Node::Captured { entries } = node {
                    stored += entries.len();
                }
            }
        }
        for plan in &raw.plans {
            if let PlanKind::Call { routes, .. } = &plan.kind {
                stored += routes.len();
            }
        }
        for route in &raw.routes {
            if let RouteKind::Select { cases, .. } = &route.kind {
                stored += 1 + cases.len();
                for case in cases {
                    stored += 1 + case.key.word.len();
                }
            }
        }
        assert!(stored <= 24 * n + 16, "n={n} stored={stored}");
        let admitted = admit(raw, ALLOWANCE).unwrap();
        assert!(admitted.work.spent <= 32 * n + 64);
        let input = address(n, n, 0, Layout::Source);
        let run = select(
            &admitted.checked,
            Layout::Source,
            &input,
            scratch(n, 4 * n),
            ALLOWANCE,
        )
        .unwrap();
        assert_eq!(run_sizes(&run).0, n);
        let work = run_work(&run).0;
        assert_eq!(work.frame_writes, n);
        assert_eq!(work.packet_ops, n);
        assert!(work.spent <= 32 * n + 16, "n={n} work={work:?}");
        assert!(run_sizes(&run).1 <= 4 * n);
    }
}

fn dead_family(n: usize, dead: usize) -> Source {
    let mut raw = family(n);
    raw.levels[dead].captures.clear();
    if dead == 0 {
        raw.levels[0].nodes = vec![
            Node::Empty,
            Node::Choice { left: 0, right: 0 },
            Node::Choice { left: 1, right: 0 },
        ];
        raw.levels[0].base = 2;
        raw.routes[0].kind = RouteKind::Closed(1);
    } else {
        raw.levels[dead].nodes = vec![Node::Empty];
        raw.levels[dead].base = 0;
    }
    if dead == 1 && n >= 2 {
        raw.plans[n + 1].kind = PlanKind::Call {
            menu: Menu::Original,
            routes: vec![1, 1],
        };
    }
    raw
}

#[test]
fn exact_dead_family_including_empty_head_and_first_tail_admits_every_live_cut() {
    for n in 1..=6 {
        for dead in 0..n {
            let source = admit(dead_family(n, dead), ALLOWANCE).unwrap().checked;
            assert_eq!(source.source.levels.len(), n);
            assert_eq!(source.source.levels[dead].emissions.len(), 2);
            for cut in 0..=dead {
                for mask in 0..(1 << cut) {
                    for layout in [Layout::Source, Layout::ReassociatedHead] {
                        let input = address(n, cut, mask, layout);
                        let run = select(&source, layout, &input, scratch(cut, 4 * cut), ALLOWANCE)
                            .unwrap();
                        let prefix = view(&run, layout);
                        assert_eq!(frame_count(&prefix), cut);
                        assert_eq!(release(&prefix), 0);
                        assert_eq!(exported(&prefix), input);
                        for earlier in 0..=cut {
                            let retained = restrict(&prefix, earlier).unwrap();
                            let moved = transport(&prefix);
                            assert_eq!(
                                exported(&transport(&retained)),
                                exported(&restrict(&moved, earlier).unwrap())
                            );
                        }
                    }
                }
            }
            for cut in (dead + 1..=n + 1).chain([usize::MAX]) {
                for layout in [Layout::Source, Layout::ReassociatedHead] {
                    let input = address(n, cut, 0, layout);
                    let refusal =
                        select(&source, layout, &input, scratch(n, 4 * n), ALLOWANCE).unwrap_err();
                    assert_eq!(refusal.error, Error::Path);
                    assert_eq!(refusal.committed_frames, dead);
                }
            }
        }
    }
}
