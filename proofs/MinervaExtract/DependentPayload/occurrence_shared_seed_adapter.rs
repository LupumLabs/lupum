//! Retain an actual native completion beside its concrete logical bootstrap.

#[path = "collection.rs"]
pub mod collection;
#[path = "continuation.rs"]
pub mod continuation;

use super::shared_seed::{Ordinal, Seed, Tri};
use collection::{Payload, Trit};
use continuation::{Advanced, Completion, Quart};

/// The seed carries packet data; the original borrow retains the native record.
#[derive(Debug)]
pub struct NativeSeed<'a> {
    original: &'a Completion,
    seed: Seed,
}

impl<'a> NativeSeed<'a> {
    pub fn original(&self) -> &'a Completion {
        self.original
    }

    pub fn seed(&self) -> Seed {
        self.seed
    }
}

/// Decode the actual selected descriptor and whole advancement without rerunning
/// the producer. Core admission checks the resulting seed independently.
#[cfg_attr(minerva_verify, charon::start_from)]
pub fn from_completion(original: &Completion) -> NativeSeed<'_> {
    let root = match original.selected() {
        Payload::Zero => Tri::Zero,
        Payload::One(_) => Tri::One,
        Payload::Two(_) => Tri::Two,
    };
    let ordinal = match original.advanced() {
        Advanced::Zero(bit) => Ordinal {
            descriptor: Tri::Zero,
            child: if bit { 1 } else { 0 },
        },
        Advanced::One(trit) => Ordinal {
            descriptor: Tri::One,
            child: match trit {
                Trit::Zero => 0,
                Trit::One => 1,
                Trit::Two => 2,
            },
        },
        Advanced::Two(quart) => Ordinal {
            descriptor: Tri::Two,
            child: match quart {
                Quart::Zero => 0,
                Quart::One => 1,
                Quart::Two => 2,
                Quart::Three => 3,
            },
        },
    };
    NativeSeed {
        original,
        seed: Seed { root, ordinal },
    }
}

/// Binding checks the bootstrap of this supplied source; it chooses no source.
#[derive(Debug)]
pub struct NativeSource<'a> {
    native: NativeSeed<'a>,
    checked: super::CheckedSource,
}

/// A mismatch returns the same checked source and retains the original borrow.
#[derive(Debug)]
pub struct BindRefusal<'a> {
    native: NativeSeed<'a>,
    checked: super::CheckedSource,
}

impl<'a> NativeSource<'a> {
    #[cfg_attr(minerva_verify, charon::start_from)]
    pub fn original(&self) -> &'a Completion {
        self.native.original()
    }

    pub fn seed(&self) -> Seed {
        self.native.seed()
    }
}

impl<'a> BindRefusal<'a> {
    pub fn original(&self) -> &'a Completion {
        self.native.original()
    }

    pub fn recover(self) -> super::CheckedSource {
        self.checked
    }
}

#[cfg_attr(minerva_verify, charon::start_from)]
pub fn bind_source<'a>(
    original: &'a Completion,
    checked: super::CheckedSource,
) -> Result<NativeSource<'a>, BindRefusal<'a>> {
    let native = from_completion(original);
    let expected = native.seed();
    let actual = super::checked_seed(&checked);
    if !super::shared_seed::tri_equal(expected.root, actual.root)
        || !super::shared_seed::tri_equal(expected.ordinal.descriptor, actual.ordinal.descriptor)
        || expected.ordinal.child != actual.ordinal.child
    {
        return Err(BindRefusal { native, checked });
    }
    Ok(NativeSource { native, checked })
}

#[derive(Debug)]
pub struct NativeRun<'s, 'a> {
    source: &'s NativeSource<'a>,
    run: super::Run<'s>,
}

#[derive(Debug)]
pub struct NativeRefusal<'s, 'a> {
    source: &'s NativeSource<'a>,
    refusal: super::Refusal,
}

#[derive(Debug)]
pub struct NativeCutView<'r, 's, 'a> {
    source: &'s NativeSource<'a>,
    view: super::CutView<'r, 's>,
}

#[cfg_attr(minerva_verify, charon::start_from)]
pub fn select_native<'s, 'a>(
    source: &'s NativeSource<'a>,
    layout: super::Layout,
    address: &super::Address,
    scratch: super::Scratch,
    remaining: usize,
) -> Result<NativeRun<'s, 'a>, NativeRefusal<'s, 'a>> {
    match super::select(&source.checked, layout, address, scratch, remaining) {
        Ok(run) => Ok(NativeRun { source, run }),
        Err(refusal) => Err(NativeRefusal { source, refusal }),
    }
}

impl<'s, 'a> NativeRun<'s, 'a> {
    #[cfg_attr(minerva_verify, charon::start_from)]
    pub fn original(&self) -> &'a Completion {
        self.source.original()
    }

    pub fn work(&self) -> (super::Work, usize) {
        super::run_work(&self.run)
    }

    pub fn sizes(&self) -> (usize, usize) {
        super::run_sizes(&self.run)
    }

    pub fn recover(self) -> super::Scratch {
        super::recover(self.run)
    }
}

impl<'s, 'a> NativeRefusal<'s, 'a> {
    #[cfg_attr(minerva_verify, charon::start_from)]
    pub fn original(&self) -> &'a Completion {
        self.source.original()
    }

    pub fn error(&self) -> super::Error {
        self.refusal.error
    }

    pub fn work(&self) -> (super::Work, usize) {
        (self.refusal.work, self.refusal.remaining)
    }

    pub fn committed(&self) -> (usize, usize) {
        (self.refusal.committed_frames, self.refusal.committed_tags)
    }

    pub fn recover(self) -> super::Scratch {
        super::recover_refusal(self.refusal)
    }
}

#[cfg_attr(minerva_verify, charon::start_from)]
pub fn view_native<'r, 's, 'a>(
    run: &'r NativeRun<'s, 'a>,
    layout: super::Layout,
) -> NativeCutView<'r, 's, 'a> {
    NativeCutView {
        source: run.source,
        view: super::view(&run.run, layout),
    }
}

#[cfg_attr(minerva_verify, charon::start_from)]
pub fn restrict_native<'r, 's, 'a>(
    view: &NativeCutView<'r, 's, 'a>,
    cut: usize,
) -> Result<NativeCutView<'r, 's, 'a>, super::Error> {
    match super::restrict(&view.view, cut) {
        Ok(restricted) => Ok(NativeCutView {
            source: view.source,
            view: restricted,
        }),
        Err(error) => Err(error),
    }
}

#[cfg_attr(minerva_verify, charon::start_from)]
pub fn transport_native<'r, 's, 'a>(view: &NativeCutView<'r, 's, 'a>) -> NativeCutView<'r, 's, 'a> {
    NativeCutView {
        source: view.source,
        view: super::transport(&view.view),
    }
}

impl<'r, 's, 'a> NativeCutView<'r, 's, 'a> {
    #[cfg_attr(minerva_verify, charon::start_from)]
    pub fn original(&self) -> &'a Completion {
        self.source.original()
    }

    #[cfg_attr(minerva_verify, charon::start_from)]
    pub fn retained_source(&self) -> &'s NativeSource<'a> {
        self.source
    }

    pub fn frame_count(&self) -> usize {
        super::frame_count(&self.view)
    }

    pub fn frame(&self, index: usize) -> Option<&'r super::Frame> {
        super::frame(&self.view, index)
    }

    pub fn release(&self) -> usize {
        super::release(&self.view)
    }

    pub fn available(&self, endpoint: usize) -> bool {
        super::available(&self.view, endpoint)
    }

    pub fn encode(
        &self,
        buffer: Vec<super::Tag>,
        remaining: usize,
    ) -> Result<super::Encoding, super::EncodingRefusal> {
        super::encode(&self.view, buffer, remaining)
    }
}

#[cfg(test)]
mod tests {
    use super::super as core;
    use super::super::shared_seed::seed_valid;
    use super::*;
    use collection::Input;

    const ALLOWANCE: usize = 10_000;

    fn completed() -> Completion {
        continuation::run(Input::Two, 5, 2, &mut 6).unwrap()
    }

    fn checked(seed: Seed) -> core::CheckedSource {
        core::admit(
            core::Source {
                scope: 433,
                seed,
                levels: vec![
                    core::Level {
                        declaration: core::Decl::OrdinalRoot,
                        emissions: vec![core::Term::OrdinalZero, core::Term::OrdinalLast],
                        nodes: vec![
                            core::Node::Emit {
                                release: 3,
                                slot: 0,
                            },
                            core::Node::Emit {
                                release: 5,
                                slot: 1,
                            },
                            core::Node::Choice { left: 0, right: 1 },
                            core::Node::Empty,
                            core::Node::Choice { left: 2, right: 3 },
                        ],
                        captures: vec![core::Capture {
                            release: 99,
                            child: 0,
                        }],
                        base: 4,
                    },
                    core::Level {
                        declaration: core::Decl::BitsAt { ordinal_level: 1 },
                        emissions: vec![core::Term::BitsPattern {
                            ordinal_level: 1,
                            head: true,
                            rest: false,
                        }],
                        nodes: vec![core::Node::Emit {
                            release: 7,
                            slot: 0,
                        }],
                        captures: vec![core::Capture {
                            release: 101,
                            child: 0,
                        }],
                        base: 0,
                    },
                ],
                plans: vec![
                    core::Plan {
                        level: 0,
                        kind: core::PlanKind::Call {
                            menu: core::Menu::Original,
                            routes: vec![0, 0],
                        },
                    },
                    core::Plan {
                        level: 1,
                        kind: core::PlanKind::Call {
                            menu: core::Menu::Original,
                            routes: vec![1],
                        },
                    },
                    core::Plan {
                        level: 2,
                        kind: core::PlanKind::Done,
                    },
                ],
                routes: vec![
                    core::Route {
                        owner_call: 0,
                        kind: core::RouteKind::Closed(1),
                    },
                    core::Route {
                        owner_call: 1,
                        kind: core::RouteKind::Closed(2),
                    },
                ],
                root_plan: 0,
            },
            ALLOWANCE,
        )
        .unwrap()
        .checked
    }

    fn table_backing(checked: &core::CheckedSource) -> Vec<*const ()> {
        let source = core::raw_source(checked);
        let mut backing = vec![
            source.levels.as_ptr().cast(),
            source.plans.as_ptr().cast(),
            source.routes.as_ptr().cast(),
        ];
        for level in &source.levels {
            backing.extend([
                level.emissions.as_ptr().cast(),
                level.nodes.as_ptr().cast(),
                level.captures.as_ptr().cast(),
            ]);
        }
        for plan in &source.plans {
            if let core::PlanKind::Call { routes, .. } = &plan.kind {
                backing.push(routes.as_ptr().cast());
            }
        }
        backing
    }

    fn address(cut: usize) -> core::Address {
        let mut tags = vec![];
        if cut > 0 {
            tags.extend([
                core::Tag::Site(core::SiteTag::Left),
                core::Tag::Site(core::SiteTag::Left),
                core::Tag::Site(core::SiteTag::Emit),
            ]);
        }
        if cut > 1 {
            tags.push(core::Tag::Site(core::SiteTag::Emit));
        }
        tags.push(core::Tag::Stop);
        core::Address {
            scope: 433,
            cut,
            tags,
        }
    }

    fn scratch() -> core::Scratch {
        core::initialize_scratch(2, 8, ALLOWANCE).unwrap().0
    }

    fn exported(view: &NativeCutView<'_, '_, '_>) -> core::Address {
        view.encode(vec![core::Tag::Stop; 8], ALLOWANCE)
            .unwrap()
            .address
    }

    #[test]
    fn native_bootstrap_retains_the_whole_original_and_collection_backing() {
        let mut allowance = 6;
        let completed = continuation::run(Input::Two, 5, 2, &mut allowance).unwrap();
        let backing = completed.collection().values().as_ptr();
        let bound = from_completion(&completed);
        assert!(std::ptr::eq(bound.original(), &completed));
        assert_eq!(bound.original().collection().values().as_ptr(), backing);
        assert_eq!(bound.original().selected(), Payload::Two(Trit::Zero));
        assert_eq!(bound.original().advanced(), Advanced::Two(Quart::One));
        assert_eq!(
            bound.seed(),
            Seed {
                root: Tri::Two,
                ordinal: Ordinal {
                    descriptor: Tri::Two,
                    child: 1,
                },
            }
        );
        assert!(seed_valid(bound.seed()));
        assert_eq!(allowance, 0);
    }

    #[test]
    fn every_native_return_fibre_supplies_an_admitted_seed() {
        let cases = [
            (Input::Zero, 0, Tri::Zero, 1),
            (Input::One, 0, Tri::One, 1),
            (Input::One, 1, Tri::One, 2),
            (Input::Two, 2, Tri::Two, 1),
            (Input::Two, 3, Tri::Two, 2),
            (Input::Two, 4, Tri::Two, 3),
        ];
        for (input, index, descriptor, child) in cases {
            let mut allowance = 10;
            let completed = continuation::run(input, 5, index, &mut allowance).unwrap();
            let bound = from_completion(&completed);
            assert!(std::ptr::eq(bound.original(), &completed));
            assert_eq!(
                bound.seed(),
                Seed {
                    root: descriptor,
                    ordinal: Ordinal { descriptor, child },
                }
            );
            assert!(seed_valid(bound.seed()));
        }
    }

    #[test]
    fn the_selected_payload_determines_the_seed_descriptor() {
        let mut allowance = 6;
        let completed = continuation::run(Input::Two, 5, 0, &mut allowance).unwrap();
        let bound = from_completion(&completed);
        assert_eq!(bound.original().collection().input(), Input::Two);
        assert_eq!(bound.original().selected(), Payload::One(false));
        assert_eq!(bound.seed().root, Tri::One);
        assert_eq!(bound.seed().ordinal.descriptor, Tri::One);
        assert_eq!(bound.seed().ordinal.child, 1);
    }

    #[test]
    fn equal_seed_values_keep_distinct_original_completion_borrows() {
        let mut first_allowance = 6;
        let mut second_allowance = 6;
        let first = continuation::run(Input::Two, 5, 2, &mut first_allowance).unwrap();
        let second = continuation::run(Input::Two, 5, 2, &mut second_allowance).unwrap();
        let left = from_completion(&first);
        let right = from_completion(&second);
        assert_eq!(left.seed(), right.seed());
        assert!(!std::ptr::eq(left.original(), right.original()));
        assert_ne!(
            left.original().collection().values().as_ptr(),
            right.original().collection().values().as_ptr()
        );
    }

    #[test]
    fn binding_mismatch_returns_exact_checked_tables_and_original_completion() {
        let completed = completed();
        let native_backing = completed.collection().values().as_ptr();
        for seed in [
            Seed {
                root: Tri::One,
                ordinal: Ordinal {
                    descriptor: Tri::One,
                    child: 1,
                },
            },
            Seed {
                root: Tri::Two,
                ordinal: Ordinal {
                    descriptor: Tri::Two,
                    child: 0,
                },
            },
        ] {
            let checked = checked(seed);
            let expected = core::raw_source(&checked).clone();
            let backing = table_backing(&checked);
            let refusal = bind_source(&completed, checked).unwrap_err();
            assert!(std::ptr::eq(refusal.original(), &completed));
            assert_eq!(
                refusal.original().collection().values().as_ptr(),
                native_backing
            );
            let recovered = refusal.recover();
            assert_eq!(core::raw_source(&recovered), &expected);
            assert_eq!(table_backing(&recovered), backing);
        }
    }

    #[test]
    fn selected_restricted_and_transported_views_retain_native_owner_and_whole_frames() {
        let completed = completed();
        let native_backing = completed.collection().values().as_ptr();
        let checked = checked(from_completion(&completed).seed());
        let tables = table_backing(&checked);
        let source = bind_source(&completed, checked).unwrap();
        assert_eq!(table_backing(&source.checked), tables);
        let run = select_native(
            &source,
            core::Layout::Source,
            &address(2),
            scratch(),
            ALLOWANCE,
        )
        .unwrap();
        assert!(std::ptr::eq(run.original(), &completed));
        assert_eq!(run.sizes(), (2, 4));
        assert_eq!(run.work().0.spent + run.work().1, ALLOWANCE);
        let ordinal = Ordinal {
            descriptor: Tri::Two,
            child: 0,
        };
        let frames = [
            core::Frame {
                incoming: core::Closure {
                    plan: 0,
                    capture_end: 0,
                },
                site_start: 0,
                site_end: 3,
                emit_slot: 0,
                packet: core::Packet::Ordinal(ordinal),
                next: core::Closure {
                    plan: 1,
                    capture_end: 1,
                },
                accumulated_release: 3,
            },
            core::Frame {
                incoming: core::Closure {
                    plan: 1,
                    capture_end: 1,
                },
                site_start: 3,
                site_end: 4,
                emit_slot: 0,
                packet: core::Packet::Bits {
                    origin: ordinal,
                    data: core::BitsData::One(true),
                },
                next: core::Closure {
                    plan: 2,
                    capture_end: 2,
                },
                accumulated_release: 7,
            },
        ];
        let view = view_native(&run, core::Layout::Source);
        let transported = transport_native(&view);
        let roundtrip = transport_native(&transported);
        for current in [&view, &transported, &roundtrip] {
            assert!(std::ptr::eq(current.retained_source(), &source));
            assert!(std::ptr::eq(current.original(), &completed));
            assert_eq!(
                current.original().collection().values().as_ptr(),
                native_backing
            );
            assert_eq!(current.frame_count(), 2);
            assert_eq!(current.release(), 7);
            assert!(!current.available(6));
            assert!(current.available(7));
            for (index, expected) in frames.iter().enumerate() {
                assert_eq!(current.frame(index), Some(expected));
                assert!(std::ptr::eq(
                    current.frame(index).unwrap(),
                    view.frame(index).unwrap()
                ));
            }
            assert!(current.frame(2).is_none());
        }
        assert_eq!(exported(&view), address(2));
        assert_eq!(exported(&roundtrip), address(2));
        assert_eq!(
            exported(&transported).tags,
            vec![
                core::Tag::Site(core::SiteTag::Left),
                core::Tag::Site(core::SiteTag::Emit),
                core::Tag::Site(core::SiteTag::Emit),
                core::Tag::Stop,
            ]
        );
        for cut in 0..=2 {
            let restricted = restrict_native(&view, cut).unwrap();
            let changed = transport_native(&restricted);
            assert!(std::ptr::eq(restricted.retained_source(), &source));
            assert!(std::ptr::eq(changed.retained_source(), &source));
            assert!(std::ptr::eq(changed.original(), &completed));
            assert_eq!(restricted.frame_count(), cut);
            assert_eq!(restricted.release(), [0, 3, 7][cut]);
            assert_eq!(exported(&restricted), address(cut));
            for (index, expected) in frames.iter().take(cut).enumerate() {
                assert_eq!(changed.frame(index), Some(expected));
            }
            assert!(changed.frame(cut).is_none());
        }
        assert_eq!(
            restrict_native(&view, 3).unwrap_err(),
            core::Error::Restriction
        );
        assert_eq!(table_backing(&source.checked), tables);
        let recovered = run.recover();
        let retry = select_native(
            &source,
            core::Layout::Source,
            &address(2),
            recovered,
            ALLOWANCE,
        )
        .unwrap();
        assert!(std::ptr::eq(retry.original(), &completed));
        assert_eq!(
            exported(&view_native(&retry, core::Layout::Source)),
            address(2)
        );
    }

    #[test]
    fn native_refusals_retain_owner_committed_lengths_and_reusable_scratch() {
        let completed = completed();
        let source = bind_source(&completed, checked(from_completion(&completed).seed())).unwrap();
        let first = select_native(
            &source,
            core::Layout::Source,
            &address(1),
            scratch(),
            ALLOWANCE,
        )
        .unwrap();
        let first_commit_cost = first.work().0.spent - 1;
        for (error, committed, budget) in [
            (core::Error::Scope, (0, 0), ALLOWANCE),
            (core::Error::Path, (1, 3), ALLOWANCE),
            (core::Error::Resource, (1, 3), first_commit_cost),
        ] {
            let mut input = address(2);
            if error == core::Error::Scope {
                input.scope += 1;
            } else if error == core::Error::Path {
                input.tags[3] = core::Tag::Site(core::SiteTag::Right);
            }
            let scratch = scratch();
            let backing = (scratch.frames.as_ptr(), scratch.tags.as_ptr());
            let refusal =
                select_native(&source, core::Layout::Source, &input, scratch, budget).unwrap_err();
            assert_eq!(refusal.error(), error);
            assert_eq!(refusal.committed(), committed);
            assert!(std::ptr::eq(refusal.source, &source));
            assert!(std::ptr::eq(refusal.original(), &completed));
            assert_eq!(refusal.work().0.spent + refusal.work().1, budget);
            let recovered = refusal.recover();
            assert_eq!(
                (recovered.frames.as_ptr(), recovered.tags.as_ptr()),
                backing
            );
            let retry = select_native(
                &source,
                core::Layout::Source,
                &address(2),
                recovered,
                ALLOWANCE,
            )
            .unwrap();
            assert!(std::ptr::eq(retry.original(), &completed));
            assert_eq!(retry.sizes(), (2, 4));
            let view = view_native(&retry, core::Layout::Source);
            assert!(std::ptr::eq(view.retained_source(), &source));
            assert_eq!(view.frame_count(), 2);
            assert_eq!(view.release(), 7);
            assert_eq!(exported(&view), address(2));
        }
    }

    #[test]
    fn equal_seeds_bind_and_run_with_distinct_native_associations() {
        let first = completed();
        let second = completed();
        let left = bind_source(&first, checked(from_completion(&first).seed())).unwrap();
        let right = bind_source(&second, checked(from_completion(&second).seed())).unwrap();
        assert_eq!(left.seed(), right.seed());
        let left_run = select_native(
            &left,
            core::Layout::Source,
            &address(2),
            scratch(),
            ALLOWANCE,
        )
        .unwrap();
        let right_run = select_native(
            &right,
            core::Layout::Source,
            &address(2),
            scratch(),
            ALLOWANCE,
        )
        .unwrap();
        let left_view = transport_native(&view_native(&left_run, core::Layout::Source));
        let right_view = transport_native(&view_native(&right_run, core::Layout::Source));
        assert_eq!(exported(&left_view), exported(&right_view));
        assert!(std::ptr::eq(left_view.retained_source(), &left));
        assert!(std::ptr::eq(right_view.retained_source(), &right));
        assert!(!std::ptr::eq(
            left_view.retained_source(),
            right_view.retained_source()
        ));
        assert!(std::ptr::eq(left_view.original(), &first));
        assert!(std::ptr::eq(right_view.original(), &second));
        assert!(!std::ptr::eq(left_view.original(), right_view.original()));
        assert_ne!(
            left_view.original().collection().values().as_ptr(),
            right_view.original().collection().values().as_ptr()
        );
    }
}
