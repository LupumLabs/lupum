//! Compare whole workloads; logical allowance is not a physical operation counter.

use payload_reuse::{
    Change, Clause, Engine, Index, PackError, Payload, Region, Strategy, reference_outcome,
};
use std::hint::black_box;
use std::time::Instant;

const SCENARIOS: [&str; 12] = [
    "sparse",
    "dense",
    "irrelevant",
    "fanout",
    "negative",
    "cold",
    "zero",
    "underfunded",
    "early_name",
    "hidden_name",
    "declined",
    "forged",
];

#[derive(Clone, Copy)]
enum Protocol {
    Owned,
    Opaque,
}

struct Fixture {
    world: Vec<bool>,
    index: Index,
    payload: Payload,
    changes: Vec<Vec<Change>>,
    calls: usize,
    budget: usize,
    limit: usize,
    forged: bool,
    expected_refusal: Option<PackError>,
}

fn region(start: usize, width: usize, duplicate: bool) -> Region {
    Region {
        clauses: (start..start + 64)
            .map(|clause| Clause {
                atoms: (0..width)
                    .map(|atom| if duplicate { 0 } else { clause * width + atom })
                    .collect(),
            })
            .collect(),
    }
}

impl Fixture {
    fn new(name: &str) -> Self {
        let duplicate = name == "fanout";
        let width = if duplicate { 64 } else { 16 };
        let mut world = vec![true; if name == "irrelevant" { 65536 } else { 4096 }];
        let mut index = Index {
            lower: region(0, width, duplicate),
            extension: region(64, width, duplicate),
        };
        let mut payload = Payload {
            input: region(128, width, duplicate),
            bits: vec![true, false, true],
        };
        if name == "negative" {
            for clause in 0..192 {
                world[clause * width + width - 1] = false;
            }
        }
        if name == "early_name" {
            index.lower.clauses[0].atoms[0] = world.len();
        }
        if name == "hidden_name" {
            index.lower = Region {
                clauses: vec![Clause { atoms: vec![] }],
            };
            index.extension.clauses[0].atoms[0] = world.len();
            payload.bits.clear();
        }
        let work = 2 + [&index.lower, &index.extension, &payload.input]
            .into_iter()
            .map(|region| {
                region.clauses.len() + region.clauses.iter().map(|c| c.atoms.len()).sum::<usize>()
            })
            .sum::<usize>();
        let epochs = if matches!(name, "cold" | "zero") {
            1
        } else {
            64
        };
        let calls = if matches!(name, "dense" | "fanout" | "cold" | "zero") {
            1
        } else {
            16
        };
        let budget = match name {
            "zero" => 0,
            "underfunded" => work - 1,
            "early_name" => 3,
            "hidden_name" => 4,
            _ => work + 3,
        };
        let mut endpoint = world.clone();
        let changes = (1..epochs)
            .map(|epoch| {
                let indices: Vec<usize> = match name {
                    "dense" => (0..world.len()).collect(),
                    "irrelevant" => vec![world.len() - 1],
                    "fanout" => vec![0],
                    "negative" => vec![(epoch % 192) * width],
                    _ => vec![(epoch * 17) % 1024],
                };
                indices
                    .into_iter()
                    .map(|index| {
                        endpoint[index] = !endpoint[index];
                        Change {
                            index,
                            value: endpoint[index],
                        }
                    })
                    .collect()
            })
            .collect();
        Self {
            world,
            index,
            payload,
            changes,
            calls,
            budget,
            limit: if name == "declined" {
                0
            } else {
                16 * 1024 * 1024
            },
            forged: name == "forged",
            expected_refusal: match name {
                "negative" => Some(PackError::NotAdmitted),
                "zero" | "underfunded" => Some(PackError::WorkBudget),
                "early_name" | "hidden_name" => Some(PackError::Name { index: 4096 }),
                _ => None,
            },
        }
    }

    fn run<const VERIFY: bool>(
        &self,
        strategy: Strategy,
        protocol: Protocol,
        repetitions: usize,
    ) -> usize {
        let mut peak_payload = 0;
        for _ in 0..repetitions {
            // This clone is the measured cost of producing the initial owned world.
            let mut engine = Engine::new(
                black_box(self.world.clone()),
                &self.index,
                &self.payload,
                strategy,
                self.limit,
            );
            let mut expected_world = if VERIFY {
                self.world.clone()
            } else {
                Vec::new()
            };
            for epoch in 0..=self.changes.len() {
                if epoch != 0 {
                    let changes = black_box(&self.changes[epoch - 1]);
                    match protocol {
                        Protocol::Owned => {
                            black_box(engine.apply(changes)).expect("fixed valid delta");
                        }
                        Protocol::Opaque => {
                            let mut endpoint = black_box(engine.world()).to_vec();
                            for change in changes {
                                endpoint[change.index] = change.value;
                            }
                            let claim = if self.forged && epoch % 8 == 0 {
                                &[]
                            } else {
                                changes.as_slice()
                            };
                            black_box(engine.replace(black_box(endpoint), black_box(claim)));
                        }
                    }
                    if VERIFY {
                        for change in changes {
                            expected_world[change.index] = change.value;
                        }
                    }
                }
                for _ in 0..self.calls {
                    let outcome = black_box(&mut engine).pack(black_box(self.budget));
                    if VERIFY {
                        let expected = reference_outcome(
                            &expected_world,
                            &self.index,
                            &self.payload,
                            self.budget,
                        );
                        assert!(
                            outcome == expected,
                            "complete outcome differs at epoch {epoch}"
                        );
                        if let Some(refusal) = self.expected_refusal {
                            assert!(
                                outcome.0 == Err(refusal),
                                "workload lost its required refusal at epoch {epoch}"
                            );
                        }
                    }
                    // Consume the complete borrowed observation before any subsequent mutation.
                    let _ = black_box(outcome);
                }
                peak_payload = peak_payload.max(engine.cache_payload_bytes());
            }
            // Engine destruction and cache reclamation are inside the measured interval.
            drop(black_box(engine));
        }
        peak_payload
    }
}

fn strategy(name: &str) -> Option<Strategy> {
    match name {
        "reference" => Some(Strategy::Reference),
        "structural" => Some(Strategy::Structural),
        "counters" => Some(Strategy::Counters),
        _ => None,
    }
}

fn main() -> Result<(), &'static str> {
    let args: Vec<String> = std::env::args().skip(1).collect();
    if args == ["--verify"] {
        for name in SCENARIOS {
            let fixture = Fixture::new(name);
            for strategy in [
                Strategy::Reference,
                Strategy::Structural,
                Strategy::Counters,
            ] {
                for protocol in [Protocol::Owned, Protocol::Opaque] {
                    fixture.run::<true>(strategy, protocol, 1);
                }
            }
        }
        println!("{{\"verified_traces\":72}}");
        return Ok(());
    }
    let [name, strategy_name, protocol_name, repetitions] = args.as_slice() else {
        return Err("expected: scenario strategy protocol repetitions, or --verify");
    };
    if !SCENARIOS.contains(&name.as_str()) {
        return Err("unknown scenario");
    }
    let strategy = strategy(strategy_name).ok_or("unknown strategy")?;
    let protocol = match protocol_name.as_str() {
        "owned" => Protocol::Owned,
        "opaque" => Protocol::Opaque,
        _ => return Err("unknown protocol"),
    };
    let repetitions: usize = repetitions.parse().map_err(|_| "invalid repetitions")?;
    if !(1..=4096).contains(&repetitions) {
        return Err("repetitions outside 1..4096");
    }
    let fixture = Fixture::new(name);
    let start = Instant::now();
    let payload_bytes = fixture.run::<false>(strategy, protocol, repetitions);
    let elapsed_ns = start.elapsed().as_nanos();
    println!(
        "{{\"scenario\":\"{name}\",\"strategy\":\"{strategy_name}\",\"protocol\":\"{protocol_name}\",\"repetitions\":{repetitions},\"elapsed_ns\":{elapsed_ns},\"cache_payload_bytes\":{payload_bytes},\"world_len\":{},\"epochs\":{},\"calls_per_epoch\":{},\"budget\":{},\"cache_limit\":{}}}",
        fixture.world.len(),
        fixture.changes.len() + 1,
        fixture.calls,
        fixture.budget,
        fixture.limit,
    );
    Ok(())
}
