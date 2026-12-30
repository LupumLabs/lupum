# Or

Or evaluates classical modal logic K on finite labelled transition systems.
It uses `no_std`, borrows its inputs, and allocates nothing. The default build
has no dependencies. The optional `issy` feature adds strong bisimulation
search and reads distinguishing formulas from checked spoiler graphs.

## One relation, two questions

A frame has a row for each label and source world, in that order. Each row
ends at the given exclusive offset in a shared target slice. In this example
world 0 can step to 1 or 2. Neither successor can step again. The atom holds
at 1 alone.

```rust
use or::{Formula, Frame, Limits, Model, Node};

fn main() -> Result<(), or::Error> {
    let limits = Limits {
        worlds: 3, labels: 1, atoms: 1, edges: 2, nodes: 2, cells: 6, work: 8,
    };
    let frame = Frame::new(3, 1, &[2, 2, 2], &[1, 2], limits)?;
    let model = Model::new(frame, 1, &[false, true, false], limits)?;
    let mut scratch = [false; 6];
    for (op, expected) in [
        (Node::Diamond { label: 0, body: 0 }, [true, false, false]),
        (Node::Box { label: 0, body: 0 }, [false, true, true]),
    ] {
        let nodes = [Node::Atom(0), op];
        let formula = Formula::new(&nodes, limits)?;
        let query = model.query(formula, 0, limits)?;
        assert_eq!(query.evaluate_all(&mut scratch, limits)?, expected);
    }
    Ok(())
}
```

Diamond asks whether some successor satisfies the body. Box is its dual,
`¬◇¬`, so it holds vacuously at a dead end. There are no implicit edges.
Truth at a world need not persist along a step. Supplied rows define the
whole model for this computation. A caller projecting an external system
must establish coverage separately.

Each operand precedes its user and the last node is the root. Shared
subformulas are evaluated once per world. A query checks all nodes, even
unused ones. Its scratch size is worlds times nodes. Work adds the edge
count of each modal node's label to that size, counting duplicate edges.
Binding checks base work first, then charges modal nodes in order. For
work, `Error::Limit` reports the first prefix that exceeds the allowance.
If the next sum cannot fit in `usize`, binding returns
`Error::Overflow(Resource::Work)` without a numeric amount. Evaluation
checks the cached total against its own limits before checking scratch
length. Either evaluation call leaves scratch unchanged on refusal.
Success uses only the required prefix. A refusal gives no logical answer.

## From behavior to a formula

With `--features issy`, `bisimulation::compare` takes one Issy relation per
label on each side. The tables share a label order and may have different
world counts. Search ignores atomic valuations. It either finds a stable
bisimulation containing the pair or produces a spoiler graph at the first
round that separates it. Insufficient work or output space is an error.

```rust
fn main() -> Result<(), Box<dyn std::error::Error>> {
    #[cfg(feature = "issy")]
    {
        use or::bisimulation::{Challenge, Comparison, Separator, SpoilerBudget,
                               SpoilerQuery, Steps, compare};
        use or::{Frame, Limits, Node};

        let limits = Limits {
            worlds: 2, labels: 1, atoms: 0, edges: 1, nodes: 3, cells: 6, work: 64,
        };
        let mut loop_step = Steps::empty(1).unwrap();
        assert!(loop_step.connect(0, 0));
        let mut once = Steps::empty(2).unwrap();
        assert!(once.connect(0, 1));
        let (left, right) = ([loop_step], [once]);
        let pair = SpoilerQuery { left: 0, right: 0 };
        let mut indices = [0; 2];
        let mut records = [Challenge {
            left: 0, right: 0, label: 0, from_left: true, target: 0,
            replies_start: 0, replies_len: 0, depth: 0,
        }; 2];
        let mut replies = [0; 1];
        let result = compare(&left, &right, pair, limits, &mut indices, &mut records, &mut replies)?;
        let Comparison::Apart(graph) = result else { panic!("the loop can take two steps") };

        let budget = SpoilerBudget::for_sizes(1, 1, 2).unwrap();
        let plan = Separator::check(&left, &right, pair, graph, budget, limits)?;
        assert_eq!(plan.depth(), 2);
        let mut nodes = [Node::True; 3];
        let formula = plan.write(&mut nodes, &mut indices)?;
        for (system, expected) in [(&left, true), (&right, false)] {
            let model = Frame::from_steps(system, limits)?.unvalued();
            assert_eq!(model.query(formula, 0, limits)?.evaluate(&mut [false; 6], limits)?, expected);
        }
    }
    Ok(())
}
```

`Separator::check` also accepts externally supplied graphs. It replays Issy's
budgeted checker against the requested pair, then sizes the reachable DAG.
`write` uses one shared node for truth and emits each reachable record once.
The formula holds on the left and fails on the right. Its modal depth is
the checked witness height, which can exceed minimum depth for an external
graph. Only the packed Issy format imposes a 64-world bound per system.

`Issy.Bisimulation.Readout` proves the logical construction for exact
graphs and relates the first separating round to minimum modal depth.
The theorem `Issy.Bisimulation.Writer.accepted_writer` in
`Issy.Bisimulation.Writer.Soundness` starts from acceptance by the extracted
checker. It verifies the planner and writer on the initialized prefix,
including sharing, exact length, backward references and depth.

In `Issy.Bisimulation.Writer.Separation`, `accepted_queries` connects this
result to packed query binding and evaluation. Each reachable challenge
adds one full label charge. When the limits and scratch suffice, the
selected bits are true on the left and false on the right.

For arbitrary packed DAGs, `Writer.Binding` proves the exact first refusal
and the costs returned on success. `Writer.Contract` connects binding to
both evaluation calls, including tighter limits and short scratch.
The proof assumes a validated model and formula, translation adequacy
and the modeled primitive contracts. Sparse evaluation and search remain
outside this proof.
