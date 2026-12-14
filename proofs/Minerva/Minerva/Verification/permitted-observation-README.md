# Permitted observations of a causal store

Suppose one reader can inspect either of two independent random bits.
Each answer leaves their exclusive-or equally likely to be zero or one.
A second reader with a fresh copy can choose the other bit. Pooling the
two answers reveals the secret. Even for the first reader alone, a store
that must answer either question correctly must distinguish all four
inputs.

The results below implement this example, arbitrary word sizes and much
more general permissions using the [one-key display](dot-map-rekey-README.md).
One observation delivers a frame to one copy, changes it permanently and
returns a single key-presence bit. All copies start in the same unknown
state. A finite decision tree can interleave copies, choose messages from
all previous answers and stop early. It gets no free initial read.

## When can safe messages be combined?

[PermittedObservation](PermittedObservation.lean) lets each copy's rule
inspect its own delivery history. Both branches of a test must obey the
rule. `Safe` requires identical reply streams and final guesses on each
protected pair of starting states. The relation can specify the admitted
domain as well as the distinctions to conceal.

* `indistinguishable_iff` reduces all permitted adaptive interleavings to
  checking the display at each **reachable cumulative frame**. A violation
  always has a fixed witness on one copy. Equal answers at every such cut
  suffice because both executions then take the same branch.
* `monitor` checks the proposed cumulative frame against the protected
  pairs. `greatest` and `monitor_safe` prove that this admits the greatest
  safe sublanguage of the given rule, ordered by inclusion of legal local
  histories. The finite compiler below implements this rule.

[PermittedObservationDepth](PermittedObservationDepth.lean) puts **g**
public live guards under the same key as an arbitrary payload. Each
delivery removes one guard, leaves the other guards untouched and applies
any desired payload frame.

| Permission | Consequence |
| --- | --- |
| Repeat any one such message, g ≥ 2 | A different guard stays live forever (`singleton_safe`). |
| Fewer than g deliveries per copy | Every payload gives the same outcome, even with arbitrarily many copies. |
| At least g deliveries on a copy | Remove each guard once while repeating the desired payload frame. The last bit answers that payload query (`realize`). |

For g positive and at least one copy, `depth_iff` shows that above this
threshold each distinct pair of payloads can be distinguished by some
plan. The plan can depend on the pair. With at least two guards and a
nonempty payload universe there is **no greatest safe static whitelist**
(`no_greatest_static`). It would have to include every safe singleton.

## When can safe transcripts be pooled?

[PermittedObservationCoalitions](PermittedObservationCoalitions.lean)
uses a different privacy criterion. A lane is a group of dots storing
one share of a word. A true bit is unseen, a false bit removed. Every
initial display is empty. The secret is the bitwise exclusive-or of the
shares. `Balanced` gives a bijection between the inputs producing any
fixed output with any two prescribed secret values. For finite uniform
independent shares, each secret word is therefore equally likely after
any feasible output, including the final guess. An answer may reveal a
share.

Each copy has a menu of lane sets. Each frame must remove all dots
outside one choice. A copy can also be unused or remove everything.
Choices may change at every delivery. A **cover** chooses at most one
set per copy whose union contains every lane.

* Without a cover, `hidden_lane` finds one whole lane that can vary
  freely for each reply stream. The lane can depend on the stream.
  On that branch the first frame at each used copy removes the lane.
  Later frames cannot restore it. Changing that share by the exclusive-or
  of the two desired secrets gives the bijection.
* With a cover, `fixed_recovery` gives a fixed sequence of destructive
  [sweeps](DotMapObservation.lean) whose replies determine every share.
  Each copy sweeps the dots inside its chosen set.
* `private_iff` makes the boundary exact for finite lanes, copies and
  nonempty finite word coordinates. The intended sharing experiment
  has at least one lane. With no lanes the exclusive-or is constant
  zero and the balance test fails for nonempty words.

There is no conflict with the first criterion. Equality of the answers
on every protected pair composes across independent copies. Equal counts
of inputs for different secrets in each observer's output need not
survive intersection of those outputs.

## What must a correct implementation retain?

[PermittedObservationEncoding](PermittedObservationEncoding.lean) asks
for one deterministic code that supports every legal plan, supplying all
the replies from the code and plan alone. This quantifies over alternative
experiments starting from the same input.

* `agreement_iff` and `exact_iff` identify the required information with
  the **union of all choices**. A different one-step offer can read each
  accessible bit. The choices need never be jointly available.
* With v accessible lanes of w bits each, exactly 2^(vw) code values
  suffice and are necessary (`project_exact`, `sharp_size`). A balanced
  exact code exists precisely when at least one lane is inaccessible
  under every choice (`private_code_iff`).
* If copy i can choose any bᵢ lanes per delivery, the cover threshold
  is ∑ bᵢ ≥ number of lanes (`cover_slots`). With positive total budget
  below this threshold, every permitted adaptive run is balanced but
  every exact code is injective (`separation`).
* `collusion` instantiates this for any n ≥ 2 lanes and one lane per
  copy. Every coalition smaller than n is balanced, n copies reconstruct
  every share, and even one copy requires the full information in its
  implementation.

These statements concern the specified destructive display model.
They assume neither that an actual peer may send arbitrary frames nor
that a transport supplies independent copies. Balance alone gives no
guarantee for biased or correlated shares. The code lower bound concerns
what the implementation retains. It does not grant observers access to
that representation. There is no native execution or side-channel claim.

## How much delivery history does permission need?

For a fixed public list of protected pairs, the monitor can decide
without consulting the private store. A *cut* is the merge of the
proposals already admitted on one copy. With unrestricted proposals,
one more message can test any difference in future permissions.

* [Residuals](PermittedObservationResidual.lean) identify two cuts when
  every next decision agrees. [The machine proof](PermittedObservationMachine.lean)
  extends this to every continuation and proves a lower bound for **any**
  exact finite deterministic monitor. Count the initial cut even if a
  read there would be forbidden. A refusal needs no separate sink.
* [Normal forms](PermittedObservationNormal.lean) choose the greatest cut
  in each class. A dot can be raised to live or removed if doing so
  preserves the decision here and is invisible above every strict
  one-dot successor. The two sets of invisible raises are nested.
* [The compiler](PermittedObservationMonitor.lean) fills these sets in
  reverse order of cut weight. `Table.size_exact` counts exactly the
  reachable classes. `Machine.greatest_safe` permits an additional
  history-dependent rule. Its own memory is separate and its restrictions
  may lower the necessary number of monitor states.
* The [sharp bound](permitted-observation-hard-README.md) is **3ⁿ − n**.
  [Executable examples](PermittedObservationExamples.lean) reach it with
  just n protected pairs and prove why pruning denied successors fails.

For the pruning counterexample, protect an empty store against one
containing dot A. Offer B. The proposal to offer A now looks redundant.
Every allowed strict one-dot successor already offers or removes A.
But removing B alone would reveal whether A was present. Folding A into
the monitor state would wrongly authorize that removal.

### Using the Rust monitor

[`DisplayPolicy::compile`](../../../../minerva/src/metis/display.rs)
takes the complete dot domain, the public pairs of `Dotted<DotSet>`
receivers and a budget in table rows. Include context-only dots. Use one
`policy.monitor()` per fresh copy, retaining it across reconnects.
Every mutation must go through `admit`, even if no bit is displayed.
For example, silently removing B after offering it in the pruning
example would expose A on the next empty delivery. Serialize admission
with delivery. Apply each accepted frame in order before returning the
presence bit. A refusal changes nothing. Retire the copy on uncertain
delivery. The model assumes no initial or untracked read and covers
only the presence bit for this key.

The Rust table uses descending ternary indices and two 16-bit masks.
The caller must budget all 3ⁿ rows for at most 16 dots. After encoding p
pairs, compilation takes O((n + p)3ⁿ) work and O(3ⁿ + p) space.
`state_count()` measures reachable decision states, independent of the
shared table size. Admission allocates nothing. The Lean compiler uses
lists for small reference examples. The [native tests](../../../../minerva/tests/display_monitor.rs)
compare the Rust implementation with real dotted merges. The new Rust
monitor has no direct extraction theorem.

## Checks

Run from `proofs/`.

```sh
lake build Minerva.Verification.PermittedObservationDepth \
  Minerva.Verification.PermittedObservationEncoding \
  Minerva.Verification.PermittedObservationExamples
```
