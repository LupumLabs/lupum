# Identity-bound inference support across a merge

`InferenceSupportMerge.merge_retains_iff` starts with canonical `DotFun` stores,
a total, value-preserving clone, and a historical list of dot and payload
pairs found exactly in the left store. It constructs the same canonical output
from the actual pure and in-place merge functions. The selected bindings are
all present with their original payloads exactly when, for each selected dot,
the right store contains it or the right causal context leaves it uncovered.
This is the `keep` predicate in the production merge correspondence. Reading
the store checks a live binding. Context coverage includes removed bindings and
suppresses stale replay.

`InferenceSupportMerge.merge_preserves_checked_inference` composes that result
with a `Belle.NamedFormula.KernelHistory` and a successful captured Belle
theorem interpretation. The selected payloads, decoded by a fixed function,
match the exact ordered hypotheses under the named vocabulary. The same
decoding gives the meanings of the merged live payloads. If the selected
bindings survive, every pointed model forcing all merged live formulas also
forces the emitted conclusion. The transport concerns the implicational
fragment of intuitionistic Kripke forcing. Singleton frames give the ordinary
Boolean meaning for atoms and implication. A consumer that requires consistency
also needs a model of the merged live formulas.

The biconditional covers the original bindings. A fresh dot can supply the same
logical formula while the original identity is absent. The proof takes its
store contents and decoding as inputs. Accepted-event admission, immutable dot
assignment, authenticated source identity, decoded payload fidelity, publication
authority, and closure against further edits need their own evidence. The
[DotFun](dot-fun-causal-merge-README.md) and [Belle](Belle/README.md) native
adequacy and translation boundaries still apply.

`InferenceSupportMergeExamples` uses the actual Belle history proving
`[Q → R, P → Q] ⊢ P → R`. The merge retains its two supporting dots, removes an
unrelated `P`, and adds `Q` at another dot. At the root of the model the merged
input is forced. The second world forces `P` and receives `R` by applying the
emitted implication. `InferenceSupportMergeCounterexamples` compares a fresh
reassertion of removed support with a fresh unrelated formula. The controls
show that equal contexts and output keys can carry different logical results,
that conflicting payload bindings expose left bias, and that each alternative
view can have its own countermodel without sharing one.

The `Minerva.Verification.*` glob builds all three leaves. `verify-lean.sh`
checks their direct imports. The Lean files guard the exported results' axiom
sets. Run the following from `proofs/`.

```sh
./verify-lean.sh +Minerva.Verification.InferenceSupportMerge \
  +Minerva.Verification.InferenceSupportMergeExamples \
  +Minerva.Verification.InferenceSupportMergeCounterexamples
```
