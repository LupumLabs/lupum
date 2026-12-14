/- The semantics of one supplied adapter instance over the generated types.

   A side is H (`Canonical`) or the product C x T (`Candidate`). A product state is a
   natural number `c * k + m`, where `k` is the memory count of the side; H has one
   memory. Silent steps follow non-Letter rows, letter steps follow Letter rows, and
   `Reach` closes the start of an anchor under both. The definitions read the tables
   with total accessors; `Static` makes every index that the code reads lie in range.
   `Static` also holds the cut rule: an input Letter row sits at a quiescent state, and the
   search budget: at least one pair. -/
import Adapter.Funs

open Aeneas Aeneas.Std Result ControlFlow Error WP

namespace Minerva.Verification.Adapter

abbrev Inst := adapter.Instance

/-! ## Sides and product ids -/

/-- The memory count of a side: H is read as its product with one memory. -/
def mems : adapter.Side → Inst → ℕ
  | .Canonical, _ => 1
  | .Candidate, i => i.adapter.memories.val

/-- The plant of a side. -/
def plant : adapter.Side → Inst → adapter.Plant
  | .Canonical, i => i.canonical
  | .Candidate, i => i.candidate

/-- The opposite side. -/
def other : adapter.Side → adapter.Side
  | .Canonical => .Candidate
  | .Candidate => .Canonical

/-- The product id of plant state `c` with memory `m`. -/
def pid (k c m : ℕ) : ℕ := c * k + m

/-- The plant state of a product id. -/
def stateOf (k p : ℕ) : ℕ := p / k

/-- The memory of a product id. -/
def memOf (k p : ℕ) : ℕ := p % k

/-! ## Steps -/

/-- The default pick, read out of range. -/
def noPick : adapter.Pick := ⟨0#u16, 0#u16⟩

/-- The product successor of memory `m` along a row of kind `kind`, as `silent_move`
computes it; `none` for a Letter row. -/
def silentTarget (i : Inst) (k : ℕ) : adapter.Kind → ℕ → Option ℕ
  | .Letter _ _, _ => none
  | .Silent t, m => some (pid k t.val m)
  | .Observe d t, m =>
    some (pid k t.val (i.adapter.observe.val.getD (m * i.alphabet.deliveries.val + d.val) 0#u16).val)
  | .Choose v z ts, m =>
    let pick := i.adapter.choose.val.getD
      ((m * i.alphabet.views.val + v.val) * i.alphabet.privates.val + z.val) noPick
    some (pid k (ts.val.getD pick.encoding.val 0#u16).val pick.next.val)
  | .Receipt r t, m =>
    some (pid k t.val (i.adapter.receipt.val.getD (m * i.alphabet.receipts.val + r.val) 0#u16).val)

/-- A non-Letter row of the state of `p` moves `p` to `q`. -/
def SilentStep (i : Inst) (s : adapter.Side) (p q : ℕ) : Prop :=
  ∃ r ∈ (plant s i).rows.val, r.source.val = stateOf (mems s i) p ∧
    silentTarget i (mems s i) r.kind (memOf (mems s i) p) = some q

/-- The plant target of a Letter row on letter `a`. -/
def letterTarget (a : ℕ) : adapter.Kind → Option ℕ
  | .Letter l t => if l.val = a then some t.val else none
  | _ => none

/-- A Letter row on `a` of the state of `p` moves `p` to `q` and keeps the memory. -/
def LetterStep (i : Inst) (s : adapter.Side) (a p q : ℕ) : Prop :=
  ∃ r ∈ (plant s i).rows.val, r.source.val = stateOf (mems s i) p ∧
    ∃ t, letterTarget a r.kind = some t ∧ q = pid (mems s i) t (memOf (mems s i) p)

/-- Whether a row kind is a Letter row. -/
def isLetter : adapter.Kind → Bool
  | .Letter _ _ => true
  | _ => false

/-- Whether a row kind is a Choose row. -/
def isChoose : adapter.Kind → Bool
  | .Choose _ _ _ => true
  | _ => false

/-- The plant state of `p` has no row. -/
def Terminal (i : Inst) (s : adapter.Side) (p : ℕ) : Prop :=
  ∀ r ∈ (plant s i).rows.val, r.source.val ≠ stateOf (mems s i) p

/-- The endpoint mark of the plant state of `p`. -/
def markOf (i : Inst) (s : adapter.Side) (p : ℕ) : Option adapter.Mark :=
  (plant s i).endpoint.val.getD (stateOf (mems s i) p) none

/-- The plant state of `p` has no non-Letter row. Terminal states are quiescent. -/
def Quiescent (i : Inst) (s : adapter.Side) (p : ℕ) : Prop :=
  ∀ r ∈ (plant s i).rows.val, r.source.val = stateOf (mems s i) p → isLetter r.kind = true

/-- `p` enables letter `x`. -/
def Enables (i : Inst) (s : adapter.Side) (p x : ℕ) : Prop :=
  ∃ q, LetterStep i s x p q

/-! ## Runs -/

/-- The anchor read out of range. -/
def noAnchor : adapter.Anchor := ⟨0#u16, 0#u16, 0#u16⟩

/-- The start state of anchor `a`: H from its state, C x T from its state and
`init[initial_view]`. -/
def start (i : Inst) (s : adapter.Side) (a : ℕ) : ℕ :=
  match s with
  | .Canonical => (i.anchors.val.getD a noAnchor).canonical.val
  | .Candidate =>
    pid (mems .Candidate i) (i.anchors.val.getD a noAnchor).candidate.val
      (i.adapter.init.val.getD (i.anchors.val.getD a noAnchor).initial_view.val 0#u16).val

/-- `Reach i s st w p`: from `st`, the retained word `w` leads to `p`. Silent steps are
erased; letter steps append their letter. -/
inductive Reach (i : Inst) (s : adapter.Side) (st : ℕ) : List ℕ → ℕ → Prop
  | nil : Reach i s st [] st
  | silent {w : List ℕ} {p q : ℕ} : Reach i s st w p → SilentStep i s p q → Reach i s st w q
  | letter {w : List ℕ} {a p q : ℕ} :
      Reach i s st w p → LetterStep i s a p q → Reach i s st (w ++ [a]) q

/-- Anchor `a` admits the word `w` on side `s`. -/
def Open (i : Inst) (s : adapter.Side) (a : ℕ) (w : List ℕ) : Prop :=
  ∃ p, Reach i s (start i s a) w p

/-- After `w`, side `s` can stop at a terminal state marked `m`. -/
def Marked (i : Inst) (s : adapter.Side) (a : ℕ) (w : List ℕ) (m : adapter.Mark) : Prop :=
  ∃ p, Reach i s (start i s a) w p ∧ Terminal i s p ∧ markOf i s p = some m

/-- At every anchor the open languages and each marked language of the two sides agree. -/
def LanguagesEqual (i : Inst) : Prop :=
  ∀ a < i.anchors.val.length, ∀ w,
    (Open i .Canonical a w ↔ Open i .Candidate a w) ∧
      ∀ m, (Marked i .Canonical a w m ↔ Marked i .Candidate a w m)

/-- The checker's receptiveness rule: after one word, all quiescent states of one side
enable the same inputs. Terminal states enable none. -/
def Receptive (i : Inst) : Prop :=
  ∀ a < i.anchors.val.length, ∀ s w p q,
    Reach i s (start i s a) w p → Reach i s (start i s a) w q →
      Quiescent i s p → Quiescent i s q →
        ∀ x < i.alphabet.inputs.val, (Enables i s p x ↔ Enables i s q x)

/-! ## The static checks -/

/-- The rank of plant state `c`, zero out of range. -/
def rankOf (pl : adapter.Plant) (c : ℕ) : ℕ := (pl.rank.val.getD c 0#u32).val

/-- A step from `source` to `target` is in range and decreases the rank. -/
def StepOK (pl : adapter.Plant) (source target : ℕ) : Prop :=
  target < pl.states.val ∧ rankOf pl target < rankOf pl source

/-- The row checks of `check_row`: ranges, adapter rows only in C, rank decrease along
every non-Letter row, and one target per encoding. -/
def RowOK (al : adapter.Alphabet) (pl : adapter.Plant) (s : adapter.Side) (r : adapter.Row) :
    Prop :=
  r.source.val < pl.states.val ∧
    match r.kind with
    | .Letter l t => l.val < al.letters.val ∧ t.val < pl.states.val
    | .Silent t => StepOK pl r.source.val t.val
    | .Observe d t => s = .Candidate ∧ d.val < al.deliveries.val ∧ StepOK pl r.source.val t.val
    | .Choose v z ts =>
      s = .Candidate ∧ v.val < al.views.val ∧ z.val < al.privates.val ∧
        ts.val.length = al.encodings.val ∧ ∀ t ∈ ts.val, StepOK pl r.source.val t.val
    | .Receipt d t => s = .Candidate ∧ d.val < al.receipts.val ∧ StepOK pl r.source.val t.val

/-- The static checks of `check_tables`, in the order of `mod.adoc`. -/
structure Static (i : Inst) : Prop where
  letters : i.alphabet.letters.val ≤ 65536
  inputs : i.alphabet.inputs.val ≤ i.alphabet.letters.val
  memories : 0 < i.adapter.memories.val
  canonical_envelope : i.canonical.states.val ≤ 64
  memories_envelope : i.adapter.memories.val ≤ 64
  candidate_envelope : i.candidate.states.val * i.adapter.memories.val ≤ 64
  anchors : 0 < i.anchors.val.length
  endpoints : ∀ s, (plant s i).endpoint.val.length = (plant s i).states.val
  ranks : ∀ s, (plant s i).rank.val.length = (plant s i).states.val
  rows : ∀ s, ∀ r ∈ (plant s i).rows.val, RowOK i.alphabet (plant s i) s r
  alone : ∀ s, ∀ j (hj : j < (plant s i).rows.val.length),
    isChoose ((plant s i).rows.val[j]).kind = true →
      ∀ j' (hj' : j' < (plant s i).rows.val.length),
        ((plant s i).rows.val[j']).source = ((plant s i).rows.val[j]).source → j' = j
  cuts : ∀ s, ∀ r ∈ (plant s i).rows.val, ∀ l t, r.kind = .Letter l t →
    l.val < i.alphabet.inputs.val →
      ∀ r' ∈ (plant s i).rows.val, r'.source.val = r.source.val → isLetter r'.kind = true
  marks : ∀ s, ∀ c < (plant s i).states.val,
    ((∀ r ∈ (plant s i).rows.val, r.source.val ≠ c) ↔
      ((plant s i).endpoint.val.getD c none).isSome = true)
  init_length : i.adapter.init.val.length = i.alphabet.initial_views.val
  init_entries : ∀ e ∈ i.adapter.init.val, e.val < i.adapter.memories.val
  observe_length :
    i.adapter.observe.val.length = i.adapter.memories.val * i.alphabet.deliveries.val
  observe_entries : ∀ e ∈ i.adapter.observe.val, e.val < i.adapter.memories.val
  choose_length : i.adapter.choose.val.length =
    i.adapter.memories.val * (i.alphabet.views.val * i.alphabet.privates.val)
  choose_entries : ∀ e ∈ i.adapter.choose.val,
    e.encoding.val < i.alphabet.encodings.val ∧ e.next.val < i.adapter.memories.val
  receipt_length :
    i.adapter.receipt.val.length = i.adapter.memories.val * i.alphabet.receipts.val
  receipt_entries : ∀ e ∈ i.adapter.receipt.val, e.val < i.adapter.memories.val
  anchor_ranges : ∀ a ∈ i.anchors.val,
    a.canonical.val < i.canonical.states.val ∧ a.candidate.val < i.candidate.states.val ∧
      a.initial_view.val < i.alphabet.initial_views.val
  budget : 0 < i.budget.val

/-- An instance the search decides: static checks and receptiveness. -/
def WellFormed (i : Inst) : Prop := Static i ∧ Receptive i

/-! ## Witnesses -/

/-- `w` is a common word at anchor `a`, and `m` separates the sides after it. -/
def Distinguishes (i : Inst) (a : ℕ) (w : List ℕ) : adapter.Mismatch → Prop
  | .Letter l s =>
    Open i .Canonical a w ∧ Open i .Candidate a w ∧
      Open i s a (w ++ [l.val]) ∧ ¬ Open i (other s) a (w ++ [l.val])
  | .Mark mk s =>
    Open i .Canonical a w ∧ Open i .Candidate a w ∧
      Marked i s a w mk ∧ ¬ Marked i (other s) a w mk

end Minerva.Verification.Adapter

/-- info: 'Minerva.Verification.Adapter.Inst' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Inst

/-- info: 'Minerva.Verification.Adapter.mems' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.mems

/-- info: 'Minerva.Verification.Adapter.plant' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.plant

/-- info: 'Minerva.Verification.Adapter.other' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.other

/-- info: 'Minerva.Verification.Adapter.pid' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.pid

/-- info: 'Minerva.Verification.Adapter.stateOf' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.stateOf

/-- info: 'Minerva.Verification.Adapter.memOf' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.memOf

/-- info: 'Minerva.Verification.Adapter.noPick' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.noPick

/-- info: 'Minerva.Verification.Adapter.silentTarget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.silentTarget

/-- info: 'Minerva.Verification.Adapter.SilentStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.SilentStep

/-- info: 'Minerva.Verification.Adapter.letterTarget' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.letterTarget

/-- info: 'Minerva.Verification.Adapter.LetterStep' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.LetterStep

/-- info: 'Minerva.Verification.Adapter.isLetter' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.isLetter

/-- info: 'Minerva.Verification.Adapter.isChoose' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.isChoose

/-- info: 'Minerva.Verification.Adapter.Terminal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Terminal

/-- info: 'Minerva.Verification.Adapter.markOf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.markOf

/-- info: 'Minerva.Verification.Adapter.Quiescent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Quiescent

/-- info: 'Minerva.Verification.Adapter.Enables' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Enables

/-- info: 'Minerva.Verification.Adapter.noAnchor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.noAnchor

/-- info: 'Minerva.Verification.Adapter.start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.start

/-- info: 'Minerva.Verification.Adapter.Reach' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Reach

/-- info: 'Minerva.Verification.Adapter.Open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Open

/-- info: 'Minerva.Verification.Adapter.Marked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Marked

/-- info: 'Minerva.Verification.Adapter.LanguagesEqual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.LanguagesEqual

/-- info: 'Minerva.Verification.Adapter.Receptive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Receptive

/-- info: 'Minerva.Verification.Adapter.rankOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.rankOf

/-- info: 'Minerva.Verification.Adapter.StepOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.StepOK

/-- info: 'Minerva.Verification.Adapter.RowOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.RowOK

/-- info: 'Minerva.Verification.Adapter.Static' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Static

/-- info: 'Minerva.Verification.Adapter.WellFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.WellFormed

/-- info: 'Minerva.Verification.Adapter.Distinguishes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Adapter.Distinguishes
