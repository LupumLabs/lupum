/- Rows end at their first end marker; roots end at the first `None`.

   Callback totality and one-way equality soundness are explicit premises.
   The final designation has its own totality premise, `Answers`.
   The enumerated relation need not equal the caller's intended relation. -/
import Kripke.Funs
import MinervaOrder.Spine

open Aeneas Aeneas.Std Result ControlFlow Error
open minerva
open MinervaOrder.Spine

namespace Kripke

variable {M I F S A E V R : Type}

/-! ## The enumerated system -/

section Model

variable (MI : kripke.Model M S A E) (model : M)

def Slot (s : S) (i : Std.Usize) (x : kripke.Successor S A) : Prop :=
  MI.successor model s i = ok (.Ok x)

/-- Every slot below `i` answers normally with a slot that is not the end marker. -/
def Open (s : S) (i : Std.Usize) : Prop :=
  ∀ j : Std.Usize, j.val < i.val → ∃ x, Slot MI model s j x ∧ x ≠ .End

/-- The enumerated system: the labelled steps read before a row's first end marker. -/
def enumerated : LTS S A :=
  ⟨fun s a t => ∃ i, Slot MI model s i (.Step a t) ∧ Open MI model s i⟩

/-- `s` is read as a root: an initial slot answers `some s` and every earlier slot
answers `some`. -/
def Root (s : S) : Prop :=
  ∃ i : Std.Usize, MI.initial model i = ok (.Ok (some s)) ∧
    ∀ j : Std.Usize, j.val < i.val → ∃ t, MI.initial model j = ok (.Ok (some t))

/-- Reachable from an enumerated root through enumerated steps. -/
def Reachable (s : S) : Prop := ∃ r, Root MI model r ∧ (enumerated MI model).Reach r s

theorem Slot.unique {s : S} {i : Std.Usize} {x y : kripke.Successor S A}
    (hx : Slot MI model s i x) (hy : Slot MI model s i y) : x = y := by
  unfold Slot at hx hy
  rw [hx] at hy
  exact core.result.Result.Ok.inj (Result.ok.inj hy)

/-- A step's slot lies below the row's end marker. -/
theorem step_lt_end {s : S} {a : A} {t : S} {i n : Std.Usize}
    (hs : Slot MI model s i (.Step a t)) (ho : Open MI model s i)
    (he : Slot MI model s n .End) : i.val < n.val := by
  by_contra h
  rcases Nat.lt_or_ge n.val i.val with hlt | hge
  · obtain ⟨x, hx, hne⟩ := ho n hlt
    exact hne (Slot.unique MI model hx he)
  · have : i = n := UScalar.eq_of_val_eq (by omega)
    subst this
    cases Slot.unique MI model hs he

/-- A root is read before the initial enumeration's first `None`. -/
theorem root_lt_none {s : S} {n : Std.Usize} (hr : Root MI model s)
    (hn : MI.initial model n = ok (.Ok none)) :
    ∃ i : Std.Usize, i.val < n.val ∧ MI.initial model i = ok (.Ok (some s)) := by
  obtain ⟨i, hi, hprev⟩ := hr
  refine ⟨i, ?_, hi⟩
  by_contra h
  rcases Nat.lt_or_ge n.val i.val with hlt | hge
  · obtain ⟨t, ht⟩ := hprev n hlt
    rw [hn] at ht
    cases core.result.Result.Ok.inj (Result.ok.inj ht)
  · have : i = n := UScalar.eq_of_val_eq (by omega)
    subst this
    rw [hn] at hi
    cases core.result.Result.Ok.inj (Result.ok.inj hi)

/-- The row of `s` ends at `n`, and every slot below `n` is disabled. -/
def Exhausted (s : S) : Prop :=
  ∃ n : Std.Usize, Slot MI model s n .End ∧
    ∀ j : Std.Usize, j.val < n.val → Slot MI model s j .Disabled

/-- A row without a step before its end marker is terminal in the enumerated system. -/
theorem Exhausted.terminal {s : S} (h : Exhausted MI model s) :
    (enumerated MI model).Terminal s := by
  rintro a t ⟨i, hs, ho⟩
  obtain ⟨n, hend, hdisabled⟩ := h
  cases Slot.unique MI model hs (hdisabled i (step_lt_end MI model hs ho hend))

end Model

/-! ## The invariant, and the premises -/

section Invariant

variable (II : kripke.Invariant I S V) (invariant : I)

def Holds (s : S) : Prop := II.holds invariant s = ok (.Ok ())

end Invariant

/-! ## The final designation -/

section Final

variable (FI : kripke.Final F S R) (terminal : F)

/-- The designation accepts `s` as a final state. -/
def Accepts (s : S) : Prop := FI.accepts terminal s = ok (.Ok ())

/-- Every call of the designation answers without failing or diverging. This is
a premise beside `Total`, which covers the model and the invariant. -/
def Answers : Prop := ∀ s, ∃ r, FI.accepts terminal s = ok r

end Final

/-- Every instance call answers without failing or diverging. In the generated
model a call is a pure function of its arguments, so the cancellation probe is
one Boolean for the whole run. -/
structure Total (MI : kripke.Model M S A E) (II : kripke.Invariant I S V)
    (model : M) (invariant : I) : Prop where
  cancelled : ∃ b, II.cancelled invariant = ok b
  holds : ∀ s, ∃ r, II.holds invariant s = ok r
  initial : ∀ i, ∃ r, MI.initial model i = ok r
  successor : ∀ s i, ∃ r, MI.successor model s i = ok r
  eq : ∀ a b, ∃ r, MI.corecmpEqInst.partialEqInst.eq a b = ok r

/-- An equality answer of `true` is a literal equality. False negatives may
retain duplicate states; false positives are excluded. -/
def EqSound (MI : kripke.Model M S A E) : Prop :=
  ∀ a b, MI.corecmpEqInst.partialEqInst.eq a b = ok true → a = b

/-! ## Traces -/

/-- The recorded steps are consecutive steps of `T` from `s`. -/
def Follows (T : LTS S A) : S → List (kripke.TraceStep S A) → Prop
  | _, [] => True
  | s, step :: rest => T.step s step.action step.state ∧ Follows T step.state rest

def lastState (s : S) : List (kripke.TraceStep S A) → S
  | [] => s
  | step :: rest => lastState step.state rest

theorem Follows.path (T : LTS S A) :
    ∀ (s : S) (steps : List (kripke.TraceStep S A)), Follows T s steps →
      T.Path (steps.map (·.action)) s (lastState s steps)
  | _, [], _ => LTS.Path.nil _
  | _, _ :: rest, ⟨hstep, hrest⟩ => LTS.Path.cons hstep (Follows.path T _ rest hrest)

theorem Follows.reach (T : LTS S A) (s : S) (steps : List (kripke.TraceStep S A))
    (h : Follows T s steps) : T.Reach s (lastState s steps) :=
  (Follows.path T s steps h).reach

/-- What a returned counterexample certifies: an enumerated root, enumerated
steps, and the invariant's refusal at the end. -/
structure TraceSound (MI : kripke.Model M S A E) (II : kripke.Invariant I S V)
    (model : M) (invariant : I) (v : V) (trace : kripke.Trace S A) : Prop where
  root : Root MI model trace.initial
  follows : Follows (enumerated MI model) trace.initial trace.steps.val
  violates : II.holds invariant (lastState trace.initial trace.steps.val) = ok (.Err v)

/-- What a returned stuck state certifies: an enumerated root, enumerated steps,
an exhausted row at the end, and the designation's refusal there. -/
structure StuckSound (MI : kripke.Model M S A E) (FI : kripke.Final F S R)
    (model : M) (terminal : F) (r : R) (trace : kripke.Trace S A) : Prop where
  root : Root MI model trace.initial
  follows : Follows (enumerated MI model) trace.initial trace.steps.val
  exhausted : Exhausted MI model (lastState trace.initial trace.steps.val)
  refuses : FI.accepts terminal (lastState trace.initial trace.steps.val) = ok (.Err r)

/-! ## The node table -/

def Stored (nodes : List (kripke.search.Node S A)) (t : S) : Prop :=
  ∃ k, ∃ h : k < nodes.length, nodes[k].state = t

/-- Parent links point at earlier nodes through enumerated steps; unlinked nodes
are roots. -/
structure Links (MI : kripke.Model M S A E) (model : M)
    (nodes : List (kripke.search.Node S A)) : Prop where
  root : ∀ k (h : k < nodes.length), nodes[k].parent = none → Root MI model nodes[k].state
  step : ∀ k (h : k < nodes.length) (p : Std.Usize) (a : A),
    nodes[k].parent = some (p, a) →
      ∃ hp : p.val < k, (enumerated MI model).step nodes[p.val].state a nodes[k].state

def AllHold (II : kripke.Invariant I S V) (invariant : I)
    (nodes : List (kripke.search.Node S A)) : Prop :=
  ∀ k (h : k < nodes.length), Holds II invariant nodes[k].state

/-- Every stored state without an enumerated step is accepted as final. -/
def AllSettled (MI : kripke.Model M S A E) (FI : kripke.Final F S R) (model : M)
    (terminal : F) (nodes : List (kripke.search.Node S A)) : Prop :=
  ∀ k (h : k < nodes.length), (enumerated MI model).Terminal nodes[k].state →
    Accepts FI terminal nodes[k].state

/-- Every root read below `n` is stored. -/
def RootsStored (MI : kripke.Model M S A E) (model : M)
    (nodes : List (kripke.search.Node S A)) (n : Std.Usize) : Prop :=
  ∀ j : Std.Usize, j.val < n.val →
    ∃ t, MI.initial model j = ok (.Ok (some t)) ∧ Stored nodes t

/-- The row of `s` is open through `i`, and every step below `i` has a stored target. -/
def RowStored (MI : kripke.Model M S A E) (model : M)
    (nodes : List (kripke.search.Node S A)) (s : S) (i : Std.Usize) : Prop :=
  Open MI model s i ∧
    ∀ j : Std.Usize, j.val < i.val → ∀ a t, Slot MI model s j (.Step a t) → Stored nodes t

/-- The whole row of `s` was read, and every step has a stored target. -/
def RowDone (MI : kripke.Model M S A E) (model : M)
    (nodes : List (kripke.search.Node S A)) (s : S) : Prop :=
  ∃ n, Slot MI model s n .End ∧ RowStored MI model nodes s n

structure ClosedTable (MI : kripke.Model M S A E) (model : M)
    (nodes : List (kripke.search.Node S A)) : Prop where
  roots : ∀ s, Root MI model s → Stored nodes s
  rows : ∀ k (h : k < nodes.length), RowDone MI model nodes nodes[k].state

theorem Stored.mono {nodes nodes' : List (kripke.search.Node S A)}
    (h : nodes <+: nodes') {t : S} (hs : Stored nodes t) : Stored nodes' t := by
  obtain ⟨tail, rfl⟩ := h
  obtain ⟨k, hk, rfl⟩ := hs
  exact ⟨k, by simp; omega, by simp [List.getElem_append_left hk]⟩

theorem Links.mono (MI : kripke.Model M S A E) (model : M)
    {nodes nodes' : List (kripke.search.Node S A)} (h : nodes <+: nodes')
    (hl : Links MI model nodes') : Links MI model nodes := by
  obtain ⟨tail, rfl⟩ := h
  constructor
  · intro k hk hp
    have hk' : k < (nodes ++ tail).length := by simp; omega
    have := hl.root k hk' (by simpa [List.getElem_append_left hk] using hp)
    simpa [List.getElem_append_left hk] using this
  · intro k hk p a hp
    have hk' : k < (nodes ++ tail).length := by simp; omega
    obtain ⟨hlt, hs⟩ := hl.step k hk' p a (by simpa [List.getElem_append_left hk] using hp)
    refine ⟨hlt, ?_⟩
    simpa [List.getElem_append_left hk, List.getElem_append_left (lt_trans hlt hk)] using hs

theorem RootsStored.mono (MI : kripke.Model M S A E) (model : M)
    {nodes nodes' : List (kripke.search.Node S A)} (h : nodes <+: nodes')
    {n : Std.Usize} (hr : RootsStored MI model nodes n) : RootsStored MI model nodes' n := by
  intro j hj
  obtain ⟨t, ht, hs⟩ := hr j hj
  exact ⟨t, ht, hs.mono h⟩

theorem RowStored.mono (MI : kripke.Model M S A E) (model : M)
    {nodes nodes' : List (kripke.search.Node S A)} (h : nodes <+: nodes')
    {s : S} {i : Std.Usize} (hr : RowStored MI model nodes s i) :
    RowStored MI model nodes' s i :=
  ⟨hr.1, fun j hj a t hs => (hr.2 j hj a t hs).mono h⟩

theorem RowDone.mono (MI : kripke.Model M S A E) (model : M)
    {nodes nodes' : List (kripke.search.Node S A)} (h : nodes <+: nodes')
    {s : S} (hr : RowDone MI model nodes s) : RowDone MI model nodes' s := by
  obtain ⟨n, hn, hs⟩ := hr
  exact ⟨n, hn, hs.mono MI model h⟩

/-- Every node with links is reachable. -/
theorem Links.reachable (MI : kripke.Model M S A E) (model : M)
    {nodes : List (kripke.search.Node S A)} (hl : Links MI model nodes) :
    ∀ k (h : k < nodes.length), Reachable MI model nodes[k].state := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    cases hp : nodes[k].parent with
    | none => exact ⟨_, hl.root k hk hp, LTS.Reach.refl _ _⟩
    | some pa =>
      obtain ⟨p, a⟩ := pa
      obtain ⟨hlt, hs⟩ := hl.step k hk p a hp
      obtain ⟨r, hr, hreach⟩ := ih p.val hlt (lt_trans hlt hk)
      exact ⟨r, hr, hreach.tail hs⟩

/-- A closed table stores every reachable state: roots are stored and every
stored state's row is done. -/
theorem reachable_stored (MI : kripke.Model M S A E) (model : M)
    {nodes : List (kripke.search.Node S A)}
    (hroots : ∀ s, Root MI model s → Stored nodes s)
    (hrows : ∀ k (h : k < nodes.length), RowDone MI model nodes nodes[k].state) :
    ∀ s, Reachable MI model s → Stored nodes s := by
  rintro s ⟨r, hr, hreach⟩
  induction hreach with
  | refl => exact hroots r hr
  | tail _ hstep ih =>
    obtain ⟨a, hstep⟩ := hstep
    obtain ⟨k, hk, hkeq⟩ := ih
    obtain ⟨n, hend, hopen, hstored⟩ := hrows k hk
    obtain ⟨i, hslot, hopen'⟩ := hstep
    rw [← hkeq] at hslot hopen'
    exact hstored i (step_lt_end MI model hslot hopen' hend) a _ hslot

theorem AllHold.stored (II : kripke.Invariant I S V) (invariant : I)
    {nodes : List (kripke.search.Node S A)} (h : AllHold II invariant nodes)
    {t : S} (hs : Stored nodes t) : Holds II invariant t := by
  obtain ⟨k, hk, rfl⟩ := hs
  exact h k hk

theorem AllSettled.stored (MI : kripke.Model M S A E) (FI : kripke.Final F S R) (model : M)
    (terminal : F) {nodes : List (kripke.search.Node S A)}
    (h : AllSettled MI FI model terminal nodes) {t : S} (hs : Stored nodes t)
    (ht : (enumerated MI model).Terminal t) : Accepts FI terminal t := by
  obtain ⟨k, hk, rfl⟩ := hs
  exact h k hk ht

end Kripke

/-- info: 'Kripke.Slot.unique' does not depend on any axioms -/
#guard_msgs in
#print axioms Kripke.Slot.unique

/-- info: 'Kripke.step_lt_end' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.step_lt_end

/-- info: 'Kripke.root_lt_none' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.root_lt_none

/-- info: 'Kripke.Exhausted.terminal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Exhausted.terminal

/-- info: 'Kripke.Follows.path' does not depend on any axioms -/
#guard_msgs in
#print axioms Kripke.Follows.path

/-- info: 'Kripke.Follows.reach' does not depend on any axioms -/
#guard_msgs in
#print axioms Kripke.Follows.reach

/-- info: 'Kripke.Stored.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Stored.mono

/-- info: 'Kripke.Links.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Links.mono

/-- info: 'Kripke.RootsStored.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.RootsStored.mono

/-- info: 'Kripke.RowStored.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.RowStored.mono

/-- info: 'Kripke.RowDone.mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.RowDone.mono

/-- info: 'Kripke.Links.reachable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Links.reachable

/-- info: 'Kripke.reachable_stored' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.reachable_stored

/-- info: 'Kripke.AllHold.stored' does not depend on any axioms -/
#guard_msgs in
#print axioms Kripke.AllHold.stored

/-- info: 'Kripke.AllSettled.stored' does not depend on any axioms -/
#guard_msgs in
#print axioms Kripke.AllSettled.stored
