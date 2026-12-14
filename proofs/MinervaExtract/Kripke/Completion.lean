import Kripke.Proofs
import MinervaOrder.IntuitionisticCertificates

/-!
# Enumerated rows as admissible completions

Stored state values are world identities; duplicate records share a world.
Read prefixes supply edges, and their end markers justify closed rows.
-/

namespace Kripke

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Intuitionistic
open MinervaOrder.Spine (LTS)

variable {M I F S A E V R Atom : Type}

abbrev Known (nodes : List (kripke.search.Node S A)) := {s : S // Stored nodes s}

def knownAt (nodes : List (kripke.search.Node S A)) (i : Fin nodes.length) : Known nodes :=
  ⟨nodes[i.val].state, i.val, i.isLt, rfl⟩

theorem knownAt_surjective (nodes : List (kripke.search.Node S A)) :
    Function.Surjective (knownAt nodes) := by
  rintro ⟨s, i, hi, equal⟩
  exact ⟨⟨i, hi⟩, Subtype.ext equal⟩

instance knownFinite (nodes : List (kripke.search.Node S A)) : Finite (Known nodes) :=
  Finite.of_surjective (knownAt nodes) (knownAt_surjective nodes)

theorem knownAt_eq_iff (nodes : List (kripke.search.Node S A)) (i j : Fin nodes.length) :
    knownAt nodes i = knownAt nodes j ↔ nodes[i.val].state = nodes[j.val].state :=
  Subtype.ext_iff

def Presents (MI : kripke.Model M S A E) (model : M) (T : LTS S A) : Prop :=
  ∀ s a t, (enumerated MI model).step s a t ↔ T.step s a t

def unlabelled (T : LTS S A) : LTS S Unit := ⟨fun s _ t => T.Move s t⟩

theorem unlabelled_reach (T : LTS S A) (w v : S) :
    (unlabelled T).Reach w v ↔ T.Reach w v := by
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ move ih =>
      obtain ⟨_, step⟩ := move
      exact Relation.ReflTransGen.tail ih step
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ move ih => exact Relation.ReflTransGen.tail ih ⟨(), move⟩

def unlabelledMap (T : LTS S A) : SpineFrame.World (unlabelled T) →o SpineFrame.World T where
  toFun w := ⟨w.state⟩
  monotone' _ _ h := (unlabelled_reach T _ _).mp h

theorem unlabelled_forces (T : LTS S A) (N : Model (SpineFrame.World T) Atom)
    (w : S) (φ : Formula Atom) :
    (N.pullback (unlabelledMap T)).Forces ⟨w⟩ φ ↔ N.Forces ⟨w⟩ φ := by
  apply N.forces_pullback_iff
  intro v z reachable
  exact ⟨⟨z.state⟩, (unlabelled_reach T _ _).mpr reachable, rfl⟩

structure ReadRows (MI : kripke.Model M S A E) (model : M)
    (nodes : List (kripke.search.Node S A)) where
  next : Known nodes → Std.Usize
  read : ∀ s, RowStored MI model nodes s.val (next s)

namespace ReadRows

variable {MI : kripke.Model M S A E} {model : M} {nodes : List (kripke.search.Node S A)}

def system (R : ReadRows MI model nodes) : LTS (Known nodes) Unit where
  step s _ t := ∃ i : Std.Usize, i.val < (R.next s).val ∧
    ∃ a, Slot MI model s.val i (.Step a t.val)

def closed (R : ReadRows MI model nodes) (s : Known nodes) : Prop :=
  Slot MI model s.val (R.next s) .End

theorem step_enumerated (R : ReadRows MI model nodes) {s t : Known nodes}
    (h : R.system.step s () t) : (enumerated MI model).Move s.val t.val := by
  obtain ⟨i, hi, a, slot⟩ := h
  exact ⟨a, i, slot, fun j hj => (R.read s).1 j (lt_trans hj hi)⟩

def stateMap (R : ReadRows MI model nodes) (T : LTS S A) (presents : Presents MI model T) :
    SpineFrame.World R.system →o SpineFrame.World T where
  toFun w := ⟨w.state.val⟩
  monotone' := by
    rintro ⟨s⟩ ⟨t⟩ h
    change T.Reach s.val t.val
    change R.system.Reach s t at h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ move ih =>
      obtain ⟨label, step⟩ := move
      cases label
      obtain ⟨a, edge⟩ := R.step_enumerated step
      exact LTS.Reach.tail ih ((presents _ _ _).mp edge)

def exploration (R : ReadRows MI model nodes) (T : LTS S A) (presents : Presents MI model T)
    (N : Model (SpineFrame.World T) Atom) : Exploration (Known nodes) Atom where
  system := R.system
  model := N.pullback (R.stateMap T presents)
  closed := R.closed

def completion (R : ReadRows MI model nodes) (T : LTS S A) (presents : Presents MI model T)
    (N : Model (SpineFrame.World T) Atom) : Completion (R.exploration T presents N) where
  World := S
  system := unlabelled T
  model := N.pullback (unlabelledMap T)
  embed := ⟨Subtype.val, Subtype.val_injective⟩
  steps h := by
    obtain ⟨a, edge⟩ := R.step_enumerated h
    exact ⟨a, (presents _ _ _).mp edge⟩
  atoms _ _ := Iff.rfl
  closed s hend v move := by
    obtain ⟨a, edge⟩ := move
    obtain ⟨i, slot, prefixOpen⟩ := (presents _ _ _).mpr edge
    have hi := step_lt_end MI model slot prefixOpen hend
    have stored := (R.read s).2 i hi a v slot
    exact ⟨⟨v, stored⟩, ⟨i, hi, a, slot⟩, rfl⟩

theorem evidence_sound (R : ReadRows MI model nodes) (T : LTS S A) (presents : Presents MI model T)
    (N : Model (SpineFrame.World T) Atom) {w : Known nodes} {φ : Formula Atom} {claim : Claim}
    (evidence : Evidence (R.exploration T presents N) w φ claim) :
    Claim.Holds N ⟨w.val⟩ φ claim := by
  have h := evidence.sound (R.completion T presents N)
  cases claim with
  | forced => exact (unlabelled_forces T N w.val φ).mp h
  | notForced => exact fun hf => h ((unlabelled_forces T N w.val φ).mpr hf)
  | negationForced => exact (unlabelled_forces T N w.val φ.neg).mp h

theorem forces_iff_of_closed_cone (R : ReadRows MI model nodes) (T : LTS S A)
    (presents : Presents MI model T) (N : Model (SpineFrame.World T) Atom) {w : Known nodes}
    (closed : (R.exploration T presents N).ClosedCone w) (φ : Formula Atom) :
    (R.exploration T presents N).model.Forces ⟨w⟩ φ ↔ N.Forces ⟨w.val⟩ φ :=
  ((R.completion T presents N).forces_iff_of_closed_cone closed φ).symm.trans
    (unlabelled_forces T N w.val φ)

private theorem done (table : ClosedTable MI model nodes) (s : Known nodes) :
    RowDone MI model nodes s.val := by
  obtain ⟨k, hk, equal⟩ := s.property
  rw [← equal]
  exact table.rows k hk

noncomputable def ofClosedTable (table : ClosedTable MI model nodes) : ReadRows MI model nodes where
  next s := (done table s).choose
  read s := (done table s).choose_spec.2

theorem ofClosedTable_closed (table : ClosedTable MI model nodes) (s : Known nodes) :
    (ofClosedTable table).closed s :=
  (done table s).choose_spec.1

theorem ofClosedTable_cone (table : ClosedTable MI model nodes) (T : LTS S A)
    (presents : Presents MI model T) (N : Model (SpineFrame.World T) Atom) (w : Known nodes) :
    ((ofClosedTable table).exploration T presents N).ClosedCone w :=
  fun v _ => ofClosedTable_closed table v

end ReadRows

theorem complete_forcing (MI : kripke.Model M S A E) (II : kripke.Invariant I S V)
    (FI : kripke.Final F S R) (model : M) (invariant : I) (terminal : F)
    (total : Total MI II model invariant) (sound : EqSound MI) (answers : Answers FI terminal)
    (limits : kripke.Limits) (stats : kripke.Statistics)
    (completed : kripke.search.check MI II FI model invariant terminal limits =
      ok (.Complete stats))
    (T : LTS S A) (presents : Presents MI model T) (N : Model (SpineFrame.World T) Atom) :
    ∃ (nodes : List (kripke.search.Node S A)) (table : ClosedTable MI model nodes),
      AllHold II invariant nodes ∧ ∀ (w : Known nodes) (φ : Formula Atom),
        ((ReadRows.ofClosedTable table).exploration T presents N).model.Forces ⟨w⟩ φ ↔
          N.Forces ⟨w.val⟩ φ := by
  obtain ⟨nodes, table, hold⟩ :=
    complete_table MI II model invariant FI terminal total sound answers limits stats completed
  exact ⟨nodes, table, hold, fun w φ =>
    (ReadRows.ofClosedTable table).forces_iff_of_closed_cone T presents N
      (ReadRows.ofClosedTable_cone table T presents N w) φ⟩

theorem root_complete_forcing (MI : kripke.Model M S A E) (II : kripke.Invariant I S V)
    (FI : kripke.Final F S R) (model : M) (invariant : I) (terminal : F)
    (total : Total MI II model invariant) (sound : EqSound MI) (answers : Answers FI terminal)
    (limits : kripke.Limits) (stats : kripke.Statistics)
    (completed : kripke.kripke_check_extraction_root MI II FI model invariant terminal limits =
      ok (.Complete stats))
    (T : LTS S A) (presents : Presents MI model T) (N : Model (SpineFrame.World T) Atom) :
    ∃ (nodes : List (kripke.search.Node S A)) (table : ClosedTable MI model nodes),
      AllHold II invariant nodes ∧ ∀ (w : Known nodes) (φ : Formula Atom),
        ((ReadRows.ofClosedTable table).exploration T presents N).model.Forces ⟨w⟩ φ ↔
          N.Forces ⟨w.val⟩ φ :=
  complete_forcing MI II FI model invariant terminal total sound answers limits stats completed T
    presents N

end Kripke

/-- info: 'Kripke.knownAt_surjective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.knownAt_surjective

/-- info: 'Kripke.knownFinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.knownFinite

/-- info: 'Kripke.knownAt_eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.knownAt_eq_iff

/-- info: 'Kripke.unlabelled_reach' does not depend on any axioms -/
#guard_msgs in
#print axioms Kripke.unlabelled_reach

/-- info: 'Kripke.unlabelled_forces' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.unlabelled_forces

/-- info: 'Kripke.ReadRows.step_enumerated' does not depend on any axioms -/
#guard_msgs in
#print axioms Kripke.ReadRows.step_enumerated

/-- info: 'Kripke.ReadRows.evidence_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.ReadRows.evidence_sound

/-- info: 'Kripke.ReadRows.forces_iff_of_closed_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.ReadRows.forces_iff_of_closed_cone

/-- info: 'Kripke.ReadRows.ofClosedTable_closed' depends on axioms: [Classical.choice] -/
#guard_msgs in
#print axioms Kripke.ReadRows.ofClosedTable_closed

/-- info: 'Kripke.ReadRows.ofClosedTable_cone' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.ReadRows.ofClosedTable_cone

/-- info: 'Kripke.complete_forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.complete_forcing

/-- info: 'Kripke.root_complete_forcing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.root_complete_forcing
