import Minerva.Experiments.FutureEvidence.FutureEvidenceThinStage

/-!
# Current-row tests for stage records

 Theorem 5. An anchored continuation record is natural exactly when each entry's row at
every later world agrees with the transported entry's current row (`natural_iff_currentRows`).
The two tests against a common future endpoint compare the same slot by functoriality. The
equivalence holds on preorders, including pairs of mutually comparable distinct worlds. The
membership form compares individual output values, and the distinct-world form skips identities.
`wf_bind_iff_currentRows` keeps the producer and all continuation entry checks explicit.

The finite-chain examples use one seed born at the top. They show that cover tests, tests from
the root alone, and tests within any fixed distance can miss incoherent records. A bind with an
empty producer and an incoherent record has an empty total denotation and fails well-formedness.
-/

namespace Minerva.Experiments.FutureEvidence.ThinStage

open CategoryTheory
open MinervaOrder.FutureEvidence DiscardChart Seeds

universe u

variable {W : Type u} [Preorder W]

/-- The source entry's row at `e` agrees with the transported entry's current row. -/
def CurrentRowEq {A B : W ⥤ Type u} {c d e : W}
    (κ : ∀ w : W, (c ⟶ w) → A.obj w → Behavior B w)
    (f : c ⟶ d) (g : d ⟶ e) (a : A.obj d) : Prop :=
  (κ d f a).app g = (κ e (f ≫ g) (A.map g a)).app (𝟙 e)

/-- Full naturality is equivalent to the current-row comparisons for all comparable pairs. -/
theorem natural_iff_currentRows {A B : W ⥤ Type u} {c : W}
    (κ : ∀ d : W, (c ⟶ d) → A.obj d → Behavior B d) :
    Natural κ ↔ ∀ (d e : W) (f : c ⟶ d) (g : d ⟶ e) (a : A.obj d),
      CurrentRowEq κ f g a := by
  constructor
  · intro nat d e f g a
    have row := congrArg (fun R : Behavior B e => R.app (𝟙 e)) (nat d e f g a)
    simpa only [CurrentRowEq, Behavior.restrict, Category.comp_id] using row
  · intro rows d e f g a
    apply Behavior.ext
    intro w h
    change (κ d f a).app (g ≫ h) = (κ e (f ≫ g) (A.map g a)).app h
    calc
      _ = (κ w (f ≫ (g ≫ h)) (A.map (g ≫ h) a)).app (𝟙 w) := rows d w f (g ≫ h) a
      _ = (κ w ((f ≫ g) ≫ h) (A.map h (A.map g a))).app (𝟙 w) := by
        rw [Category.assoc, A.map_comp_apply]
      _ = _ := (rows e w (f ≫ g) h (A.map g a)).symm

/-- A finite table can compare the two rows one output value at a time. -/
theorem natural_iff_currentRow_membership {A B : W ⥤ Type u} {c : W}
    (κ : ∀ d : W, (c ⟶ d) → A.obj d → Behavior B d) :
    Natural κ ↔ ∀ (d e : W) (f : c ⟶ d) (g : d ⟶ e) (a : A.obj d) (b : B.obj e),
      b ∈ (κ d f a).app g ↔ b ∈ (κ e (f ≫ g) (A.map g a)).app (𝟙 e) := by
  rw [natural_iff_currentRows]
  constructor
  · intro rows d e f g a b
    have row := rows d e f g a
    unfold CurrentRowEq at row
    rw [row]
  · intro members d e f g a
    exact Finset.ext (members d e f g a)

/-- A comparison at one world is an identity. All distinct comparable pairs still participate. -/
theorem natural_iff_distinct_currentRows {A B : W ⥤ Type u} {c : W}
    (κ : ∀ d : W, (c ⟶ d) → A.obj d → Behavior B d) :
    Natural κ ↔ ∀ (d e : W) (f : c ⟶ d) (g : d ⟶ e) (a : A.obj d),
      d ≠ e → CurrentRowEq κ f g a := by
  rw [natural_iff_currentRows]
  constructor
  · intro rows d e f g a _
    exact rows d e f g a
  · intro rows d e f g a
    by_cases same : d = e
    · subst e
      have identity : g = 𝟙 d := Subsingleton.elim _ _
      subst g
      simp only [CurrentRowEq, Category.comp_id, A.map_id_apply]
    · exact rows d e f g a same

/-- Bind well-formedness tests every continuation slot, regardless of the producer's choices. -/
theorem wf_bind_iff_currentRows {A B : W ⥤ Type u} {c : W} (producer : Term A c)
    (K : ∀ d : W, (c ⟶ d) → A.obj d → Term B d) :
    WF (Term.bind producer K) ↔
      WF producer ∧ (∀ d f a, WF (K d f a)) ∧
        ∀ (d e : W) (f : c ⟶ d) (g : d ⟶ e) (a : A.obj d),
          CurrentRowEq (fun d f a => denote (K d f a)) f g a := by
  rw [WF, natural_iff_currentRows]

namespace NaturalityExamples

/-- One value at each world of the chain from `0` to `n+1`. -/
abbrev chainPoint (n : Nat) : Fin (n + 2) ⥤ Type := (Functor.const (Fin (n + 2))).obj Unit

/-- Exactly one slot contains a seed born at the top. Every other slot is zero. -/
def delayedRecord {n : Nat} (source : Fin (n + 2)) (d : Fin (n + 2))
    (_ : (0 : Fin (n + 2)) ⟶ d) (_ : (chainPoint n).obj d) : Term (chainPoint n) d :=
  if d = source then Term.seed ⟨Fin.last (n + 1), Fin.le_last d, ()⟩ else Term.zero

private theorem mem_delayedRecord {n : Nat} (source d e : Fin (n + 2))
    (f : (0 : Fin (n + 2)) ⟶ d) (g : d ⟶ e) (a : (chainPoint n).obj d)
    (b : (chainPoint n).obj e) :
    b ∈ (denote (delayedRecord source d f a)).app g ↔ d = source ∧ e = Fin.last (n + 1) := by
  by_cases slot : d = source
  · rw [delayedRecord, if_pos slot, denote, Seed.mem_trajectory]
    change (∃ _ : Fin.last (n + 1) ≤ e, () = b) ↔ _
    constructor
    · rintro ⟨above, _⟩
      exact ⟨slot, le_antisymm (Fin.le_last e) above⟩
    · rintro ⟨_, rfl⟩
      cases b
      exact ⟨le_rfl, rfl⟩
  · simp [delayedRecord, slot, denote, Behavior.empty]

/-- When the seed's slot precedes its birth, the current-row test from that slot to the top
exhibits a disagreement. -/
theorem delayedRecord_not_natural {n : Nat} {source : Fin (n + 2)}
    (beforeTop : source < Fin.last (n + 1)) :
    ¬ Natural (fun d f a => denote (delayedRecord source d f a)) := by
  intro natural
  have members := (natural_iff_currentRow_membership _).mp natural source (Fin.last (n + 1))
    (homOfLE (Fin.zero_le source)) (homOfLE beforeTop.le) () ()
  rw [mem_delayedRecord, mem_delayedRecord] at members
  exact beforeTop.ne ((members.mp ⟨rfl, rfl⟩).1.symm)

/-- A delayed seed at the root passes every current-row comparison whose endpoints are at most
`n` steps apart. Its failing comparison has distance `n+1`. -/
theorem bounded_currentRows_do_not_imply_natural (n : Nat) :
    (∀ (d e : Fin (n + 2)) (f : (0 : Fin (n + 2)) ⟶ d) (g : d ⟶ e)
      (a : (chainPoint n).obj d), e.val ≤ d.val + n →
        CurrentRowEq (fun d f a => denote (delayedRecord (0 : Fin (n + 2)) d f a)) f g a) ∧
      ¬ Natural (fun d f a => denote (delayedRecord (0 : Fin (n + 2)) d f a)) := by
  have beforeTop : (0 : Fin (n + 2)) < Fin.last (n + 1) := Fin.last_pos'
  refine ⟨?_, delayedRecord_not_natural beforeTop⟩
  intro d e f g a near
  apply Finset.ext
  intro b
  rw [mem_delayedRecord, mem_delayedRecord]
  constructor
  · rintro ⟨rfl, rfl⟩
    simp at near
  · rintro ⟨atRoot, atTop⟩
    exact False.elim (beforeTop.ne (atRoot.symm.trans atTop))

/-- On `0 < 1 < 2`, the record with the seed at slot `0` passes both cover comparisons. -/
theorem cover_currentRows_do_not_imply_natural :
    (∀ (d e : Fin 3) (f : (0 : Fin 3) ⟶ d) (g : d ⟶ e) (a : (chainPoint 1).obj d),
      e.val ≤ d.val + 1 →
        CurrentRowEq (fun d f a => denote (delayedRecord (0 : Fin 3) d f a)) f g a) ∧
      ¬ Natural (fun d f a => denote (delayedRecord (0 : Fin 3) d f a)) :=
  bounded_currentRows_do_not_imply_natural 1

/-- On `0 < 1 < 2`, a seed born at `2` in the slot for `1` passes all comparisons starting
at `0`. It fails the comparison from `1` to `2`. -/
theorem root_currentRows_do_not_imply_natural :
    (∀ (e : Fin 3) (g : (0 : Fin 3) ⟶ e) (a : (chainPoint 1).obj (0 : Fin 3)),
      CurrentRowEq (fun d f a => denote (delayedRecord (1 : Fin 3) d f a)) (𝟙 0) g a) ∧
      ¬ Natural (fun d f a => denote (delayedRecord (1 : Fin 3) d f a)) := by
  have beforeTop : (1 : Fin 3) < Fin.last 2 := by decide
  refine ⟨?_, delayedRecord_not_natural beforeTop⟩
  intro e g a
  apply Finset.ext
  intro b
  rw [mem_delayedRecord, mem_delayedRecord]
  constructor
  · rintro ⟨impossible, _⟩
    exact False.elim ((by decide : (0 : Fin 3) ≠ 1) impossible)
  · rintro ⟨atSource, atTop⟩
    exact False.elim (beforeTop.ne (atSource.symm.trans atTop))

/-- The bind with an empty producer and an incoherent record fails well-formedness and has
an empty total denotation. -/
theorem empty_producer_masks_incoherence :
    let e := Term.bind (Term.zero : Term (chainPoint 1) (0 : Fin 3)) (delayedRecord (0 : Fin 3))
    ¬ WF e ∧ denote e = Behavior.empty ∧ Thin (denote e) := by
  dsimp only
  have notNatural := cover_currentRows_do_not_imply_natural.2
  have empty : denote
      (Term.bind (Term.zero : Term (chainPoint 1) (0 : Fin 3)) (delayedRecord (0 : Fin 3))) =
      Behavior.empty := by
    rw [denote, bindRecord, dif_neg notNatural]
  refine ⟨fun wf => notNatural wf.2.2, empty, ?_⟩
  rw [empty]
  intro d f
  simp [Behavior.empty]

end NaturalityExamples

end Minerva.Experiments.FutureEvidence.ThinStage

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.CurrentRowEq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.CurrentRowEq

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.natural_iff_currentRows' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.natural_iff_currentRows

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.natural_iff_currentRow_membership' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.natural_iff_currentRow_membership

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.natural_iff_distinct_currentRows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.natural_iff_distinct_currentRows

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.wf_bind_iff_currentRows' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.wf_bind_iff_currentRows

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.NaturalityExamples.delayedRecord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.NaturalityExamples.delayedRecord

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.NaturalityExamples.delayedRecord_not_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.NaturalityExamples.delayedRecord_not_natural

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.NaturalityExamples.bounded_currentRows_do_not_imply_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.NaturalityExamples.bounded_currentRows_do_not_imply_natural

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.NaturalityExamples.cover_currentRows_do_not_imply_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.NaturalityExamples.cover_currentRows_do_not_imply_natural

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.NaturalityExamples.root_currentRows_do_not_imply_natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.NaturalityExamples.root_currentRows_do_not_imply_natural

/-- info: 'Minerva.Experiments.FutureEvidence.ThinStage.NaturalityExamples.empty_producer_masks_incoherence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.ThinStage.NaturalityExamples.empty_producer_masks_incoherence
