import MinervaOrder.PetriEnabling
import MinervaOrder.PetriArchive

/-!
# Redundant one-use implementations

Two copies of each source action share its control token and write distinct
private receipts. Independent actions reserve separate controls. The evidence
relates every enabled copy, including their residuals after the other action.
-/

namespace MinervaOrder.PetriNet.EnablingExamples

open Spine Spine.OccurrenceSystem

abbrev Place := Bool ⊕ (Bool × Bool)
abbrev Kind := Bool × Bool

def net : Net Place Kind where
  pre p k := match p with
    | .inl a => if a = k.1 then 1 else 0
    | .inr _ => 0
  post p k := match p with
    | .inl _ => 0
    | .inr copy => if copy = k then 1 else 0
  initial p := match p with
    | .inl _ => 1
    | .inr _ => 0

def source : OccurrenceSystem (Finset Bool) Bool where
  Step available := {a : Bool // a ∈ available}
  target := fun {available} e => available.erase e.1
  label e := e.1

def sourceSuccessors : source.Successors where
  after pending executed residual := pending.1 ≠ executed.1 ∧ residual.1 = pending.1

def target : OccurrenceSystem (Place → ℕ) Bool := labelledOccurrences net Prod.fst

def targetSuccessors : target.Successors := labelledSuccessors net Prod.fst

def Controls (available : Finset Bool) (m : Place → ℕ) : Prop :=
  ∀ a, m (.inl a) = if a ∈ available then 1 else 0

def receipt (k : Kind) : Receipt net (.inr k) where
  control := .inl k.1
  unread _ := rfl
  nonrenewable _ := rfl
  charged other := by
    by_cases same : k = other
    · subst other; simp [net]
    · simp [net, same]
  initial := Nat.le_refl 1

theorem receipts_bounded {m : Place → ℕ} (reachable : Reachable net m) (k : Kind) :
    m (.inr k) ≤ 1 := (receipt k).bounded reachable

private theorem enabled (control : Controls s m) (a : source.Step s) (copy : Bool) :
    Enabled net m (a.1, copy) := by
  intro p
  cases p with
  | inl b =>
    by_cases hb : b = a.1
    · subst b
      simp [net, control _, a.2]
    · simp [net, hb]
  | inr b => exact Nat.zero_le _

private theorem offered (control : Controls s m) (k : target.Step m) : k.1.1 ∈ s := by
  have h := k.2 (.inl k.1.1)
  by_contra absent
  simp [net, control _, absent] at h

private theorem advance_controls (control : Controls s m)
    (a : source.Step s) (k : target.Step m) (matched : a.1 = k.1.1) :
    Controls (source.target a) (target.target k) := by
  intro b
  change m (.inl b) - (if b = k.1.1 then 1 else 0) + 0 =
    if b ∈ s.erase a.1 then 1 else 0
  rw [control b, ← matched]
  by_cases hb : b = a.1
  · subst b
    simp [a.2]
  · simp [hb]

private theorem joint_iff (control : Controls s m) (k l : target.Step m) :
    JointlyEnabled net m k.1 l.1 ↔ k.1.1 ≠ l.1.1 := by
  constructor
  · intro joint same
    have h := joint (.inl k.1.1)
    simp [net, same, control _, offered control l] at h
  · intro different p
    cases p with
    | inl a =>
      by_cases hk : a = k.1.1
      · subst a
        simp [net, different, control _, offered control k]
      · by_cases hl : a = l.1.1
        · subst a
          simp [net, hk, control _, offered control l]
        · simp [net, hk, hl]
    | inr a => exact Nat.zero_le _

def certificate : Enabling source target sourceSuccessors targetSuccessors where
  Node s m := PLift (Controls s m)
  relate _ a k := a.1 = k.1.1
  left_total c a := ⟨⟨(a.1, false), enabled c.down a false⟩, rfl⟩
  right_total c k := ⟨⟨k.1.1, offered c.down k⟩, rfl⟩
  labels := by intro s m c a k h; exact h
  next c a k h := ⟨advance_controls c.down a k h⟩
  forward := by
    intro s m c a k ha p l hp r hr
    have different : l.1.1 ≠ k.1.1 := by
      rw [← hp, ← ha]
      exact hr.1
    have joint := (joint_iff c.down k l).mpr (Ne.symm different)
    refine ⟨⟨l.1, joint.after_left k.2⟩, ?_, ?_⟩
    · exact ⟨fun equal => different (congrArg Prod.fst equal), joint, rfl⟩
    · exact hr.2.trans hp
  backward := by
    intro s m c a k ha p l hp h hh
    have different : p.1 ≠ a.1 := by
      rw [hp, ha]
      exact Ne.symm ((joint_iff c.down k l).mp hh.2.1)
    refine ⟨⟨p.1, Finset.mem_erase.mpr ⟨different, p.2⟩⟩, ⟨different, rfl⟩, ?_⟩
    exact hp.trans (congrArg Prod.fst hh.2.2).symm

def initial : certificate.Node Finset.univ net.initial := ⟨by intro a; simp [net]⟩

theorem functional_provenance : certificate.FunctionalSource := by
  intro s m c a b k ha hb
  exact Subtype.ext (ha.trans hb.symm)

def action (a : Bool) : source.Step Finset.univ := ⟨a, Finset.mem_univ a⟩

def copy (a version : Bool) : target.Step net.initial :=
  ⟨(a, version), enabled initial.down (action a) version⟩

theorem every_copy_matches (a version : Bool) :
    certificate.relate initial (action a) (copy a version) := rfl

theorem copies_compete (a : Bool) :
    ¬∃ r, targetSuccessors.after (copy a false) (copy a true) r := by
  apply certificate.copies_conflict initial (every_copy_matches a false) (every_copy_matches a true)
  rintro ⟨r, different, _⟩
  exact different rfl

theorem cross_copies_survive (x y : Bool) :
    ∃ r, targetSuccessors.after (copy false x) (copy true y) r := by
  apply (certificate.survives_iff initial (every_copy_matches true y)
    (every_copy_matches false x)).mp
  exact ⟨⟨false, by decide⟩, by decide, rfl⟩

theorem copy_receipts_differ : target.target (copy false false) ≠ target.target (copy false true) := by
  intro equal
  have := congrArg (fun m => m (.inr (false, false))) equal
  change 1 = 0 at this
  exact Nat.noConfusion this

theorem distinct_markings_same_source :
    Nonempty (certificate.Node {true} (target.target (copy false false))) ∧
    Nonempty (certificate.Node {true} (target.target (copy false true))) := by
  constructor
  · exact ⟨certificate.next initial (action false) (copy false false) rfl⟩
  · exact ⟨certificate.next initial (action false) (copy false true) rfl⟩

#guard_msgs (drop info) in
#check_failure (action false : source.Step (source.target (action false)))

end MinervaOrder.PetriNet.EnablingExamples

/-- info: 'MinervaOrder.PetriNet.EnablingExamples.receipts_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.EnablingExamples.receipts_bounded

/-- info: 'MinervaOrder.PetriNet.EnablingExamples.certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.EnablingExamples.certificate

/-- info: 'MinervaOrder.PetriNet.EnablingExamples.functional_provenance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.EnablingExamples.functional_provenance

/-- info: 'MinervaOrder.PetriNet.EnablingExamples.every_copy_matches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.EnablingExamples.every_copy_matches

/-- info: 'MinervaOrder.PetriNet.EnablingExamples.copies_compete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.EnablingExamples.copies_compete

/-- info: 'MinervaOrder.PetriNet.EnablingExamples.cross_copies_survive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.EnablingExamples.cross_copies_survive

/-- info: 'MinervaOrder.PetriNet.EnablingExamples.copy_receipts_differ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.EnablingExamples.copy_receipts_differ

/-- info: 'MinervaOrder.PetriNet.EnablingExamples.distinct_markings_same_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.EnablingExamples.distinct_markings_same_source
