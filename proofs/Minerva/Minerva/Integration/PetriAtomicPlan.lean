import Minerva.Integration.PetriAtomicGather
import Mathlib.Data.List.Nodup
import Mathlib.Logic.Equiv.Basic

/-!
# Participant plans from finite layouts

Layout order determines the leader and follower enumeration. Expansion emits
one occurrence per unit of input weight. This is a mathematical witness, not a
runtime allocation strategy or a complexity result for machine-word rows.
-/

namespace Minerva.Integration.PetriAtomicGather

open MinervaOrder.PetriNet

variable {P A : Type*} [DecidableEq P]

private theorem count_expansion (places : List P) (weight : P → ℕ)
    (unique : places.Nodup) (p : P) :
    (places.flatMap (fun q => List.replicate (weight q) q)).count p =
      if p ∈ places then weight p else 0 := by
  induction places with
  | nil => simp
  | cons q rest ih =>
    obtain ⟨absent, restUnique⟩ := List.nodup_cons.mp unique
    by_cases equal : q = p
    · subst q
      simp [ih restUnique, absent]
    · simp [List.count_replicate, ih restUnique, equal, Ne.symm equal]

def participants {width : ℕ} (layout : Fin width ≃ P) (N : Net P A) (a : A) : List P :=
  ((List.finRange width).map layout).flatMap (fun p => List.replicate (N.pre p a) p)

theorem participants_count {width : ℕ} (layout : Fin width ≃ P)
    (N : Net P A) (a : A) (p : P) :
    (participants layout N a).count p = N.pre p a := by
  have unique := List.Nodup.map layout.injective (List.nodup_finRange width)
  have member : p ∈ (List.finRange width).map layout := by
    exact List.mem_map.mpr ⟨layout.symm p, List.mem_finRange _, layout.apply_symm_apply p⟩
  simpa only [participants, member, if_true] using
    count_expansion ((List.finRange width).map layout) (fun p => N.pre p a) unique p

omit [DecidableEq P] in
theorem participants_length {width : ℕ} (layout : Fin width ≃ P)
    (N : Net P A) (a : A) :
    (participants layout N a).length =
      ((List.finRange width).map (fun i => N.pre (layout i) a)).sum := by
  simp [participants, List.length_flatMap, List.map_map, Function.comp_def]

theorem participants_eq_nil_iff {width : ℕ} (layout : Fin width ≃ P)
    (N : Net P A) (a : A) : participants layout N a = [] ↔ ∀ p, N.pre p a = 0 := by
  constructor
  · intro empty p
    have count := participants_count layout N a p
    simpa [empty] using count.symm
  · intro zero
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro p
    apply List.count_eq_zero.mp
    rw [participants_count, zero]

def Plan.compile {width : ℕ} (layout : Fin width ≃ P) (N : Net P A) (a : A) :
    Option (Plan N a) :=
  match equation : participants layout N a with
  | [] => none
  | leader :: followers => some {
      leader, followers
      demand p := by rw [← equation]; exact participants_count layout N a p }

theorem Plan.compile_eq_none_iff {width : ℕ} (layout : Fin width ≃ P)
    (N : Net P A) (a : A) : Plan.compile layout N a = none ↔ ∀ p, N.pre p a = 0 := by
  rw [← participants_eq_nil_iff layout N a]
  unfold Plan.compile
  split <;> simp_all

theorem Plan.compile_participants {width : ℕ} {layout : Fin width ≃ P}
    {N : Net P A} {a : A} {plan : Plan N a}
    (compiled : Plan.compile layout N a = some plan) :
    plan.leader :: plan.followers = participants layout N a := by
  unfold Plan.compile at compiled
  split at compiled
  next empty => contradiction
  next leader followers equation =>
    cases Option.some.inj compiled
    exact equation.symm

theorem Plan.compile_exists_iff {width : ℕ} (layout : Fin width ≃ P)
    (N : Net P A) (a : A) :
    (∃ plan, Plan.compile layout N a = some plan) ↔ ∃ p, 0 < N.pre p a := by
  have none := Plan.compile_eq_none_iff layout N a
  cases compiled : Plan.compile layout N a with
  | none =>
    have zero := none.mp compiled
    simp [zero]
  | some plan =>
    constructor
    · intro _
      refine ⟨plan.leader, ?_⟩
      rw [← plan.demand]
      simp
    · intro _
      exact ⟨plan, rfl⟩

def Plan.ofLayout {width : ℕ} (layout : Fin width ≃ P) (N : Net P A) (a : A)
    (nonempty : ∃ p, 0 < N.pre p a) : Plan N a :=
  (Plan.compile layout N a).get
    (Option.isSome_iff_exists.mpr ((Plan.compile_exists_iff layout N a).mpr nonempty))

theorem Plan.compile_ofLayout {width : ℕ} (layout : Fin width ≃ P)
    (N : Net P A) (a : A) (nonempty : ∃ p, 0 < N.pre p a) :
    Plan.compile layout N a = some (Plan.ofLayout layout N a nonempty) :=
  Option.eq_some_of_isSome _

theorem Plan.ofLayout_participants {width : ℕ} (layout : Fin width ≃ P)
    (N : Net P A) (a : A) (nonempty : ∃ p, 0 < N.pre p a) :
    let plan := Plan.ofLayout layout N a nonempty
    plan.leader :: plan.followers = participants layout N a :=
  Plan.compile_participants (Plan.compile_ofLayout layout N a nonempty)

theorem participants_perm {leftWidth rightWidth : ℕ}
    (left : Fin leftWidth ≃ P) (right : Fin rightWidth ≃ P) (N : Net P A) (a : A) :
    (participants left N a).Perm (participants right N a) := by
  apply List.perm_iff_count.mpr
  intro p
  rw [participants_count, participants_count]

end Minerva.Integration.PetriAtomicGather

/-- info: 'Minerva.Integration.PetriAtomicGather.participants_count' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAtomicGather.participants_count

/-- info: 'Minerva.Integration.PetriAtomicGather.participants_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAtomicGather.participants_length

/-- info: 'Minerva.Integration.PetriAtomicGather.participants_eq_nil_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAtomicGather.participants_eq_nil_iff

/-- info: 'Minerva.Integration.PetriAtomicGather.Plan.compile_eq_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAtomicGather.Plan.compile_eq_none_iff

/-- info: 'Minerva.Integration.PetriAtomicGather.Plan.compile_participants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAtomicGather.Plan.compile_participants

/-- info: 'Minerva.Integration.PetriAtomicGather.Plan.compile_exists_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAtomicGather.Plan.compile_exists_iff

/-- info: 'Minerva.Integration.PetriAtomicGather.Plan.compile_ofLayout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAtomicGather.Plan.compile_ofLayout

/-- info: 'Minerva.Integration.PetriAtomicGather.Plan.ofLayout_participants' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAtomicGather.Plan.ofLayout_participants

/-- info: 'Minerva.Integration.PetriAtomicGather.participants_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriAtomicGather.participants_perm
