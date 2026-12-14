import Lupum.Order.JoinPolicy
import VersionVector.LatticeLaws

/-!
# Finite observations of source-linked version-vector merges

Each fact supplies a canonical vector. A schedule calls the generated empty
constructor and merge roots. The decoder sees only its chosen station reads.
The fold is a Lean client of those roots, relative to their collection model.
-/

namespace Minerva.Verification.VersionVectorCapacity

open Aeneas Aeneas.Std Result VersionVector
open minerva.metis.version_vector Lupum.Order.JoinCapacity

abbrev Frame := minerva.metis.version_vector.VersionVector
abbrev Label := {v : Frame // Wire.EncoderWellFormed v}

variable {U C I : Type} (label : U → Label)

def run : List U → Result Frame
  | [] => version_vector_new_extraction_root
  | u :: rest => do
    let prior ← run rest
    lattice.version_vector_merge_extraction_root (label u).val prior

def readings (keys : C → Key) (frame : Frame) (c : C) : ℕ :=
  denoteNat frame.counters.entries (keys c)

def weights (keys : C → Key) (u : U) := readings keys (label u).val

variable [DecidableEq U]

theorem fold (keys : C → Key) (events : List U) :
    run label events ⦃ out => Wire.EncoderWellFormed out ∧
      readings keys out = events.toFinset.sup (weights label keys) ⦄ := by
  induction events with
  | nil =>
    apply WP.exists_imp_spec
    refine ⟨_,rfl,?_,?_⟩
    · exact (WP.spec_ok _).mp Wire.new_wellFormed
    · funext c
      rw [List.toFinset_nil, Finset.sup_empty]
      rfl
  | cons u rest ih =>
    rw [run]
    refine WP.spec_bind ih ?_
    rintro prior ⟨wf,e⟩
    obtain ⟨out,ok,h⟩ := WP.spec_imp_exists
      (Wire.merge_preserves_wellFormed _ _ (label u).property wf)
    have post := merge_pointwise_max (label u).val prior
    rw [ok, WP.spec_ok] at post
    refine WP.exists_imp_spec ⟨out,ok,h,?_⟩
    rw [List.toFinset_cons, Finset.sup_insert, ← e]
    exact funext fun c => post (keys c)

/-- Reordering or repeating events leaves even the canonical sparse rows unchanged. -/
theorem replay {xs ys : List U} (same : xs.toFinset = ys.toFinset) :
    run label xs = run label ys := by
  obtain ⟨x,hx,wx,ex⟩ := WP.spec_imp_exists (fold label id xs)
  obtain ⟨y,hy,wy,ey⟩ := WP.spec_imp_exists (fold label id ys)
  rw [hx,hy]
  rw [same] at ex
  exact congrArg ok (LatticeLaws.canonicalVector_eq_of_denote_eq x y wx wy
    (fun c => congrFun (ex.trans ey.symm) c))

/-- A finite projection of the actual generated read, including absent stations. -/
theorem get (keys : C → Key) (events : List U) (c : C) :
    run label events ⦃ out =>
      minerva.metis.version_vector.VersionVector.get out (keys c)
        ⦃ value => value.val = events.toFinset.sup (weights label keys) c ⦄ ⦄ := by
  refine WP.spec_mono (fold label keys events) ?_
  rintro out ⟨wf,e⟩
  rw [get_eq_pure, WP.spec_ok, ← denote_getValue _ wf.2]
  exact congrFun e c

variable (keys : C → Key) (accepted : Finset (C → ℕ))

/-- Acceptance is defined on successful returns and uses no hidden coordinates. -/
def Accepts (events : List U) : Prop :=
  run label events ⦃ out => readings keys out ∈ accepted ⦄

theorem accepts_iff (events : List U) :
    Accepts label keys accepted events ↔ events.toFinset.sup (weights label keys) ∈ accepted := by
  obtain ⟨v,h,_,e⟩ := WP.spec_imp_exists (fold label keys events)
  rw [Accepts,h,WP.spec_ok,e]

/-- Counts protected failures for any decoder over the declared stations.
No independence of the physical counters is assumed. -/
theorem capacity [Fintype C] [Fintype I] {p : Finset U → Prop} {w : ℕ}
    (failures : I → Finset U) (distinct : Function.Injective failures)
    (maximal : ∀ i, Maximal (fun s => ¬ p s) (failures i))
    (accept : ∀ events, p events.toFinset → Accepts label keys accepted events)
    (protect : ∀ i, ¬ Accepts label keys accepted (failures i).toList)
    (two : 2 ≤ Fintype.card I) (width : WidthAtMost accepted w) :
    2 * Fintype.card I ≤ Fintype.card C * (w + 1) := by
  refine policy_bound (weights label keys) failures distinct maximal ?_ ?_ two width
  · intro s win
    simpa using (accepts_iff label keys accepted s.toList).mp
      (accept s.toList (by simpa))
  · intro i hit
    exact protect i ((accepts_iff ..).mpr (by simpa))

end Minerva.Verification.VersionVectorCapacity

/-- info: 'Minerva.Verification.VersionVectorCapacity.Frame' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorCapacity.Frame

/-- info: 'Minerva.Verification.VersionVectorCapacity.Label' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorCapacity.Label

/-- info: 'Minerva.Verification.VersionVectorCapacity.run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorCapacity.run

/-- info: 'Minerva.Verification.VersionVectorCapacity.readings' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorCapacity.readings

/-- info: 'Minerva.Verification.VersionVectorCapacity.weights' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorCapacity.weights

/-- info: 'Minerva.Verification.VersionVectorCapacity.fold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorCapacity.fold

/-- info: 'Minerva.Verification.VersionVectorCapacity.replay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorCapacity.replay

/-- info: 'Minerva.Verification.VersionVectorCapacity.get' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorCapacity.get

/-- info: 'Minerva.Verification.VersionVectorCapacity.Accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorCapacity.Accepts

/-- info: 'Minerva.Verification.VersionVectorCapacity.accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorCapacity.accepts_iff

/-- info: 'Minerva.Verification.VersionVectorCapacity.capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.VersionVectorCapacity.capacity
