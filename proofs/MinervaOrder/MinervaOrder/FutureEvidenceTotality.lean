import MinervaOrder.FutureEvidenceContainment
import Mathlib.Data.Finset.Card

/-!
# Exact future-totality certificates

Totality quantifies over every witness at every future endpoint. The native
carrier is unchanged; no universal evidence value is assumed to exist.
-/

namespace MinervaOrder.FutureEvidence.Seeds.Totality

open CategoryTheory

universe u

variable {Atom : Type u} [DecidableEq Atom] {B : Finset Atom ⥤ Type u}
variable {root : Finset Atom}

def Holds (p : List (Seed B root)) (w : Containment.Rooted root) : Prop :=
  ∀ target (later : w.val ⊆ target) (b : B.obj target),
    b ∈ (denote p).app (homOfLE (w.property.trans later))

structure Certificate (p : List (Seed B root)) where
  basis : List (Containment.Rooted root)
  cover : ∀ w, Containment.Covers basis w.val ↔ Holds p w

abbrev Provider (B : Finset Atom ⥤ Type u) (root : Finset Atom) :=
  ∀ p : List (Seed B root), Certificate p

def births (p : List (Seed B root)) : List (Containment.Rooted root) :=
  p.map fun s => ⟨s.birth, s.after⟩

omit [DecidableEq Atom] in
theorem births_length (p : List (Seed B root)) : (births p).length = p.length := by
  simp [births]

omit [DecidableEq Atom] in
theorem births_realizes (single : ∀ w, Subsingleton (B.obj w))
    (inhabited : ∀ w, Nonempty (B.obj w)) (p : List (Seed B root))
    (w : Containment.Rooted root) : Containment.Covers (births p) w.val ↔ Holds p w := by
  constructor
  · rintro ⟨birth, member, below⟩ target later b
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp member
    exact (mem_denote p _ b).mpr ⟨s, hs, below.trans later,
      @Subsingleton.elim _ (single target) _ _⟩
  · intro total
    obtain ⟨b⟩ := inhabited w.val
    obtain ⟨s, hs, below, _⟩ := (mem_denote p _ b).mp
      (total w.val (Finset.Subset.refl _) b)
    exact ⟨⟨s.birth, s.after⟩, List.mem_map.mpr ⟨s, hs, rfl⟩, below⟩

omit [DecidableEq Atom] in
theorem impossible_of_infinite (infinite : ∀ w, Infinite (B.obj w))
    (p : List (Seed B root)) (w : Containment.Rooted root) : ¬ Holds p w := by
  letI := infinite w.val
  obtain ⟨b, missing⟩ := Infinite.exists_notMem_finset ((denote p).app (homOfLE w.property))
  exact fun total => missing (total w.val (Finset.Subset.refl _) b)

def of_singleton (single : ∀ w, Subsingleton (B.obj w))
    (inhabited : ∀ w, Nonempty (B.obj w)) : Provider B root := fun p =>
  ⟨births p, births_realizes single inhabited p⟩

def of_infinite (infinite : ∀ w, Infinite (B.obj w)) : Provider B root := fun p =>
  ⟨[], fun w => by simp [Containment.Covers, impossible_of_infinite infinite p w]⟩

theorem holds_atRoot (p : List (Seed B root)) (target : Containment.Rooted root)
    (w : Containment.Rooted target.val) :
    Holds (atRoot p target.val) w ↔ Holds p ⟨w.val, target.property.trans w.property⟩ := by
  simp only [Holds, atRoot_realizes p target.property]
  rfl

end MinervaOrder.FutureEvidence.Seeds.Totality

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Totality.births_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Totality.births_length

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Totality.births_realizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Totality.births_realizes

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Totality.impossible_of_infinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Totality.impossible_of_infinite

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Totality.holds_atRoot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Totality.holds_atRoot

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Totality.of_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Totality.of_singleton

/-- info: 'MinervaOrder.FutureEvidence.Seeds.Totality.of_infinite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Seeds.Totality.of_infinite
