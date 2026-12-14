import MinervaOrder.SpineEnablingPaths
import MinervaOrder.PetriConcurrency

/-!
# Pending correspondence and simultaneous reservation

At a unit marking, pairwise reservation implies reservation of the whole
finite family. Every related implementation choice satisfies that premise;
neither injective labels nor a preferred copy are required.
-/

namespace MinervaOrder.PetriNet

open Spine Spine.OccurrenceSystem

variable {P K A S : Type*}

def labelledOccurrences (N : Net P K) (label : K → A) : OccurrenceSystem (P → ℕ) A where
  Step := Firing N
  target e := fire N _ e.1 e.2
  label e := label e.1

def labelledSuccessors (N : Net P K) (label : K → A) :
    (labelledOccurrences N label).Successors where
  after := (successors N).after

theorem stepEnabled_of_pairwise {N : Net P K} {m : P → ℕ} {w : List K}
    (unit : ∀ p, m p ≤ 1) (enabled : ∀ k ∈ w, Enabled N m k)
    (pairs : w.Pairwise (JointlyEnabled N m)) : StepEnabled N m w := by
  induction w with
  | nil => intro p; simp
  | cons k w ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp pairs
    have rest := ih (fun a ha => enabled a (List.mem_cons_of_mem k ha)) tail
    intro p
    simp only [List.map_cons, List.sum_cons]
    by_cases zero : N.pre p k = 0
    · simpa only [zero, Nat.zero_add] using rest p
    · have empty : (w.map (N.pre p)).sum = 0 := by
        apply List.sum_eq_zero
        intro demand hd
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
        have := head a ha p
        have := unit p
        omega
      simpa only [empty, Nat.add_zero] using enabled k (List.mem_cons_self) p

theorem related_stepEnabled {N : Net P K} {label : K → A}
    {T : OccurrenceSystem S A} {R : T.Successors}
    (C : Enabling T (labelledOccurrences N label) R (labelledSuccessors N label))
    {s m} (c : C.Node s m) (w : List (T.Step s × Firing N m))
    (unit : ∀ p, m p ≤ 1)
    (matched : ∀ pair ∈ w, C.relate c pair.1 pair.2)
    (independent : w.Pairwise (fun a b => ∃ r, R.after b.1 a.1 r)) :
    StepEnabled N m (w.map (fun pair => pair.2.1)) := by
  apply stepEnabled_of_pairwise unit
  · intro k hk
    obtain ⟨pair, _, rfl⟩ := List.mem_map.mp hk
    exact pair.2.2
  · apply List.pairwise_map.mpr
    apply independent.imp_of_mem
    intro a b ha hb survives
    obtain ⟨r, hr⟩ := (C.survives_iff c (matched a ha) (matched b hb)).mp survives
    exact hr.2.1

end MinervaOrder.PetriNet

/-- info: 'MinervaOrder.PetriNet.stepEnabled_of_pairwise' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.stepEnabled_of_pairwise

/-- info: 'MinervaOrder.PetriNet.related_stepEnabled' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.related_stepEnabled
