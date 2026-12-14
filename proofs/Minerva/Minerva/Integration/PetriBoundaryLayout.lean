import Minerva.Integration.PetriBoundary
import Minerva.Petri.Alignment
import Minerva.Petri.FiniteComposition

/-!
# Compiled coordinates for a shared-resource boundary

A bijective layout covers the global places exactly. The two component maps
overlap precisely at the shared boundary and separate both private regions.
Existing row alignment and finite synchronization then implement `plug` in
those coordinates. Coordinate bisimulation retains every marking entry; it is
not an abstraction that forgets unused places or resource demand.
-/

namespace Minerva.Integration.PetriBoundary

open MinervaOrder.PetriNet MinervaOrder.Spine Minerva.Petri

variable {B L R C G H A : Type*}

def leftSlot : (B ⊕ L) ↪ B ⊕ (L ⊕ C) where
  toFun := Sum.elim Sum.inl (fun l => .inr (.inl l))
  inj' := by intro p q h; cases p <;> cases q <;> simp_all

def rightSlot : (B ⊕ C) ↪ B ⊕ (L ⊕ C) where
  toFun := Sum.elim Sum.inl (fun c => .inr (.inr c))
  inj' := by intro p q h; cases p <;> cases q <;> simp_all

def leftPlace (layout : B ⊕ (L ⊕ C) ≃ G) : (B ⊕ L) ↪ G :=
  leftSlot.trans layout.toEmbedding

def rightPlace (layout : B ⊕ (L ⊕ C) ≃ G) : (B ⊕ C) ↪ G :=
  rightSlot.trans layout.toEmbedding

theorem places_overlap_iff (layout : B ⊕ (L ⊕ C) ≃ G) (p : B ⊕ L) (q : B ⊕ C) :
    leftPlace layout p = rightPlace layout q ↔ ∃ b, p = .inl b ∧ q = .inl b := by
  change layout (leftSlot p) = layout (rightSlot q) ↔ _
  rw [layout.injective.eq_iff]
  cases p <;> cases q <;> simp [leftSlot, rightSlot, eq_comm]

section Finite

variable [Fintype B] [Fintype L] [Fintype C] [DecidableEq G]

omit [Fintype C] in
theorem left_extend (layout : B ⊕ (L ⊕ C) ≃ G) (row : B ⊕ L → ℕ)
    (p : B ⊕ (L ⊕ C)) :
    extendRow (leftPlace layout) row (layout p) =
      Sum.elim (fun b => row (.inl b))
        (Sum.elim (fun l => row (.inr l)) (fun _ => 0)) p := by
  rcases p with b | (l | c)
  · exact extendRow_at (leftPlace layout) row (.inl b)
  · exact extendRow_at (leftPlace layout) row (.inr l)
  · apply extendRow_outside
    intro q equal
    have h := layout.injective equal
    cases q <;> simp [leftSlot] at h

omit [Fintype L] in
theorem right_extend (layout : B ⊕ (L ⊕ C) ≃ G) (row : B ⊕ C → ℕ)
    (p : B ⊕ (L ⊕ C)) :
    extendRow (rightPlace layout) row (layout p) =
      Sum.elim (fun b => row (.inl b))
        (Sum.elim (fun _ => 0) (fun c => row (.inr c))) p := by
  rcases p with b | (l | c)
  · exact extendRow_at (rightPlace layout) row (.inl b)
  · apply extendRow_outside
    intro q equal
    have h := layout.injective equal
    cases q <;> simp [rightSlot] at h
  · exact extendRow_at (rightPlace layout) row (.inr c)

/-- The same finite alignment and accumulation used by the source-call trace. -/
def assembled (layout : B ⊕ (L ⊕ C) ≃ G) (initial : G → ℕ)
    (N : Net (B ⊕ L) A) (K : Net (B ⊕ C) A) : Net G A :=
  synchronizeAll initial
    [align (fun _ => 0) (leftPlace layout) (fun a => some a) N,
     align (fun _ => 0) (rightPlace layout) (fun a => some a) K]

theorem assembled_rows (layout : B ⊕ (L ⊕ C) ≃ G) (initial : G → ℕ)
    (N : Net (B ⊕ L) A) (K : Net (B ⊕ C) A) (p : B ⊕ (L ⊕ C)) (a : A) :
    (assembled layout initial N K).pre (layout p) a =
        (plug (initial ∘ layout) N K).pre p a ∧
      (assembled layout initial N K).post (layout p) a =
        (plug (initial ∘ layout) N K).post p a := by
  simp only [assembled, synchronizeAll, synchronize, align, Option.elim_some,
    Nat.add_zero, left_extend, right_extend, plug, and_self]

end Finite

/-- Equal arc rows along a bijection preserve all steps and all marking entries. -/
theorem coordinate_bisimulation {P Q : Type*} (layout : P ≃ Q)
    (N : Net P A) (M : Net Q A)
    (pre : ∀ p a, M.pre (layout p) a = N.pre p a)
    (post : ∀ p a, M.post (layout p) a = N.post p a) :
    Bisimulation (system N) (system M) (fun m n => ∀ p, m p = n (layout p)) := by
  constructor
  · intro m n related a m' step
    obtain ⟨enabled, rfl⟩ := step
    have admitted : Enabled M n a := by
      intro q
      obtain ⟨p, rfl⟩ := layout.surjective q
      rw [pre, ← related]
      exact enabled p
    refine ⟨fire M n a admitted, ⟨admitted, rfl⟩, ?_⟩
    intro p
    simp only [fire, pre, post, related]
  · intro n m related a n' step
    change (∀ p, m p = n (layout p)) at related
    obtain ⟨enabled, rfl⟩ := step
    have admitted : Enabled N m a := by
      intro p
      rw [related, ← pre]
      exact enabled (layout p)
    refine ⟨fire N m a admitted, ⟨admitted, rfl⟩, ?_⟩
    intro p
    simp only [fire, pre, post, related]

theorem assembled_bisimilar [Fintype B] [Fintype L] [Fintype C] [DecidableEq G]
    (layout : B ⊕ (L ⊕ C) ≃ G) (initial : G → ℕ)
    (N : Net (B ⊕ L) A) (K : Net (B ⊕ C) A) :
    Bisimilar (system (plug (initial ∘ layout) N K))
      (system (assembled layout initial N K)) (initial ∘ layout) initial :=
  ⟨_, coordinate_bisimulation layout _ _
    (fun p a => (assembled_rows layout initial N K p a).1)
    (fun p a => (assembled_rows layout initial N K p a).2), fun _ => rfl⟩

/-- Replacement survives independently chosen dense layouts and private sizes. -/
theorem assembled_replacement [Fintype B] [Fintype L] [Fintype R] [Fintype C]
    [DecidableEq G] [DecidableEq H]
    {N : Net (B ⊕ L) A} {M : Net (B ⊕ R) A} {rel : (L → ℕ) → (R → ℕ) → Prop}
    (bisim : Bisimulation (interface N) (interface M) rel) (K : Net (B ⊕ C) A)
    (leftLayout : B ⊕ (L ⊕ C) ≃ G) (rightLayout : B ⊕ (R ⊕ C) ≃ H)
    (leftInitial : G → ℕ) (rightInitial : H → ℕ)
    (initials : Related rel (leftInitial ∘ leftLayout) (rightInitial ∘ rightLayout)) :
    Bisimilar (system (assembled leftLayout leftInitial N K))
      (system (assembled rightLayout rightInitial M K)) leftInitial rightInitial :=
  (assembled_bisimilar leftLayout leftInitial N K).symm.trans
    ((plug_bisimilar bisim K initials).trans
      (assembled_bisimilar rightLayout rightInitial M K))

end Minerva.Integration.PetriBoundary

/-- info: 'Minerva.Integration.PetriBoundary.places_overlap_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriBoundary.places_overlap_iff

/-- info: 'Minerva.Integration.PetriBoundary.left_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriBoundary.left_extend

/-- info: 'Minerva.Integration.PetriBoundary.right_extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriBoundary.right_extend

/-- info: 'Minerva.Integration.PetriBoundary.assembled_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriBoundary.assembled_rows

/-- info: 'Minerva.Integration.PetriBoundary.coordinate_bisimulation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriBoundary.coordinate_bisimulation

/-- info: 'Minerva.Integration.PetriBoundary.assembled_bisimilar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriBoundary.assembled_bisimilar

/-- info: 'Minerva.Integration.PetriBoundary.assembled_replacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriBoundary.assembled_replacement
