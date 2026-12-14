import Minerva.Integration.PetriBoundary

/-! Contextual replacement and the isolated-bisimilarity counterexample. -/

namespace Minerva.Integration.PetriBoundary.Examples

open MinervaOrder.PetriNet MinervaOrder.Spine

private def selfLoop {P : Type*} (row : P → ℕ) : Net P Unit where
  pre p _ := row p
  post p _ := row p
  initial := row

private theorem loop_fire {P : Type*} (row m : P → ℕ) (a : Unit)
    (enabled : Enabled (selfLoop row) m a) : fire (selfLoop row) m a enabled = m := by
  funext p
  have bound := enabled p
  change row p ≤ m p at bound
  change m p - row p + row p = m p
  omega

private theorem loop_simulation {P Q : Type*} (left : P → ℕ) (right : Q → ℕ)
    (m : P → ℕ) (n : Q → ℕ) (_hl : ∀ p, left p ≤ m p) (hr : ∀ q, right q ≤ n q) :
    Simulation (system (selfLoop left)) (system (selfLoop right))
      (fun p q => p = m ∧ q = n) := by
  rintro p q ⟨hp, hq⟩ a p' ⟨enabled, rfl⟩
  subst p
  subst q
  exact ⟨n, ⟨hr, (loop_fire right n a hr).symm⟩, loop_fire left m a enabled, rfl⟩

private def demand (n : ℕ) : Net (Unit ⊕ Empty) Unit :=
  selfLoop (Sum.elim (fun _ => n) Empty.elim)

private def isolated : Unit ⊕ Empty → ℕ := fun _ => 2

/-- Both components can repeat the same event forever at the isolated marking. -/
theorem isolated_bisimilar : Bisimilar (system (demand 1)) (system (demand 2))
    isolated isolated := by
  refine ⟨fun p q => p = isolated ∧ q = isolated, ?_, rfl, rfl⟩
  have one : ∀ p : Unit ⊕ Empty, Sum.elim (fun _ => 1) Empty.elim p ≤ isolated p := by
    intro p; cases p with | inl => simp [isolated] | inr e => exact e.elim
  have two : ∀ p : Unit ⊕ Empty, Sum.elim (fun _ => 2) Empty.elim p ≤ isolated p := by
    intro p; cases p with | inl => simp [isolated] | inr e => exact e.elim
  refine ⟨loop_simulation _ _ isolated isolated one two, ?_⟩
  intro q p related a q' step
  obtain ⟨p', next, eqs⟩ := loop_simulation _ _ isolated isolated two one
    ⟨related.2, related.1⟩ step
  exact ⟨p', next, eqs.2, eqs.1⟩

private def shared : Unit ⊕ (Empty ⊕ Empty) → ℕ := fun _ => 2

/-- One additional reserved token distinguishes the isolated-bisimilar loops. -/
theorem shared_context_distinguishes :
    ¬Bisimilar (system (plug shared (demand 1) (demand 1)))
      (system (plug shared (demand 2) (demand 1))) shared shared := by
  rintro ⟨rel, bisim, related⟩
  have enabled : Enabled (plug shared (demand 1) (demand 1)) shared () := by
    apply (plug_enabled_iff _ _ _ _ _).mpr
    exact ⟨fun _ => by simp [demand, selfLoop, shared], fun e => e.elim, fun e => e.elim⟩
  obtain ⟨_, ⟨impossible, _⟩, _⟩ := bisim.1 related ⟨enabled, rfl⟩
  have bound := impossible (.inl ())
  change 2 + 1 ≤ 2 at bound
  omega

private theorem interface_loop_simulation {B L R : Type*}
    (left : B ⊕ L → ℕ) (right : B ⊕ R → ℕ)
    (boundary : ∀ b, left (.inl b) = right (.inl b)) :
    Simulation (interface (selfLoop left)) (interface (selfLoop right))
      (fun p q => p = (fun l => left (.inr l)) ∧ q = (fun r => right (.inr r))) := by
  rintro p q ⟨rfl, rfl⟩ label p' ⟨rows, enabled, rfl⟩
  have offers : offer (selfLoop left) label.1 = offer (selfLoop right) label.1 := by
    simp only [offer, selfLoop]
    rw [funext boundary]
  have localFire : fire (privateNet (selfLoop left)) (fun l => left (.inr l))
      label.1 enabled = (fun l => left (.inr l)) := by
    funext l
    change left (.inr l) - left (.inr l) + left (.inr l) = left (.inr l)
    omega
  have admitted : Enabled (privateNet (selfLoop right)) (fun r => right (.inr r))
      label.1 := fun _ => Nat.le_refl _
  refine ⟨fun r => right (.inr r), ⟨rows.trans offers, admitted, ?_⟩, localFire, rfl⟩
  funext r
  change right (.inr r) = right (.inr r) - right (.inr r) + right (.inr r)
  omega

private def leftRow : Unit ⊕ Unit → ℕ := Sum.elim (fun _ => 1) (fun _ => 1)
private def rightRow : Unit ⊕ Bool → ℕ :=
  Sum.elim (fun _ => 1) (fun b => if b then 2 else 3)

/-- Replacement permits different private layouts, with any compatible net context. -/
theorem different_private_layouts_replace {C : Type*} (K : Net (Unit ⊕ C) Unit)
    (boundary : Unit → ℕ) (context : C → ℕ) :
    Bisimilar
      (system (plug (Sum.elim boundary (Sum.elim (fun _ : Unit => 1) context))
        (selfLoop leftRow) K))
      (system (plug (Sum.elim boundary (Sum.elim (fun b : Bool => if b then 2 else 3) context))
        (selfLoop rightRow) K))
      (Sum.elim boundary (Sum.elim (fun _ : Unit => 1) context))
      (Sum.elim boundary (Sum.elim (fun b : Bool => if b then 2 else 3) context)) := by
  have bisim : Bisimulation (interface (selfLoop leftRow)) (interface (selfLoop rightRow))
      (fun p q => p = (fun l => leftRow (.inr l)) ∧ q = (fun r => rightRow (.inr r))) := by
    refine ⟨interface_loop_simulation leftRow rightRow (fun _ => rfl), ?_⟩
    intro q p related a q' step
    obtain ⟨p', next, eqs⟩ := interface_loop_simulation rightRow leftRow (fun _ => rfl)
      ⟨related.2, related.1⟩ step
    exact ⟨p', next, eqs.2, eqs.1⟩
  exact plug_bisimilar bisim K ⟨fun _ => rfl, ⟨rfl, rfl⟩, fun _ => rfl⟩

end Minerva.Integration.PetriBoundary.Examples

/-- info: 'Minerva.Integration.PetriBoundary.Examples.isolated_bisimilar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriBoundary.Examples.isolated_bisimilar

/-- info: 'Minerva.Integration.PetriBoundary.Examples.shared_context_distinguishes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriBoundary.Examples.shared_context_distinguishes

/-- info: 'Minerva.Integration.PetriBoundary.Examples.different_private_layouts_replace' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriBoundary.Examples.different_private_layouts_replace
