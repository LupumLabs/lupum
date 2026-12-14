import Minerva.Petri.Synchronization
import MinervaOrder.PetriSacrum

/-!
# Replacement under shared token reservation

An interface exposes an event and its complete boundary demand and production.
Its states are private markings; boundary availability is supplied by a context.
Interface bisimulation therefore compares the reservations a context must meet,
not only the firings visible at one isolated marking. The context may have its
own private places. All nets use the existing carrier and additive composition.
This is strong token-event equivalence, without physical guards or cost hiding.
-/

namespace Minerva.Integration.PetriBoundary

open MinervaOrder.PetriNet MinervaOrder.Spine Minerva.Petri

variable {B L R C A : Type*}

/-- The same net restricted to its private coordinates. -/
def privateNet (N : Net (B ⊕ L) A) : Net L A where
  pre p a := N.pre (.inr p) a
  post p a := N.post (.inr p) a
  initial p := N.initial (.inr p)

/-- A resource offer carries the full rows, including self-loop reservations. -/
def offer (N : Net (B ⊕ L) A) (a : A) : A × (B → ℕ) × (B → ℕ) :=
  (a, fun b => N.pre (.inl b) a, fun b => N.post (.inl b) a)

def interface (N : Net (B ⊕ L) A) : LTS (L → ℕ) (A × (B → ℕ) × (B → ℕ)) where
  step p label q := label = offer N label.1 ∧ (system (privateNet N)).step p label.1 q

/-- Both private regions remain disjoint; the boundary rows add. -/
def plug (initial : B ⊕ (L ⊕ C) → ℕ) (N : Net (B ⊕ L) A)
    (K : Net (B ⊕ C) A) : Net (B ⊕ (L ⊕ C)) A :=
  synchronize initial
    { pre := fun p a => Sum.elim (fun b => N.pre (.inl b) a)
        (Sum.elim (fun l => N.pre (.inr l) a) (fun _ => 0)) p
      post := fun p a => Sum.elim (fun b => N.post (.inl b) a)
        (Sum.elim (fun l => N.post (.inr l) a) (fun _ => 0)) p
      initial := initial }
    { pre := fun p a => Sum.elim (fun b => K.pre (.inl b) a)
        (Sum.elim (fun _ => 0) (fun c => K.pre (.inr c) a)) p
      post := fun p a => Sum.elim (fun b => K.post (.inl b) a)
        (Sum.elim (fun _ => 0) (fun c => K.post (.inr c) a)) p
      initial := initial }

/-- Compare private states while retaining identical boundary and context state. -/
def Related (rel : (L → ℕ) → (R → ℕ) → Prop)
    (m : B ⊕ (L ⊕ C) → ℕ) (n : B ⊕ (R ⊕ C) → ℕ) : Prop :=
  (∀ b, m (.inl b) = n (.inl b)) ∧
  rel (fun l => m (.inr (.inl l))) (fun r => n (.inr (.inl r))) ∧
  ∀ c, m (.inr (.inr c)) = n (.inr (.inr c))

/-- Every chosen observation of the boundary and context marking agrees. -/
theorem related_observations_eq {O : Type*} {rel : (L → ℕ) → (R → ℕ) → Prop}
    {m : B ⊕ (L ⊕ C) → ℕ} {n : B ⊕ (R ⊕ C) → ℕ}
    (related : Related rel m n) (observe : (B → ℕ) → (C → ℕ) → O) :
    observe (fun b => m (.inl b)) (fun c => m (.inr (.inr c))) =
      observe (fun b => n (.inl b)) (fun c => n (.inr (.inr c))) := by
  rw [funext related.1, funext related.2.2]

theorem plug_enabled_iff (initial m : B ⊕ (L ⊕ C) → ℕ)
    (N : Net (B ⊕ L) A) (K : Net (B ⊕ C) A) (a : A) :
    Enabled (plug initial N K) m a ↔
      (∀ b, N.pre (.inl b) a + K.pre (.inl b) a ≤ m (.inl b)) ∧
      Enabled (privateNet N) (fun l => m (.inr (.inl l))) a ∧
      Enabled (privateNet K) (fun c => m (.inr (.inr c))) a := by
  simp only [Enabled, plug, synchronize, privateNet, Sum.forall, Sum.elim_inl,
    Sum.elim_inr, Nat.add_zero, Nat.zero_add]

theorem plug_simulation {N : Net (B ⊕ L) A} {M : Net (B ⊕ R) A}
    {rel : (L → ℕ) → (R → ℕ) → Prop}
    (sim : Simulation (interface N) (interface M) rel)
    (K : Net (B ⊕ C) A) (leftInitial : B ⊕ (L ⊕ C) → ℕ)
    (rightInitial : B ⊕ (R ⊕ C) → ℕ) :
    Simulation (system (plug leftInitial N K)) (system (plug rightInitial M K))
      (Related rel) := by
  intro m n related a m' step
  obtain ⟨enabled, rfl⟩ := step
  obtain ⟨boundary, localEnabled, contextEnabled⟩ :=
    (plug_enabled_iff leftInitial m N K a).mp enabled
  have localStep : (interface N).step (fun l => m (.inr (.inl l))) (offer N a)
      (fire (privateNet N) (fun l => m (.inr (.inl l))) a localEnabled) :=
    ⟨rfl, localEnabled, rfl⟩
  obtain ⟨q, ⟨rows, nextEnabled, nextEq⟩, nextRel⟩ := sim related.2.1 localStep
  have pre : ∀ b, N.pre (.inl b) a = M.pre (.inl b) a :=
    fun b => congrFun (congrArg (fun x => x.2.1) rows) b
  have post : ∀ b, N.post (.inl b) a = M.post (.inl b) a :=
    fun b => congrFun (congrArg (fun x => x.2.2) rows) b
  have admitted : Enabled (plug rightInitial M K) n a := by
    apply (plug_enabled_iff rightInitial n M K a).mpr
    refine ⟨?_, nextEnabled, ?_⟩
    · intro b
      rw [← pre b, ← related.1 b]
      exact boundary b
    · intro c
      change K.pre (.inr c) a ≤ n (.inr (.inr c))
      rw [← related.2.2 c]
      exact contextEnabled c
  refine ⟨fire (plug rightInitial M K) n a admitted, ⟨admitted, rfl⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · intro b
    simp only [fire, plug, synchronize, Sum.elim_inl]
    rw [pre b, post b, related.1 b]
  · subst q
    change rel (fun l => m (.inr (.inl l)) - N.pre (.inr l) a + N.post (.inr l) a)
      (fun r => n (.inr (.inl r)) - M.pre (.inr r) a + M.post (.inr r) a) at nextRel
    simpa only [fire, plug, synchronize, privateNet, offer, Sum.elim_inr,
      Sum.elim_inl, Nat.add_zero] using nextRel
  · intro c
    simp only [fire, plug, synchronize, Sum.elim_inr, Nat.zero_add]
    rw [related.2.2 c]

theorem plug_bisimulation {N : Net (B ⊕ L) A} {M : Net (B ⊕ R) A}
    {rel : (L → ℕ) → (R → ℕ) → Prop}
    (bisim : Bisimulation (interface N) (interface M) rel)
    (K : Net (B ⊕ C) A) (leftInitial : B ⊕ (L ⊕ C) → ℕ)
    (rightInitial : B ⊕ (R ⊕ C) → ℕ) :
    Bisimulation (system (plug leftInitial N K)) (system (plug rightInitial M K))
      (Related rel) := by
  refine ⟨plug_simulation bisim.1 K leftInitial rightInitial, ?_⟩
  intro n m related a n' step
  have reversed : Related (flip rel) n m :=
    ⟨fun b => (related.1 b).symm, related.2.1, fun c => (related.2.2 c).symm⟩
  obtain ⟨m', matchStep, next⟩ :=
    plug_simulation bisim.2 K rightInitial leftInitial reversed step
  exact ⟨m', matchStep, fun b => (next.1 b).symm, next.2.1,
    fun c => (next.2.2 c).symm⟩

theorem plug_bisimilar {N : Net (B ⊕ L) A} {M : Net (B ⊕ R) A}
    {rel : (L → ℕ) → (R → ℕ) → Prop}
    (bisim : Bisimulation (interface N) (interface M) rel)
    (K : Net (B ⊕ C) A) {leftInitial : B ⊕ (L ⊕ C) → ℕ}
    {rightInitial : B ⊕ (R ⊕ C) → ℕ}
    (initials : Related rel leftInitial rightInitial) :
    Bisimilar (system (plug leftInitial N K)) (system (plug rightInitial M K))
      leftInitial rightInitial :=
  ⟨Related rel, plug_bisimulation bisim K leftInitial rightInitial, initials⟩

end Minerva.Integration.PetriBoundary

/-- info: 'Minerva.Integration.PetriBoundary.related_observations_eq' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriBoundary.related_observations_eq

/-- info: 'Minerva.Integration.PetriBoundary.plug_enabled_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriBoundary.plug_enabled_iff

/-- info: 'Minerva.Integration.PetriBoundary.plug_simulation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriBoundary.plug_simulation

/-- info: 'Minerva.Integration.PetriBoundary.plug_bisimulation' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriBoundary.plug_bisimulation

/-- info: 'Minerva.Integration.PetriBoundary.plug_bisimilar' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Integration.PetriBoundary.plug_bisimilar
