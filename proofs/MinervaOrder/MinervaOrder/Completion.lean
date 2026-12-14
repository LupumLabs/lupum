import MinervaOrder.Barrier

/-!
# The completion contract

Least endpoints determine a closure independently of the algorithm finding them.
Selection from fair least closure is noncomputable mathematics, not an endpoint
algorithm or an execution certificate.
-/

namespace MinervaOrder.FairClosure

variable {ι κ α : Type*} [PartialOrder α] {U : ι → α → α} {V : κ → α → α}

/-- The chosen result is the least common fixed point above each seed. -/
structure Completion (U : ι → α → α) where
  endpoint : α → α
  least : ∀ a, LeastCommonFixed U a (endpoint a)

noncomputable def Completion.ofLeastClosure (h : ∀ a, LeastClosure U a) : Completion U where
  endpoint a := (h a).choose
  least a := (h a).choose_spec.1

theorem Completion.inflationary (C : Completion U) (a : α) : a ≤ C.endpoint a :=
  (C.least a).2.1

theorem Completion.commonFixed (C : Completion U) (a : α) : CommonFixed U (C.endpoint a) :=
  (C.least a).1

theorem Completion.monotone (C : Completion U) : Monotone C.endpoint :=
  fun a b hab => (C.least a).2.2 _ (hab.trans (C.inflationary b)) (C.commonFixed b)

theorem Completion.fixed_iff (C : Completion U) (z : α) :
    C.endpoint z = z ↔ CommonFixed U z := by
  constructor
  · intro hz
    rw [← hz]
    exact C.commonFixed z
  · intro hz
    exact le_antisymm ((C.least z).2.2 z le_rfl hz) (C.inflationary z)

theorem Completion.idempotent (C : Completion U) (a : α) :
    C.endpoint (C.endpoint a) = C.endpoint a :=
  (C.fixed_iff _).mpr (C.commonFixed a)

/-- Each actual action stays in the seed's completion class. -/
theorem Completion.action_invariant (C : Completion U) (hb : Barrier U)
    (hinfl : ∀ i x, x ≤ U i x) (i : ι) (s : α) :
    C.endpoint (U i s) = C.endpoint s := by
  apply le_antisymm _ (C.monotone (hinfl i s))
  have hle := C.monotone (hb s (C.endpoint s) (C.inflationary s) (C.commonFixed s) i)
  rwa [C.idempotent] at hle

theorem Completion.word_invariant (C : Completion U) (hb : Barrier U)
    (hinfl : ∀ i x, x ≤ U i x) (w : List ι) (s : α) :
    C.endpoint (stepWord U w s) = C.endpoint s := by
  induction w generalizing s with
  | nil => rfl
  | cons i w ih => rw [stepWord_cons, ih, C.action_invariant hb hinfl]

/-- Only the fixed-point set determines least endpoints, not trajectories or guards. -/
theorem Completion.eq_of_commonFixed_iff (C : Completion U) (D : Completion V)
    (hfixed : ∀ z, CommonFixed U z ↔ CommonFixed V z) : C.endpoint = D.endpoint := by
  funext a
  exact le_antisymm
    ((C.least a).2.2 _ (D.inflationary a) ((hfixed _).mpr (D.commonFixed a)))
    ((D.least a).2.2 _ (C.inflationary a) ((hfixed _).mp (C.commonFixed a)))

end MinervaOrder.FairClosure

/-- info: 'MinervaOrder.FairClosure.Completion.inflationary' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.Completion.inflationary

/-- info: 'MinervaOrder.FairClosure.Completion.commonFixed' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.Completion.commonFixed

/-- info: 'MinervaOrder.FairClosure.Completion.monotone' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.Completion.monotone

/-- info: 'MinervaOrder.FairClosure.Completion.fixed_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.Completion.fixed_iff

/-- info: 'MinervaOrder.FairClosure.Completion.idempotent' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.Completion.idempotent

/-- info: 'MinervaOrder.FairClosure.Completion.action_invariant' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.Completion.action_invariant

/-- info: 'MinervaOrder.FairClosure.Completion.word_invariant' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.Completion.word_invariant

/-- info: 'MinervaOrder.FairClosure.Completion.eq_of_commonFixed_iff' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FairClosure.Completion.eq_of_commonFixed_iff
