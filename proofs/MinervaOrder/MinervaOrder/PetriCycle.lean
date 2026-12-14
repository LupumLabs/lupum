import MinervaOrder.PetriRealization

/-! A permit becomes active work, then an obligation, and returns only on discharge. -/

namespace MinervaOrder.PetriNet.Cycle

inductive Place | available | active | obligation
  deriving DecidableEq

def next : Place → Place
  | .available => .active
  | .active => .obligation
  | .obligation => .available

def marking (phase : Place) : Place → ℕ := fun p => if p = phase then 1 else 0

def net : Net Place Place where
  pre p a := if p = a then 1 else 0
  post p a := if p = next a then 1 else 0
  initial := marking .available

theorem enabled_iff (phase action : Place) :
    Enabled net (marking phase) action ↔ action = phase := by
  constructor
  · intro enabled
    have := enabled action
    by_contra h
    simp [net, marking, h] at this
  · rintro rfl
    intro p
    exact Nat.le_refl _

theorem fire_marking (phase : Place) (enabled : Enabled net (marking phase) phase) :
    fire net (marking phase) phase enabled = marking (next phase) := by
  funext p
  simp [fire, net, marking]

theorem run_marking {phase : Place} {w : List Place} {target : Place → ℕ}
    (run : Runs net (marking phase) w target) : ∃ phase', target = marking phase' := by
  generalize sourceEq : marking phase = source at run
  induction run generalizing phase with
  | nil => exact ⟨phase, sourceEq.symm⟩
  | @cons m w target action enabled tail ih =>
    subst m
    have eq := (enabled_iff phase action).mp enabled
    subst action
    exact ih (fire_marking phase enabled).symm

theorem reachable_marking {m : Place → ℕ} (reachable : Reachable net m) :
    ∃ phase, m = marking phase := by
  obtain ⟨w, run⟩ := reachable
  exact run_marking run

theorem marking_injective : Function.Injective marking := by
  intro p q eq
  have := congrFun eq p
  by_contra h
  simp [marking, h] at this

theorem bounded : Bounded net 1 := by
  intro m reachable p
  obtain ⟨phase, rfl⟩ := reachable_marking reachable
  simp only [marking]
  split <;> decide

end MinervaOrder.PetriNet.Cycle

/-- info: 'MinervaOrder.PetriNet.Cycle.enabled_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Cycle.enabled_iff

/-- info: 'MinervaOrder.PetriNet.Cycle.fire_marking' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Cycle.fire_marking

/-- info: 'MinervaOrder.PetriNet.Cycle.run_marking' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Cycle.run_marking

/-- info: 'MinervaOrder.PetriNet.Cycle.reachable_marking' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Cycle.reachable_marking

/-- info: 'MinervaOrder.PetriNet.Cycle.marking_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Cycle.marking_injective

/-- info: 'MinervaOrder.PetriNet.Cycle.bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Cycle.bounded
