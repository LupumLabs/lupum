import MinervaOrder.PetriCover
import MinervaOrder.PetriSteps
import Mathlib.Tactic.DeriveFintype

/-!
# Three views of one join permit

The two workers advance independently. Their join shares one permit and one
completion coordinate with a third view. Local tables are specified separately;
the cover certificate checks complete rows, including foreign events.
-/

namespace MinervaOrder.PetriNet.Samples.Join

inductive Place | leftIdle | leftReady | rightIdle | rightReady | permit | done
  deriving DecidableEq, Fintype

inductive Action | left | right | join
  deriving DecidableEq, Fintype

inductive Side | left | right
  deriving DecidableEq, Fintype

def Side.action : Side → Action
  | .left => .left
  | .right => .right

def net : Net Place Action where
  pre
    | .leftIdle, .left | .rightIdle, .right => 1
    | .leftReady, .join | .rightReady, .join | .permit, .join => 1
    | _, _ => 0
  post
    | .leftReady, .left | .rightReady, .right | .done, .join => 1
    | _, _ => 0
  initial
    | .leftIdle | .rightIdle | .permit => 1
    | _ => 0

inductive WorkerPlace | idle | ready | permit | done
  deriving DecidableEq, Fintype

inductive SharedPlace | permit | done
  deriving DecidableEq, Fintype

inductive Component | left | right | shared
  deriving DecidableEq, Fintype

def Places : Component → Type
  | .left | .right => WorkerPlace
  | .shared => SharedPlace

def worker (side : Side) : Net WorkerPlace Action where
  pre p a := if a = side.action then (if p = .idle then 1 else 0)
    else if a = .join then (if p = .ready ∨ p = .permit then 1 else 0) else 0
  post p a := if a = side.action then (if p = .ready then 1 else 0)
    else if a = .join then (if p = .done then 1 else 0) else 0
  initial
    | .idle | .permit => 1
    | _ => 0

def shared : Net SharedPlace Action where
  pre p a := if p = .permit ∧ a = .join then 1 else 0
  post p a := if p = .done ∧ a = .join then 1 else 0
  initial
    | .permit => 1
    | .done => 0

def components : (i : Component) → Net (Places i) Action
  | .left => worker .left
  | .right => worker .right
  | .shared => shared

def leftPlace : WorkerPlace → Place
  | .idle => .leftIdle
  | .ready => .leftReady
  | .permit => .permit
  | .done => .done

def rightPlace : WorkerPlace → Place
  | .idle => .rightIdle
  | .ready => .rightReady
  | .permit => .permit
  | .done => .done

def sharedPlace : SharedPlace → Place
  | .permit => .permit
  | .done => .done

def view : (i : Component) → PlaceView net (components i)
  | .left => ⟨⟨leftPlace, by
      intro p q h; cases p <;> cases q <;> simp_all [leftPlace]⟩, by intro p a; cases p <;> cases a <;> decide,
      by intro p a; cases p <;> cases a <;> decide⟩
  | .right => ⟨⟨rightPlace, by
      intro p q h; cases p <;> cases q <;> simp_all [rightPlace]⟩, by intro p a; cases p <;> cases a <;> decide,
      by intro p a; cases p <;> cases a <;> decide⟩
  | .shared => ⟨⟨sharedPlace, by
      intro p q h; cases p <;> cases q <;> simp_all [sharedPlace]⟩, by intro p a; cases p <;> cases a <;> decide,
      by intro p a; cases p <;> cases a <;> decide⟩

def cover : Cover net components where
  view := view
  covered p := by
    cases p with
    | leftIdle => exact ⟨.left, .idle, rfl⟩
    | leftReady => exact ⟨.left, .ready, rfl⟩
    | rightIdle => exact ⟨.right, .idle, rfl⟩
    | rightReady => exact ⟨.right, .ready, rfl⟩
    | permit => exact ⟨.shared, .permit, rfl⟩
    | done => exact ⟨.shared, .done, rfl⟩

theorem initial_agreement (i : Component) :
    (view i).marking net.initial = (components i).initial := by
  cases i <;> funext p <;> cases p <;> rfl

theorem runs_iff (m n : Place → ℕ) (w : List Action) :
    Runs net m w n ↔ ∀ i, Runs (components i) ((view i).marking m) w
      ((view i).marking n) := cover.runs_iff m n w

theorem independent : JointlyEnabled net net.initial .left .right := by
  intro p
  cases p <;> decide

def ready : Place → ℕ
  | .leftReady | .rightReady | .permit => 1
  | _ => 0

def finished : Place → ℕ
  | .done => 1
  | _ => 0

theorem prepare_left_right : Runs net net.initial [.left, .right] ready := by
  refine .cons Action.left independent.left
    (.cons Action.right (independent.after_left independent.left) ?_)
  apply Runs.nil_iff.mpr
  funext p
  cases p <;> rfl

theorem prepare_right_left : Runs net net.initial [.right, .left] ready := by
  refine .cons Action.right independent.right
    (.cons Action.left (independent.symm.after_left independent.right) ?_)
  apply Runs.nil_iff.mpr
  funext p
  cases p <;> rfl

theorem join_enabled : Enabled net ready .join := by
  intro p
  cases p <;> decide

theorem join_once : Runs net ready [.join] finished := by
  refine .cons Action.join join_enabled ?_
  apply Runs.nil_iff.mpr
  funext p
  cases p <;> rfl

theorem complete_orders :
    Runs net net.initial [.left, .right, .join] finished ∧
      Runs net net.initial [.right, .left, .join] finished :=
  ⟨prepare_left_right.append join_once, prepare_right_left.append join_once⟩

theorem two_joins_not_reserved : ¬JointlyEnabled net ready .join .join := by
  intro h
  have := h .permit
  change 2 ≤ 1 at this
  omega

/-- This certificate is reusable for either worker and every imported event. -/
theorem worker_conserved (side : Side)
    {m n : WorkerPlace → ℕ} {w : List Action} (run : Runs (worker side) m w n) :
    n .idle + n .ready + n .done = m .idle + m .ready + m .done := by
  induction run with
  | nil => rfl
  | @cons m w n a enabled tail ih =>
    have idle := enabled .idle
    have ready := enabled .ready
    have done := enabled .done
    rw [ih]
    cases side <;> cases a <;> simp_all [fire, worker, Side.action] <;> omega

theorem shared_conserved {m n : SharedPlace → ℕ} {w : List Action}
    (run : Runs shared m w n) : n .permit + n .done = m .permit + m .done := by
  induction run with
  | nil => rfl
  | @cons m w n a enabled tail ih =>
    have permit := enabled .permit
    have done := enabled .done
    rw [ih]
    cases a <;> simp_all [fire, shared]
    omega

theorem reachable_invariants {m : Place → ℕ} (reachable : Reachable net m) :
    m .leftIdle + m .leftReady + m .done = 1 ∧
      m .rightIdle + m .rightReady + m .done = 1 ∧ m .permit + m .done = 1 := by
  obtain ⟨w, run⟩ := reachable
  exact ⟨worker_conserved .left ((view .left).runs run),
    worker_conserved .right ((view .right).runs run),
    shared_conserved ((view .shared).runs run)⟩

theorem safe : Safe net := by
  intro m reachable p
  obtain ⟨left, right, shared⟩ := reachable_invariants reachable
  cases p <;> omega

theorem shared_demand_once : net.pre .permit .join = 1 ∧
    (components .left).pre .permit .join + (components .right).pre .permit .join +
      (components .shared).pre .permit .join = 3 := by decide

theorem incompatible_initial : ¬∃ m : Place → ℕ,
    (view .left).marking m .permit = 1 ∧ (view .shared).marking m .permit = 2 := by
  rintro ⟨m, left, shared⟩
  change m .permit = 1 at left
  change m .permit = 2 at shared
  omega

end MinervaOrder.PetriNet.Samples.Join

namespace MinervaOrder.PetriNet.CoverControls

def idle : Net Unit Unit where
  pre _ _ := 0
  post _ _ := 0
  initial _ := 0

def read : Net Unit Unit where
  pre _ _ := 1
  post _ _ := 1
  initial _ := 0

theorem equal_effects : effect idle () () = effect read () () := by rfl

theorem demand_is_not_effect : ¬Nonempty (PlaceView idle read) := by
  rintro ⟨view⟩
  have h := view.pre_exact () ()
  change 1 = 0 at h
  omega

theorem transitive_alias_rejected {P : Type*} (leaf : Bool ↪ P) (b c : P)
    (first : leaf false = b) (middle : b = c) (last : c = leaf true) : False := by
  have impossible := leaf.injective (first.trans (middle.trans last))
  cases impossible

end MinervaOrder.PetriNet.CoverControls

/-- info: 'MinervaOrder.PetriNet.Samples.Join.initial_agreement' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Join.initial_agreement

/-- info: 'MinervaOrder.PetriNet.Samples.Join.runs_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Join.runs_iff

/-- info: 'MinervaOrder.PetriNet.Samples.Join.independent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Join.independent

/-- info: 'MinervaOrder.PetriNet.Samples.Join.prepare_left_right' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Join.prepare_left_right

/-- info: 'MinervaOrder.PetriNet.Samples.Join.prepare_right_left' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Join.prepare_right_left

/-- info: 'MinervaOrder.PetriNet.Samples.Join.join_enabled' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Join.join_enabled

/-- info: 'MinervaOrder.PetriNet.Samples.Join.join_once' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Join.join_once

/-- info: 'MinervaOrder.PetriNet.Samples.Join.complete_orders' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Join.complete_orders

/-- info: 'MinervaOrder.PetriNet.Samples.Join.two_joins_not_reserved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Join.two_joins_not_reserved

/-- info: 'MinervaOrder.PetriNet.Samples.Join.worker_conserved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Join.worker_conserved

/-- info: 'MinervaOrder.PetriNet.Samples.Join.shared_conserved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Join.shared_conserved

/-- info: 'MinervaOrder.PetriNet.Samples.Join.reachable_invariants' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Join.reachable_invariants

/-- info: 'MinervaOrder.PetriNet.Samples.Join.safe' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Join.safe

/-- info: 'MinervaOrder.PetriNet.Samples.Join.shared_demand_once' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Join.shared_demand_once

/-- info: 'MinervaOrder.PetriNet.Samples.Join.incompatible_initial' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Join.incompatible_initial

/-- info: 'MinervaOrder.PetriNet.CoverControls.equal_effects' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.CoverControls.equal_effects

/-- info: 'MinervaOrder.PetriNet.CoverControls.demand_is_not_effect' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.CoverControls.demand_is_not_effect

/-- info: 'MinervaOrder.PetriNet.CoverControls.transitive_alias_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.CoverControls.transitive_alias_rejected

/-- info: 'MinervaOrder.PetriNet.Samples.Join.view' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Join.view

/-- info: 'MinervaOrder.PetriNet.Samples.Join.cover' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.PetriNet.Samples.Join.cover
