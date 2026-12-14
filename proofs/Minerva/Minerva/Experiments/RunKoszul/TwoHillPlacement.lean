import Mathlib.Logic.Relation

/-!
# Two compact hills on a line of gaps

Each token remembers its gap and the order of the two markers, including
when the gaps coincide. A shift crosses one backbone event. An exchange
turns the marker order at a common gap that fits the combined charge. The
interval test characterizes this quotient's connectivity. A schedule
application needs connected normalization fibers, projection of original
flips, and lifts of quotient moves.
-/

namespace Minerva.Experiments.RunKoszul.TwoHillPlacement

open Relation

inductive MarkerOrder where
  | leftFirst
  | rightFirst
  deriving DecidableEq

def MarkerOrder.ordered : MarkerOrder → Nat → Nat → Prop
  | .leftFirst, left, right => left ≤ right
  | .rightFirst, left, right => right ≤ left

structure Placement (leftAllowed rightAllowed : Nat → Prop) where
  left : Nat
  right : Nat
  order : MarkerOrder
  leftFits : leftAllowed left
  rightFits : rightAllowed right
  ordered : order.ordered left right

/-- Every gap between the endpoints, inclusive, can hold the token. -/
def IntervalFits (allowed : Nat → Prop) (a b : Nat) : Prop :=
  ∀ k, min a b ≤ k → k ≤ max a b → allowed k

def Neighbor (a b : Nat) : Prop := a + 1 = b ∨ b + 1 = a

variable {leftAllowed rightAllowed gate : Nat → Prop}

inductive Move (gate : Nat → Prop) :
    Placement leftAllowed rightAllowed → Placement leftAllowed rightAllowed → Prop
  | shiftLeft {a b} (order : a.order = b.order) (fixed : a.right = b.right)
      (adjacent : Neighbor a.left b.left) : Move gate a b
  | shiftRight {a b} (order : a.order = b.order) (fixed : a.left = b.left)
      (adjacent : Neighbor a.right b.right) : Move gate a b
  | exchange {a b} (shared : a.left = a.right) (left : a.left = b.left)
      (right : a.right = b.right) (allowed : gate a.left) (turn : a.order ≠ b.order) :
      Move gate a b

def CanConnect (gate : Nat → Prop) (a b : Placement leftAllowed rightAllowed) : Prop :=
  IntervalFits leftAllowed a.left b.left ∧
  IntervalFits rightAllowed a.right b.right ∧
  (a.order = b.order ∨
    ∃ k, IntervalFits leftAllowed a.left k ∧ IntervalFits rightAllowed a.right k ∧ gate k)

private theorem interval_here {allowed : Nat → Prop} {a : Nat} (fits : allowed a) :
    IntervalFits allowed a a := by
  intro k low high
  simpa [show k = a by omega] using fits

private theorem interval_symm {allowed : Nat → Prop} {a b : Nat}
    (allFit : IntervalFits allowed a b) : IntervalFits allowed b a :=
  fun k low high => allFit k (by omega) (by omega)

private theorem interval_trans {allowed : Nat → Prop} {a b c : Nat}
    (first : IntervalFits allowed a b) (second : IntervalFits allowed b c) :
    IntervalFits allowed a c := by
  intro k low high
  by_cases inside : min a b ≤ k ∧ k ≤ max a b
  · exact first k inside.1 inside.2
  · exact second k (by omega) (by omega)

private theorem interval_prefix {allowed : Nat → Prop} {a b c : Nat}
    (allFit : IntervalFits allowed a b) (low : min a b ≤ c) (high : c ≤ max a b) :
    IntervalFits allowed a c :=
  fun k lo hi => allFit k (by omega) (by omega)

private theorem interval_neighbor {allowed : Nat → Prop} {a b : Nat}
    (adjacent : Neighbor a b) (first : allowed a) (last : allowed b) :
    IntervalFits allowed a b := by
  intro k low high
  have atEnd : k = a ∨ k = b := by
    rcases adjacent with inc | dec <;> omega
  rcases atEnd with rfl | rfl <;> assumption

private theorem Neighbor.symm {a b : Nat} (adjacent : Neighbor a b) : Neighbor b a :=
  adjacent.elim Or.inr Or.inl

private theorem Move.symm {a b : Placement leftAllowed rightAllowed} (step : Move gate a b) :
    Move gate b a := by
  cases step with
  | shiftLeft order fixed adjacent => exact .shiftLeft order.symm fixed.symm adjacent.symm
  | shiftRight order fixed adjacent => exact .shiftRight order.symm fixed.symm adjacent.symm
  | exchange shared left right allowed turn =>
    exact .exchange (left.symm.trans (shared.trans right)) left.symm right.symm
      (left ▸ allowed) (Ne.symm turn)

private theorem reverse_path {A : Type*} {r : A → A → Prop}
    (reverse : ∀ {a b}, r a b → r b a) {a b : A} (path : ReflTransGen r a b) :
    ReflTransGen r b a := by
  induction path with
  | refl => exact .refl
  | tail _ step ih => exact .head (reverse step) ih

private theorem CanConnect.trans {a b c : Placement leftAllowed rightAllowed}
    (first : CanConnect gate a b) (second : CanConnect gate b c) : CanConnect gate a c := by
  refine ⟨interval_trans first.1 second.1, interval_trans first.2.1 second.2.1, ?_⟩
  rcases first.2.2 with order | through
  · rcases second.2.2 with laterOrder | ⟨k, leftFit, rightFit, allowed⟩
    · exact Or.inl (order.trans laterOrder)
    · exact Or.inr ⟨k, interval_trans first.1 leftFit, interval_trans first.2.1 rightFit, allowed⟩
  · exact Or.inr through

private theorem Move.canConnect {a b : Placement leftAllowed rightAllowed}
    (step : Move gate a b) : CanConnect gate a b := by
  cases step with
  | shiftLeft order fixed adjacent =>
    exact ⟨interval_neighbor adjacent a.leftFits b.leftFits, fixed ▸ interval_here a.rightFits,
      Or.inl order⟩
  | shiftRight order fixed adjacent =>
    exact ⟨fixed ▸ interval_here a.leftFits, interval_neighbor adjacent a.rightFits b.rightFits,
      Or.inl order⟩
  | exchange shared left right allowed _ =>
    exact ⟨left ▸ interval_here a.leftFits, right ▸ interval_here a.rightFits,
      Or.inr ⟨a.left, interval_here a.leftFits, shared.symm ▸ interval_here a.rightFits, allowed⟩⟩

private theorem path_canConnect {a b : Placement leftAllowed rightAllowed}
    (path : ReflTransGen (Move gate) a b) : CanConnect gate a b := by
  induction path with
  | refl => exact ⟨interval_here a.leftFits, interval_here a.rightFits, Or.inl rfl⟩
  | tail _ step ih => exact ih.trans step.canConnect

private theorem walk_up {A : Type*} {r : A → A → Prop} {fits : Nat → Prop}
    (place : ∀ k, fits k → A)
    (step : ∀ {k} (here : fits k) (next : fits (k+1)), r (place k here) (place (k+1) next))
    (a d : Nat) (allFit : ∀ k, a ≤ k → k ≤ a + d → fits k) :
    ReflTransGen r (place a (allFit a (by omega) (by omega)))
      (place (a+d) (allFit (a+d) (by omega) (by omega))) := by
  induction d with
  | zero => exact .refl
  | succ d ih =>
    exact .tail (ih (fun k lo hi => allFit k lo (by omega))) (step _ _)

private theorem walk_line {A : Type*} {r : A → A → Prop} {fits : Nat → Prop}
    (place : ∀ k, fits k → A)
    (step : ∀ {a b} (first : fits a) (last : fits b), Neighbor a b → r (place a first) (place b last))
    {a b : Nat} (first : fits a) (last : fits b) (allFit : IntervalFits fits a b) :
    ReflTransGen r (place a first) (place b last) := by
  by_cases increasing : a ≤ b
  · have path := walk_up place (fun h h' => step h h' (Or.inl rfl)) a (b-a)
      (fun k lo hi => allFit k (by omega) (by omega))
    simpa only [Nat.add_sub_of_le increasing] using path
  · have reversed := walk_up (r := Function.swap r) place
      (fun h h' => step h' h (Or.inr rfl)) b (a-b) (fun k lo hi => allFit k (by omega) (by omega))
    simpa only [Nat.add_sub_of_le (show b ≤ a by omega)] using reversed.swap

private theorem walk_left (order : MarkerOrder) (right : Nat) (rightFits : rightAllowed right)
    {a b : Nat} (aFits : leftAllowed a) (bFits : leftAllowed b)
    (aOrdered : order.ordered a right) (bOrdered : order.ordered b right)
    (allFit : IntervalFits leftAllowed a b) :
    ReflTransGen (Move gate)
      (⟨a, right, order, aFits, rightFits, aOrdered⟩ : Placement leftAllowed rightAllowed)
      ⟨b, right, order, bFits, rightFits, bOrdered⟩ := by
  have valid : IntervalFits (fun k => leftAllowed k ∧ order.ordered k right) a b := by
    intro k lo hi
    refine ⟨allFit k lo hi, ?_⟩
    cases order <;> simp only [MarkerOrder.ordered] at * <;> omega
  exact walk_line (r := Move gate) (fits := fun k => leftAllowed k ∧ order.ordered k right)
    (fun k fit => ⟨k, right, order, fit.1, rightFits, fit.2⟩)
    (fun _ _ adjacent => .shiftLeft rfl rfl adjacent) ⟨aFits, aOrdered⟩ ⟨bFits, bOrdered⟩ valid

private theorem walk_right (order : MarkerOrder) (left : Nat) (leftFits : leftAllowed left)
    {a b : Nat} (aFits : rightAllowed a) (bFits : rightAllowed b)
    (aOrdered : order.ordered left a) (bOrdered : order.ordered left b)
    (allFit : IntervalFits rightAllowed a b) :
    ReflTransGen (Move gate)
      (⟨left, a, order, leftFits, aFits, aOrdered⟩ : Placement leftAllowed rightAllowed)
      ⟨left, b, order, leftFits, bFits, bOrdered⟩ := by
  have valid : IntervalFits (fun k => rightAllowed k ∧ order.ordered left k) a b := by
    intro k lo hi
    refine ⟨allFit k lo hi, ?_⟩
    cases order <;> simp only [MarkerOrder.ordered] at * <;> omega
  exact walk_line (r := Move gate) (fits := fun k => rightAllowed k ∧ order.ordered left k)
    (fun k fit => ⟨left, k, order, leftFits, fit.1, fit.2⟩)
    (fun _ _ adjacent => .shiftRight rfl rfl adjacent) ⟨aFits, aOrdered⟩ ⟨bFits, bOrdered⟩ valid

private theorem lower_gaps {a b : Placement leftAllowed rightAllowed} (same : a.order = b.order)
    (leftDown : b.left ≤ a.left) (rightDown : b.right ≤ a.right)
    (leftFit : IntervalFits leftAllowed a.left b.left) (rightFit : IntervalFits rightAllowed a.right b.right) :
    ReflTransGen (Move gate) a b := by
  obtain ⟨x, y, first, xFit, yFit, firstOrder⟩ := a
  obtain ⟨u, v, last, uFit, vFit, lastOrder⟩ := b
  change first = last at same
  subst last
  cases first with
  | leftFirst =>
    have middle : MarkerOrder.leftFirst.ordered u y := by
      exact Nat.le_trans leftDown firstOrder
    exact (walk_left .leftFirst y yFit xFit uFit firstOrder middle leftFit).trans
      (walk_right .leftFirst u uFit yFit vFit middle lastOrder rightFit)
  | rightFirst =>
    have middle : MarkerOrder.rightFirst.ordered x v := by
      exact Nat.le_trans rightDown firstOrder
    exact (walk_right .rightFirst x xFit yFit vFit firstOrder middle rightFit).trans
      (walk_left .rightFirst v vFit xFit uFit middle lastOrder leftFit)

private theorem MarkerOrder.ordered_min {order : MarkerOrder} {x y u v : Nat}
    (first : order.ordered x y) (last : order.ordered u v) :
    order.ordered (min x u) (min y v) := by
  cases order <;> simp only [MarkerOrder.ordered] at * <;> omega

private theorem fixed_order {a b : Placement leftAllowed rightAllowed} (same : a.order = b.order)
    (leftFit : IntervalFits leftAllowed a.left b.left) (rightFit : IntervalFits rightAllowed a.right b.right) :
    ReflTransGen (Move gate) a b := by
  have orderB : a.order.ordered b.left b.right := same.symm ▸ b.ordered
  let middle : Placement leftAllowed rightAllowed :=
    ⟨min a.left b.left, min a.right b.right, a.order,
      leftFit _ (by omega) (by omega), rightFit _ (by omega) (by omega),
      MarkerOrder.ordered_min a.ordered orderB⟩
  have first : ReflTransGen (Move gate) a middle :=
    lower_gaps rfl (by dsimp [middle]; omega) (by dsimp [middle]; omega)
      (interval_prefix leftFit (by dsimp [middle]; omega) (by dsimp [middle]; omega))
      (interval_prefix rightFit (by dsimp [middle]; omega) (by dsimp [middle]; omega))
  have last : ReflTransGen (Move gate) b middle :=
    lower_gaps same.symm (by dsimp [middle]; omega) (by dsimp [middle]; omega)
      (interval_prefix (interval_symm leftFit) (by dsimp [middle]; omega) (by dsimp [middle]; omega))
      (interval_prefix (interval_symm rightFit) (by dsimp [middle]; omega) (by dsimp [middle]; omega))
  exact first.trans (reverse_path (fun step => step.symm) last)

private theorem gate_ordered (order : MarkerOrder) (k : Nat) : order.ordered k k := by
  cases order <;> exact Nat.le_refl k

/-- Exact connectivity of the compact placement graph, with one gate sufficient for a reversal. -/
theorem reachable_iff {a b : Placement leftAllowed rightAllowed} :
    ReflTransGen (Move gate) a b ↔ CanConnect gate a b := by
  refine ⟨path_canConnect, ?_⟩
  rintro ⟨leftFit, rightFit, same | ⟨k, leftToGate, rightToGate, allowed⟩⟩
  · exact fixed_order same leftFit rightFit
  · by_cases order : a.order = b.order
    · exact fixed_order order leftFit rightFit
    · have kLeft := leftToGate k (by omega) (by omega)
      have kRight := rightToGate k (by omega) (by omega)
      let before : Placement leftAllowed rightAllowed :=
        ⟨k, k, a.order, kLeft, kRight, gate_ordered a.order k⟩
      let after : Placement leftAllowed rightAllowed :=
        ⟨k, k, b.order, kLeft, kRight, gate_ordered b.order k⟩
      have start : ReflTransGen (Move gate) a before := fixed_order rfl leftToGate rightToGate
      have turn : Move gate before after := .exchange rfl rfl rfl allowed order
      have finish : ReflTransGen (Move gate) after b := fixed_order rfl
        (interval_trans (interval_symm leftToGate) leftFit)
        (interval_trans (interval_symm rightToGate) rightFit)
      exact (start.tail turn).trans finish

/--
info: 'Minerva.Experiments.RunKoszul.TwoHillPlacement.reachable_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reachable_iff

end Minerva.Experiments.RunKoszul.TwoHillPlacement
