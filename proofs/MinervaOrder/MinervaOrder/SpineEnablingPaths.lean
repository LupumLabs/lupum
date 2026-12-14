import MinervaOrder.SpineEnabling

/-!
# Pending occurrences along matched executions

Runs retain occurrence objects before erasing their labels. The matching
records the same sequence of evidence nodes for every pending residual chain.
No equality between diagnostic histories or residual proof terms is imposed.
-/

namespace MinervaOrder.Spine.OccurrenceSystem

universe u v w x y n

variable {S : Type u} {Q : Type x} {A : Type v}
variable (T : OccurrenceSystem.{u, v, w} S A)

inductive Run : S → S → Type (max u w)
  | nil (s : S) : Run s s
  | cons {s t : S} (e : T.Step s) (rest : Run (T.target e) t) : Run s t

namespace Run

variable {T}

def labels {s t} : T.Run s t → List A
  | .nil _ => []
  | .cons e rest => T.label e :: rest.labels

theorem path {s t} (run : T.Run s t) : T.system.Path run.labels s t := by
  induction run with
  | nil s => exact .nil s
  | cons e rest ih => exact .cons ⟨e, rfl, rfl⟩ ih

def After (R : T.Successors) : {s t : S} → T.Run s t → T.Step s → T.Step t → Prop
  | _, _, .nil _, pending, residual => pending = residual
  | _, _, .cons e rest, pending, residual =>
    ∃ next, R.after pending e next ∧ After R rest next residual

end Run

namespace Enabling

variable {T} {U : OccurrenceSystem.{x, v, y} Q A}
variable {R : T.Successors} {V : U.Successors}
variable (C : Enabling.{u, v, w, x, y, n} T U R V)

inductive Matching : {s : S} → {q : Q} → {t : S} → {z : Q} →
    C.Node s q → T.Run s t → U.Run q z → C.Node t z → Prop
  | nil {s q} (c : C.Node s q) : Matching c (.nil s) (.nil q) c
  | cons {s q t z} (c : C.Node s q) (e : T.Step s) (f : U.Step q)
      (matched : C.relate c e f) {left : T.Run (T.target e) t}
      {right : U.Run (U.target f) z} {last : C.Node t z}
      (rest : Matching (C.next c e f matched) left right last) :
      Matching c (.cons e left) (.cons f right) last

theorem lift_left {s q t} (c : C.Node s q) (run : T.Run s t) :
    ∃ (z : Q) (other : U.Run q z) (last : C.Node t z), C.Matching c run other last := by
  induction run generalizing q with
  | nil s => exact ⟨q, .nil q, c, .nil c⟩
  | cons e rest ih =>
    obtain ⟨f, hf⟩ := C.left_total c e
    obtain ⟨z, other, last, hlast⟩ := ih (C.next c e f hf)
    exact ⟨z, .cons f other, last, .cons c e f hf hlast⟩

theorem lift_right {s q z} (c : C.Node s q) (run : U.Run q z) :
    ∃ (t : S) (other : T.Run s t) (last : C.Node t z), C.Matching c other run last := by
  induction run generalizing s with
  | nil q => exact ⟨s, .nil s, c, .nil c⟩
  | cons f rest ih =>
    obtain ⟨e, he⟩ := C.right_total c f
    obtain ⟨t, other, last, hlast⟩ := ih (C.next c e f he)
    exact ⟨t, .cons e other, last, .cons c e f he hlast⟩

namespace Matching

variable {C} {s q t z} {c : C.Node s q} {last : C.Node t z}
variable {left : T.Run s t} {right : U.Run q z}

theorem labels (matched : C.Matching c left right last) : left.labels = right.labels := by
  induction matched with
  | nil => rfl
  | cons c e f h rest ih => exact congrArg₂ List.cons (C.labels c h) ih

theorem forward (matched : C.Matching c left right last) {pending k}
    (related : C.relate c pending k) {residual} (survives : left.After R pending residual) :
    ∃ h, right.After V k h ∧ C.relate last residual h := by
  induction matched with
  | nil c =>
    cases survives
    exact ⟨k, rfl, related⟩
  | cons c e f he rest ih =>
    obtain ⟨next, hnext, hrest⟩ := survives
    obtain ⟨other, hother, hrelated⟩ := C.forward c he related hnext
    obtain ⟨h, hsurvives, hlast⟩ := ih hrelated hrest
    exact ⟨h, ⟨other, hother, hsurvives⟩, hlast⟩

theorem backward (matched : C.Matching c left right last) {pending k}
    (related : C.relate c pending k) {h} (survives : right.After V k h) :
    ∃ residual, left.After R pending residual ∧ C.relate last residual h := by
  induction matched with
  | nil c =>
    cases survives
    exact ⟨pending, rfl, related⟩
  | cons c e f he rest ih =>
    obtain ⟨other, hother, hrest⟩ := survives
    obtain ⟨next, hnext, hrelated⟩ := C.backward c he related hother
    obtain ⟨r, hsurvives, hlast⟩ := ih hrelated hrest
    exact ⟨r, ⟨next, hnext, hsurvives⟩, hlast⟩

theorem survives_iff (matched : C.Matching c left right last) {pending k}
    (related : C.relate c pending k) :
    (∃ r, left.After R pending r) ↔ ∃ h, right.After V k h := by
  constructor
  · rintro ⟨r, hr⟩
    obtain ⟨h, hh, _⟩ := matched.forward related hr
    exact ⟨h, hh⟩
  · rintro ⟨h, hh⟩
    obtain ⟨r, hr, _⟩ := matched.backward related hh
    exact ⟨r, hr⟩

end Matching

end Enabling

end MinervaOrder.Spine.OccurrenceSystem

/-- info: 'MinervaOrder.Spine.OccurrenceSystem.Run.path' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.OccurrenceSystem.Run.path

/-- info: 'MinervaOrder.Spine.OccurrenceSystem.Enabling.lift_left' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.OccurrenceSystem.Enabling.lift_left

/-- info: 'MinervaOrder.Spine.OccurrenceSystem.Enabling.lift_right' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.OccurrenceSystem.Enabling.lift_right

/-- info: 'MinervaOrder.Spine.OccurrenceSystem.Enabling.Matching.labels' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.OccurrenceSystem.Enabling.Matching.labels

/-- info: 'MinervaOrder.Spine.OccurrenceSystem.Enabling.Matching.forward' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.OccurrenceSystem.Enabling.Matching.forward

/-- info: 'MinervaOrder.Spine.OccurrenceSystem.Enabling.Matching.backward' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.OccurrenceSystem.Enabling.Matching.backward

/-- info: 'MinervaOrder.Spine.OccurrenceSystem.Enabling.Matching.survives_iff' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.Spine.OccurrenceSystem.Enabling.Matching.survives_iff
