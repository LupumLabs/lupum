import Vav.Sequential

/-! Joining reductions preserve sequence order; equality of normal forms is not execution. -/

namespace Vav.Sequential

open Indexed

variable {I : Type} {Op : I → I → Type} {arity : Nat}

def append : {i j k : I} → Program Op arity i j → Program Op arity j k → Program Op arity i k
  | _, _, _, .identity, q => q
  | _, _, _, .seq p q, r => append p (append q r)
  | _, _, _, .atom op, .identity => .atom op
  | _, _, _, .atom op, q => .seq (.atom op) q
  | _, _, _, .branch g p q, .identity => .branch g p q
  | _, _, _, .branch g p q, r => .seq (.branch g p q) r

theorem append_assoc {i j k l : I} (p : Program Op arity i j)
    (q : Program Op arity j k) (r : Program Op arity k l) :
    append (append p q) r = append p (append q r) := by
  induction p generalizing k l with
  | identity => rfl
  | atom op => cases q <;> rfl
  | branch g p q => cases ‹Program Op arity _ k› <;> rfl
  | seq p q ihp ihq => simp only [append, ihp, ihq]

/-- This proof normalizer uses classical equality of abstract operation codes. -/
noncomputable def choose {i j : I} (g : Term arity) (p q : Program Op arity i j) :
    Program Op arity i j := by
  classical
  exact match g with
  | .lit true => p
  | .lit false => q
  | _ => if p = q then p else .branch g p q

noncomputable def normal : {i j : I} → Program Op arity i j → Program Op arity i j
  | _, _, .identity => .identity
  | _, _, .atom op => .atom op
  | _, _, .seq p q => append (normal p) (normal q)
  | _, _, .branch g p q => choose (Indexed.Rewrite.normal g) (normal p) (normal q)

private theorem choose_same {i j : I} (g : Term arity) (p : Program Op arity i j) :
    choose g p p = p := by
  cases g with
  | lit b => cases b <;> rfl
  | param | branch => simp [choose]

private theorem choose_append_identity {i j : I} (g : Term arity) (p q : Program Op arity i j)
    (hp : append p .identity = p) (hq : append q .identity = q) :
    append (choose g p q) .identity = choose g p q := by
  cases g with
  | lit b => cases b <;> first | exact hp | exact hq
  | param | branch =>
    by_cases same : p = q
    · subst q
      simpa [choose] using hp
    · simp [choose, same, append]

theorem normal_append_identity {i j : I} (p : Program Op arity i j) :
    append (normal p) .identity = normal p := by
  induction p with
  | identity | atom => rfl
  | seq p q ihp ihq => rw [normal, append_assoc, ihq]
  | branch g p q ihp ihq => exact choose_append_identity _ _ _ ihp ihq

theorem Step.normal {i j : I} {p q : Program Op arity i j} (h : Step p q) : normal p = normal q := by
  induction h with
  | identity_left => rfl
  | identity_right p => exact normal_append_identity p
  | associate => exact append_assoc _ _ _
  | yes | no => rfl
  | same => exact choose_same _ _
  | guard _ _ hg => simp only [Sequential.normal, hg.normal]
  | branch_left _ _ _ ih | branch_right _ _ _ ih | seq_left _ _ ih | seq_right _ _ ih =>
    simp only [Sequential.normal, ih]

theorem Steps.normal {i j : I} {p q : Program Op arity i j} (h : Steps p q) : normal p = normal q := by
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans h.normal

theorem append_reachable {i j k : I} (p : Program Op arity i j) (tail : Program Op arity j k) :
    Steps (.seq p tail) (append p tail) := by
  induction p generalizing k with
  | identity => exact .single (.identity_left _)
  | atom op =>
    cases tail with
    | identity => exact .single (.identity_right _)
    | atom | seq | branch => exact .refl
  | branch g p q =>
    cases tail with
    | identity => exact .single (.identity_right _)
    | atom | seq | branch => exact .refl
  | seq left middle ihLeft ihMiddle =>
    exact (Relation.ReflTransGen.single (Step.associate left middle tail)).trans
      (((ihMiddle tail).lift (fun middle => Program.seq left middle)
        (fun _ _ h => .seq_right left h)).trans (ihLeft (append middle tail)))

private theorem choose_reachable {i j : I} (g : Term arity) (p q : Program Op arity i j) :
    Steps (.branch g p q) (choose g p q) := by
  cases g with
  | lit b => cases b <;> exact .single (by constructor)
  | param | branch =>
    by_cases same : p = q
    · subst q
      simpa [choose] using (Relation.ReflTransGen.single (Step.same _ p))
    · simp only [choose, same, if_false]
      exact .refl

theorem normal_reachable {i j : I} (p : Program Op arity i j) : Steps p (normal p) := by
  induction p with
  | identity | atom => exact .refl
  | seq p q ihp ihq =>
    exact (ihp.lift (fun p => Program.seq p q) (fun _ _ h => .seq_left q h)).trans
      ((ihq.lift (fun q => Program.seq (normal p) q) (fun _ _ h => .seq_right _ h)).trans
        (append_reachable _ _))
  | branch g p q ihp ihq =>
    exact ((Indexed.Rewrite.normal_reachable g).lift
      (fun g => Program.branch g p q) (fun _ _ h => .guard p q h)).trans
      ((ihp.lift (fun p => Program.branch (Indexed.Rewrite.normal g) p q)
        (fun _ _ h => .branch_left _ _ h)).trans
      ((ihq.lift (fun q => Program.branch (Indexed.Rewrite.normal g) (normal p) q)
        (fun _ _ h => .branch_right _ _ h)).trans (choose_reachable _ _ _)))

theorem normal_idempotent {i j : I} (p : Program Op arity i j) : normal (normal p) = normal p :=
  (normal_reachable p).normal.symm

theorem normal_substitute {source target : Nat} {i j : I}
    (σ : Substitution source target) (p : Program Op source i j) :
    normal ((normal p).substitute σ) = normal (p.substitute σ) :=
  ((normal_reachable p).substitute σ).normal.symm

theorem Steps.measure_le {i j : I} {p q : Program Op arity i j} (h : Steps p q) :
    nodes q + leftWeight q ≤ nodes p + leftWeight p := by
  induction h with
  | refl => exact Nat.le_refl _
  | tail _ h ih => exact (Nat.le_of_lt h.measure.2.2).trans ih

theorem normal_irreducible {i j : I} (p q : Program Op arity i j) : ¬ Step (normal p) q := by
  intro h
  have bound := (normal_reachable q).measure_le
  rw [← h.normal, normal_idempotent] at bound
  have := h.measure.2.2
  omega

theorem confluent {i j : I} {p q r : Program Op arity i j} (left : Steps p q) (right : Steps p r) :
    ∃ joined, Steps q joined ∧ Steps r joined := by
  refine ⟨normal p, ?_, ?_⟩
  · rw [left.normal]; exact normal_reachable q
  · rw [right.normal]; exact normal_reachable r

theorem local_join {i j : I} {p q r : Program Op arity i j} (left : Step p q) (right : Step p r) :
    ∃ joined, Steps q joined ∧ Steps r joined := confluent (.single left) (.single right)

end Vav.Sequential

/-- info: 'Vav.Sequential.append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Sequential.append

/-- info: 'Vav.Sequential.append_assoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Sequential.append_assoc

/-- info: 'Vav.Sequential.choose' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Sequential.choose

/-- info: 'Vav.Sequential.normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Sequential.normal

/-- info: 'Vav.Sequential.normal_append_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Sequential.normal_append_identity

/-- info: 'Vav.Sequential.Step.normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Sequential.Step.normal

/-- info: 'Vav.Sequential.Steps.normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Sequential.Steps.normal

/-- info: 'Vav.Sequential.append_reachable' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Vav.Sequential.append_reachable

/-- info: 'Vav.Sequential.normal_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Sequential.normal_reachable

/-- info: 'Vav.Sequential.normal_idempotent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Sequential.normal_idempotent

/-- info: 'Vav.Sequential.normal_substitute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Sequential.normal_substitute

/-- info: 'Vav.Sequential.Steps.measure_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Sequential.Steps.measure_le

/-- info: 'Vav.Sequential.normal_irreducible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Sequential.normal_irreducible

/-- info: 'Vav.Sequential.confluent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Sequential.confluent

/-- info: 'Vav.Sequential.local_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Sequential.local_join
