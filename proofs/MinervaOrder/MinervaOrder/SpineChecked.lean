import MinervaOrder.SpineOutcomes

/-!
# Checked finite presentations

The supplied enumerator is certified against the exact transition relation.
Candidate tables carry typed references and discovery parents. Acceptance
constructs a closed presentation and proves every node reachable from the
supplied initial state. Structural resource refusal is inconclusive.
-/

namespace MinervaOrder.Spine.Checked

open LTS

variable {S A : Type*} [DecidableEq S] [DecidableEq A]

/-- All outgoing edges are supplied, including distinct successors of one label. -/
structure Enumerator (T : LTS S A) where
  successors : S → Finset (A × S)
  exact : ∀ s a t, (a, t) ∈ successors s ↔ T.step s a t

/-- Index zero is the root; references are checked before this typed boundary. -/
structure Candidate (S A : Type*) (n : ℕ) where
  decode : Fin (n + 1) → S
  out : Fin (n + 1) → List (A × Fin (n + 1))
  parent : Fin (n + 1) → Option (Fin (n + 1) × A)

structure Limits where
  nodes : ℕ
  edges : ℕ

inductive Resource
  | nodes
  | edges
  deriving DecidableEq, Repr

variable {n : ℕ} {T : LTS S A}

namespace Candidate

def projected (raw : Candidate S A n) (i : Fin (n + 1)) : Finset (A × S) :=
  ((raw.out i).map fun e => (e.1, raw.decode e.2)).toFinset

def RowExact (raw : Candidate S A n) (E : Enumerator T) (i : Fin (n + 1)) : Prop :=
  raw.projected i = E.successors (raw.decode i)

def UniqueAt (raw : Candidate S A n) (i : Fin (n + 1)) : Prop :=
  ∀ j, raw.decode i = raw.decode j → i = j

def ParentValid (raw : Candidate S A n) (i : Fin (n + 1)) : Prop :=
  match raw.parent i with
  | none => i = 0
  | some (p, a) => p.val < i.val ∧ (a, i) ∈ raw.out p

instance (raw : Candidate S A n) (E : Enumerator T) (i : Fin (n + 1)) :
    Decidable (raw.RowExact E i) := inferInstanceAs (Decidable (_ = _))

instance (raw : Candidate S A n) (i : Fin (n + 1)) : Decidable (raw.UniqueAt i) :=
  inferInstanceAs (Decidable (∀ _, _ → _))

instance (raw : Candidate S A n) (i : Fin (n + 1)) : Decidable (raw.ParentValid i) := by
  unfold ParentValid
  split <;> infer_instance

/-- Duplicate supplied edges still consume the structural budget. -/
def edgeCount (raw : Candidate S A n) : ℕ :=
  ((List.finRange (n + 1)).map fun i => (raw.out i).length).sum

def Within (raw : Candidate S A n) (limits : Limits) : Prop :=
  n + 1 ≤ limits.nodes ∧ raw.edgeCount ≤ limits.edges

end Candidate

structure Accepted (E : Enumerator T) (initial : S) (raw : Candidate S A n) where
  initial_eq : raw.decode 0 = initial
  rows : ∀ i, raw.RowExact E i
  unique : ∀ i, raw.UniqueAt i
  parents : ∀ i, raw.ParentValid i

namespace Accepted

variable {E : Enumerator T} {initial : S} {raw : Candidate S A n}

def presentation (checked : Accepted E initial raw) : Closed T where
  size := n + 1
  decode := raw.decode
  out := raw.out
  sound := by
    intro i a j hj
    apply (E.exact _ _ _).mp
    have hp : (a, raw.decode j) ∈ raw.projected i := by
      simp only [Candidate.projected, List.mem_toFinset, List.mem_map]
      exact ⟨(a, j), hj, rfl⟩
    have hr : raw.projected i = E.successors (raw.decode i) := checked.rows i
    rw [hr] at hp
    exact hp
  complete := by
    intro i a t hs
    have hp : (a, t) ∈ raw.projected i := by
      have hr : raw.projected i = E.successors (raw.decode i) := checked.rows i
      rw [hr]
      exact (E.exact _ _ _).mpr hs
    simp only [Candidate.projected, List.mem_toFinset, List.mem_map] at hp
    obtain ⟨⟨b, j⟩, hj, heq⟩ := hp
    cases Prod.mk.inj heq with
    | intro hb ht => exact ⟨j, hb ▸ hj, ht⟩

theorem reachable (checked : Accepted E initial raw) (i : Fin (n + 1)) :
    checked.presentation.table.Reach (0 : Fin (n + 1)) i := by
  have go : ∀ k (i : Fin (n + 1)), i.val = k → checked.presentation.table.Reach (0 : Fin (n + 1)) i := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro i hik
      have hp := checked.parents i
      cases he : raw.parent i with
      | none =>
        have hi : i = 0 := by simpa only [Candidate.ParentValid, he] using hp
        subst i
        exact Reach.refl _ _
      | some p =>
        have hv : p.1.val < i.val ∧ (p.2, i) ∈ raw.out p.1 := by
          simpa only [Candidate.ParentValid, he] using hp
        exact (ih p.1.val (hik ▸ hv.1) p.1 rfl).tail hv.2
  exact go i.val i rfl

theorem decoded_reachable (checked : Accepted E initial raw) (i : Fin (n + 1)) :
    T.Reach initial (raw.decode i) := by
  rw [← checked.initial_eq]
  exact (checked.presentation.reach_iff (0 : Fin (n + 1)) (raw.decode i)).mpr ⟨i, checked.reachable i, rfl⟩

theorem paths_iff (checked : Accepted E initial raw) (i : Fin (n + 1)) (w : List A) (s : S) :
    T.Path w (raw.decode i) s ↔
      ∃ j, checked.presentation.table.Path w i j ∧ raw.decode j = s :=
  checked.presentation.path_iff i w s

theorem terminal_iff (checked : Accepted E initial raw) (i : Fin (n + 1)) :
    raw.out i = [] ↔ T.Terminal (raw.decode i) := checked.presentation.terminal_iff i

theorem outcomes_eq (checked : Accepted E initial raw) {O : Type*} (observe : S → O) :
    checked.presentation.table.outcomes (fun i => observe (raw.decode i)) (0 : Fin (n + 1)) =
      T.outcomes observe initial := by
  exact (checked.presentation.outcomes_eq observe (0 : Fin (n + 1))).trans
    (congrArg (T.outcomes observe) checked.initial_eq)

end Accepted

/-- A rejected row names a concrete obligation on this candidate. -/
inductive Rejection (E : Enumerator T) (initial : S) (raw : Candidate S A n)
  | initial (mismatch : raw.decode 0 ≠ initial)
  | row (node : Fin (n + 1)) (mismatch : ¬raw.RowExact E node)
  | duplicate (node : Fin (n + 1)) (mismatch : ¬raw.UniqueAt node)
  | parent (node : Fin (n + 1)) (mismatch : ¬raw.ParentValid node)

theorem Rejection.not_accepted {E : Enumerator T} {initial : S} {raw : Candidate S A n}
    (rejection : Rejection E initial raw) : ¬Nonempty (Accepted E initial raw) := by
  rintro ⟨checked⟩
  cases rejection with
  | initial h => exact h checked.initial_eq
  | row i h => exact h (checked.rows i)
  | duplicate i h => exact h (checked.unique i)
  | parent i h => exact h (checked.parents i)

private inductive Inspection {α : Type*} (P : α → Prop) (xs : List α)
  | passed (valid : ∀ x ∈ xs, P x)
  | failed (entry : α) (member : entry ∈ xs) (invalid : ¬P entry)

private def inspect {α : Type*} (P : α → Prop) [DecidablePred P] :
    (xs : List α) → Inspection P xs
  | [] => .passed (by simp)
  | x :: xs =>
    if hx : P x then
      match inspect P xs with
      | .passed valid => .passed (by
        intro y hy
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact valid y hy)
      | .failed y hy invalid => .failed y (List.mem_cons_of_mem x hy) invalid
    else .failed x (List.mem_cons_self) hx

inductive Result (E : Enumerator T) (initial : S) (raw : Candidate S A n) (limits : Limits)
  | accepted (checked : Accepted E initial raw) (within : raw.Within limits)
  | rejected (witness : Rejection E initial raw)
  | unknown (resource : Resource) (exhausted : match resource with
      | .nodes => limits.nodes < n + 1
      | .edges => limits.edges < raw.edgeCount)

inductive Verdict
  | accepted
  | rejected
  | unknown (resource : Resource)
  deriving DecidableEq, Repr

def Result.verdict {E : Enumerator T} {initial : S} {raw : Candidate S A n} {limits : Limits} :
    Result E initial raw limits → Verdict
  | .accepted _ _ => .accepted
  | .rejected _ => .rejected
  | .unknown resource _ => .unknown resource

def Result.evidence {E : Enumerator T} {initial : S} {raw : Candidate S A n} {limits : Limits}
    (result : Result E initial raw limits) (success : result.verdict = .accepted) :
    Accepted E initial raw := by
  cases result with
  | accepted checked _ => exact checked
  | rejected _ => cases success
  | unknown _ _ => cases success

/-- Limits count table structure; enumerator evaluation has its own cost model. -/
def check (E : Enumerator T) (initial : S) (raw : Candidate S A n) (limits : Limits) :
    Result E initial raw limits :=
  if hn : n + 1 ≤ limits.nodes then
    if he : raw.edgeCount ≤ limits.edges then
      if hi : raw.decode 0 = initial then
        match inspect (raw.RowExact E) (List.finRange (n + 1)) with
        | .failed i _ invalid => .rejected (.row i invalid)
        | .passed rows =>
          match inspect raw.UniqueAt (List.finRange (n + 1)) with
          | .failed i _ invalid => .rejected (.duplicate i invalid)
          | .passed unique =>
            match inspect raw.ParentValid (List.finRange (n + 1)) with
            | .failed i _ invalid => .rejected (.parent i invalid)
            | .passed parents => .accepted
                ⟨hi, fun i => rows i (List.mem_finRange i),
                  fun i => unique i (List.mem_finRange i),
                  fun i => parents i (List.mem_finRange i)⟩ ⟨hn, he⟩
      else .rejected (.initial hi)
    else .unknown .edges (Nat.lt_of_not_ge he)
  else .unknown .nodes (Nat.lt_of_not_ge hn)

theorem check_accepts_iff (E : Enumerator T) (initial : S) (raw : Candidate S A n)
    (limits : Limits) (within : raw.Within limits) :
    (check E initial raw limits).verdict = .accepted ↔ Nonempty (Accepted E initial raw) := by
  generalize check E initial raw limits = result
  cases result with
  | accepted checked _ => exact ⟨fun _ => ⟨checked⟩, fun _ => rfl⟩
  | rejected witness =>
    constructor
    · intro h; cases h
    · intro h; exact False.elim (witness.not_accepted h)
  | unknown resource exhausted =>
    cases resource with
    | nodes => exact False.elim (Nat.not_lt_of_ge within.1 exhausted)
    | edges => exact False.elim (Nat.not_lt_of_ge within.2 exhausted)

end MinervaOrder.Spine.Checked

/-- info: 'MinervaOrder.Spine.Checked.Accepted.reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Checked.Accepted.reachable

/-- info: 'MinervaOrder.Spine.Checked.Accepted.decoded_reachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Checked.Accepted.decoded_reachable

/-- info: 'MinervaOrder.Spine.Checked.Accepted.paths_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Checked.Accepted.paths_iff

/-- info: 'MinervaOrder.Spine.Checked.Accepted.terminal_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Checked.Accepted.terminal_iff

/-- info: 'MinervaOrder.Spine.Checked.Accepted.outcomes_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Checked.Accepted.outcomes_eq

/-- info: 'MinervaOrder.Spine.Checked.Rejection.not_accepted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Checked.Rejection.not_accepted

/-- info: 'MinervaOrder.Spine.Checked.check_accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Spine.Checked.check_accepts_iff
