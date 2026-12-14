import MinervaOrder.PetriCapacity
import Mathlib.Data.List.Nodup
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option

/-!
# Sharp OR capacity

The visible alphabet is `Option ι`: `some i` is an independent input and
`none` is the gate. Each action has a private once-only permit. One clause
place accumulates inputs and supplies the gate.
-/

namespace MinervaOrder.PetriOr

open PetriNet PetriCapacity

variable {ι : Type*} [DecidableEq ι]

def net (ι : Type*) [DecidableEq ι] : Net (Option (Option ι)) (Option ι) where
  pre p a := match p with
    | none => if a = none then 1 else 0
    | some b => if a = b then 1 else 0
  post p a := match p with
    | none => if a = none then 0 else 1
    | some _ => 0
  initial p := match p with
    | none => 0
    | some _ => 1

/-- No action repeats, and the gate cannot be first. -/
def OrLegal (w : List (Option ι)) : Prop :=
  w.Nodup ∧ w.head? ≠ some none

theorem ordinary : Ordinary (net ι) := by
  intro p a
  cases p <;> simp only [net] <;> split <;> simp

private theorem permit_effect (b : Option ι) (w : List (Option ι)) :
    (w.map (effect (net ι) (some b))).sum = -(w.count b : ℤ) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    by_cases h : a = b
    · subst a
      simp [effect, net]
    · simp [effect, net, h]

private theorem clause_effect (w : List (Option ι)) :
    (w.map (effect (net ι) none)).sum =
      (w.length : ℤ) - 2 * (w.count none : ℤ) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    cases a <;> simp [effect, net] <;> omega

theorem Runs.permit {w : List (Option ι)} {m : Option (Option ι) → ℕ}
    (h : PetriNet.Runs (net ι) (net ι).initial w m) (a : Option ι) :
    m (some a) + w.count a = 1 := by
  have hm := h.marking (some a)
  rw [permit_effect] at hm
  simp only [net] at hm
  omega

theorem Runs.clause {w : List (Option ι)} {m : Option (Option ι) → ℕ}
    (h : PetriNet.Runs (net ι) (net ι).initial w m) :
    m none + 2 * w.count none = w.length := by
  have hm := h.marking none
  rw [clause_effect] at hm
  simp only [net] at hm
  omega

theorem legal_orLegal {w : List (Option ι)} (h : Legal (net ι) w) : OrLegal w := by
  obtain ⟨m, run⟩ := h
  refine ⟨List.nodup_iff_count_le_one.mpr (fun a => ?_), ?_⟩
  · have := Runs.permit run a
    omega
  · cases w with
    | nil => simp
    | cons a w =>
      cases run with
      | cons _ enabled _ =>
        have hc := enabled none
        cases a <;> simp_all [net]

theorem enabled_input {w : List (Option ι)} {m : Option (Option ι) → ℕ}
    (run : PetriNet.Runs (net ι) (net ι).initial w m) (i : ι)
    (fresh : some i ∉ w) : Enabled (net ι) m (some i) := by
  have permit := Runs.permit run (some i)
  have count : w.count (some i) = 0 := List.count_eq_zero.mpr fresh
  intro p
  cases p with
  | none => simp [net]
  | some a =>
    by_cases h : some i = a
    · subst a
      simpa [net] using (show 1 ≤ m (some (some i)) by omega)
    · simp [net, h]

theorem enabled_gate {w : List (Option ι)} {m : Option (Option ι) → ℕ}
    (run : PetriNet.Runs (net ι) (net ι).initial w m)
    (fresh : none ∉ w) (nonempty : w ≠ []) : Enabled (net ι) m none := by
  have permit := Runs.permit run none
  have clause := Runs.clause run
  have count : w.count none = 0 := List.count_eq_zero.mpr fresh
  have length : 0 < w.length := List.length_pos_iff.mpr nonempty
  intro p
  cases p with
  | none => change 1 ≤ m none; omega
  | some a =>
    cases a with
    | none => change 1 ≤ m (some none); omega
    | some i => simp [net]

theorem orLegal_legal {w : List (Option ι)} (h : OrLegal w) : Legal (net ι) w := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨_, .nil _⟩
  | append_singleton w a ih =>
    have nodup := List.nodup_append.mp h.1
    have fresh : a ∉ w := by
      intro ha
      exact nodup.2.2 a ha a (by simp) rfl
    have admissible : OrLegal w := by
      refine ⟨nodup.1, ?_⟩
      cases w with
      | nil => simp
      | cons b rest => exact h.2
    obtain ⟨m, run⟩ := ih admissible
    have enabled : Enabled (net ι) m a := by
      cases a with
      | some i => exact enabled_input run i fresh
      | none =>
        apply enabled_gate run fresh
        intro empty
        subst w
        exact h.2 rfl
    exact ⟨_, run.append (.cons a enabled (.nil _))⟩

/-- Equality of complete prefix languages on the original transition identities. -/
theorem exact_language (w : List (Option ι)) : Legal (net ι) w ↔ OrLegal w :=
  ⟨legal_orLegal, orLegal_legal⟩

theorem bounded [Fintype ι] (positive : 0 < Fintype.card ι) :
    Bounded (net ι) (Fintype.card ι) := by
  rintro m ⟨w, run⟩ p
  cases p with
  | some a =>
    have := Runs.permit run a
    omega
  | none =>
    have clause := Runs.clause run
    have nodup := (legal_orLegal ⟨m, run⟩).1
    by_cases gate : none ∈ w
    · have length := nodup.length_le_card
      have count := List.count_pos_iff.mpr gate
      simp only [Fintype.card_option] at length
      omega
    · have extended : (none :: w).Nodup := List.nodup_cons.mpr ⟨gate, nodup⟩
      have length := extended.length_le_card
      simp only [List.length_cons, Fintype.card_option] at length
      omega

omit [DecidableEq ι] in
/-- The lower bound quantifies over every exact weighted realization. -/
theorem capacity_lower [Fintype ι] {P : Type*} {N : Net P (Option ι)}
    (exact : ∀ w, Legal N w ↔ OrLegal w) {b : ℕ} (bound : Bounded N b) :
    Fintype.card ι ≤ b := by
  classical
  let inputs : List (Option ι) := (Finset.univ.toList : List ι).map some
  have inputs_spec : OrLegal inputs := by
    constructor
    · exact (Finset.nodup_toList _).map (Option.some_injective ι)
    · change ((Finset.univ.toList : List ι).map some).head? ≠ some none
      cases (Finset.univ.toList : List ι) <;> simp
  have certificate : Alternatives N inputs none := by
    constructor
    · intro legal
      have spec := (exact [none]).mp legal
      exact spec.2 rfl
    · intro a ha
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp ha
      apply (exact [some i, none]).mpr
      simp [OrLegal]
    · exact (exact inputs).mpr inputs_spec
  have lower := certificate.capacity_le bound
  simpa [inputs] using lower

/-- Every positive input cardinality has an exact ordinary realization of optimal capacity. -/
theorem sharp_capacity [Fintype ι] (positive : 0 < Fintype.card ι) :
    Ordinary (net ι) ∧ (∀ w, Legal (net ι) w ↔ OrLegal w) ∧
      Bounded (net ι) (Fintype.card ι) ∧
      ∀ b, Bounded (net ι) b → Fintype.card ι ≤ b :=
  ⟨ordinary, exact_language, bounded positive,
    fun _ bound => capacity_lower exact_language bound⟩

theorem no_safe_or {P : Type*} {N : Net P (Option (Fin 2))}
    (exact : ∀ w, Legal N w ↔ OrLegal w) : ¬Safe N := by
  intro safe
  have lower := capacity_lower exact safe
  simp at lower

/-- info: 'MinervaOrder.PetriOr.ordinary' depends on axioms: [propext] -/
#guard_msgs in
#print axioms MinervaOrder.PetriOr.ordinary
/-- info: 'MinervaOrder.PetriOr.Runs.permit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriOr.Runs.permit
/-- info: 'MinervaOrder.PetriOr.Runs.clause' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriOr.Runs.clause
/-- info: 'MinervaOrder.PetriOr.legal_orLegal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriOr.legal_orLegal
/-- info: 'MinervaOrder.PetriOr.enabled_input' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriOr.enabled_input
/-- info: 'MinervaOrder.PetriOr.enabled_gate' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriOr.enabled_gate
/-- info: 'MinervaOrder.PetriOr.orLegal_legal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriOr.orLegal_legal
/-- info: 'MinervaOrder.PetriOr.exact_language' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriOr.exact_language
/-- info: 'MinervaOrder.PetriOr.bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriOr.bounded
/-- info: 'MinervaOrder.PetriOr.capacity_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriOr.capacity_lower
/-- info: 'MinervaOrder.PetriOr.sharp_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriOr.sharp_capacity
/-- info: 'MinervaOrder.PetriOr.no_safe_or' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.PetriOr.no_safe_or

end MinervaOrder.PetriOr
