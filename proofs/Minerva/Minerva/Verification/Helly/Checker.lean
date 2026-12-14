import Minerva.Order.PartialAssignment
import Helly.Funs
import ScalarSaturation

set_option warningAsError true

/-! Totality and certificate soundness of the generated checker. -/
namespace Minerva.Verification.Helly
open Minerva.Order.PartialAssignment
open Aeneas Aeneas.Std Result ControlFlow WP
open helly_core

/-- Rust's marker trait supplies no laws or totality proof for its method bodies. -/
structure EqualityLaws {α : Type} [DecidableEq α] (implementation : core.cmp.Eq α) : Prop where
  eq : ∀ a b, implementation.partialEqInst.eq a b = ok (decide (a = b))
  ne : ∀ a b, implementation.partialEqInst.ne a b = ok (decide (a ≠ b))

variable {K V : Type} [DecidableEq K] [DecidableEq V]

abbrev Bindings (K V : Type) := Slice (assignment.Binding K V)

def AgreesBefore (xs : Bindings K V) (left right : Nat) : Prop :=
  ∀ i j (hi : i < xs.val.length) (hj : j < xs.val.length),
    i < j → (i < left ∨ (i = left ∧ j < right)) →
      xs.val[i].key = xs.val[j].key → xs.val[i].value = xs.val[j].value

def DecisionSound (xs : Bindings K V) (decision : assignment.Decision) : Prop :=
  match decision with
  | .Agreement => AgreesBefore xs xs.val.length 0
  | .Conflict left right =>
      ∃ (hl : left.val < xs.val.length) (hr : right.val < xs.val.length),
        left.val < right.val ∧ xs.val[left.val].key = xs.val[right.val].key ∧
          xs.val[left.val].value ≠ xs.val[right.val].value
  | .Exhausted => True

/-- Every run terminates; success and conflict both carry evidence about the input. -/
theorem scan_sound (keyEq : core.cmp.Eq K) (valueEq : core.cmp.Eq V)
    (keyLaws : EqualityLaws keyEq) (valueLaws : EqualityLaws valueEq)
    (xs : Bindings K V) (budget : Std.Usize) :
    ∃ result, assignment.scan keyEq valueEq xs budget = ok result ∧
      result.2.val ≤ budget.val ∧ DecisionSound xs result.1 ∧
        (result.1 = .Exhausted → result.2.val = 0) := by
  let inv := fun p : Std.Usize × Std.Usize × Std.Usize =>
    p.2.1.val ≤ xs.val.length ∧
    (p.2.1.val < xs.val.length → p.2.1.val < p.2.2.val) ∧
    p.1.val ≤ budget.val ∧ AgreesBefore xs p.2.1.val p.2.2.val
  apply spec_imp_exists
  apply loop.spec_decr_nat (inv := inv)
    (measure := fun p => xs.val.length - p.2.1.val + p.1.val)
  · rintro ⟨remaining, left, right⟩ ⟨hl, horder, hb, hp⟩
    dsimp at hl horder hb hp ⊢
    unfold assignment.scan_loop.body
    by_cases hleft : left.val < xs.val.length
    · have hl' : left < Slice.len xs := by simpa using hleft
      simp only [hl', if_pos]
      by_cases hright : xs.val.length ≤ right.val
      · have hr' : right ≥ Slice.len xs := by simpa using hright
        simp only [hr', if_pos]
        have hbound := Slice.length_ineq xs
        obtain ⟨next, hn, hnv⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := left) (y := 1#usize) (by scalar_tac))
        have hnval : next.val = left.val + 1 := by simpa using hnv
        rw [hn]
        simp only [bind_tc_ok, lift, spec_ok]
        have hsat := MinervaExtract.ScalarSaturation.usize_saturating_add_val next 1#usize
        have hsatle : (core.num.Usize.saturating_add next 1#usize).val ≤ next.val + 1 := by
          change (UScalar.saturating_add next 1#usize).val ≤ _
          rw [hsat]
          simp
        refine ⟨⟨by dsimp; omega, ?_, hb, ?_⟩, by omega⟩
        · intro hnext
          change next.val < (UScalar.saturating_add next 1#usize).val
          rw [MinervaExtract.ScalarSaturation.usize_saturating_add_val]
          change next.val < min Std.Usize.max (next.val + 1)
          dsimp at hnext
          omega
        · intro i j hi hj hij hbefore hkey
          apply hp i j hi hj hij _ hkey
          dsimp at hbefore
          omega
      · have hr' : ¬ right ≥ Slice.len xs := by simpa using hright
        simp only [hr', ite_false]
        by_cases hz : remaining = 0#usize
        · simp only [hz, if_pos, spec_ok]
          exact ⟨by simp, trivial, by simp⟩
        · simp only [hz, ite_false]
          have hpos : 0 < remaining.val := by scalar_tac
          obtain ⟨rest, hs, hsv⟩ := spec_imp_exists
            (Std.Usize.sub_spec (x := remaining) (y := 1#usize) (by scalar_tac))
          have hrest : rest.val + 1 = remaining.val := by scalar_tac
          have hrlt : right.val < xs.val.length := by omega
          obtain ⟨a, ha, rfl⟩ := spec_imp_exists (Slice.index_usize_spec xs left hleft)
          obtain ⟨b, hbb, rfl⟩ := spec_imp_exists (Slice.index_usize_spec xs right hrlt)
          rw [hs]
          simp only [bind_tc_ok]
          rw [ha]
          simp only [bind_tc_ok]
          rw [hbb]
          simp only [bind_tc_ok, keyLaws.eq, valueLaws.ne]
          have advance (hagree : xs.val[left.val].key = xs.val[right.val].key →
              xs.val[left.val].value = xs.val[right.val].value) :
              (do let next ← right + 1#usize
                  (ok (cont (rest, left, next)) : Result
                    (ControlFlow (Std.Usize × Std.Usize × Std.Usize)
                      (assignment.Decision × Std.Usize)))) ⦃ r =>
                match r with
                | .done y => y.2.val ≤ budget.val ∧ DecisionSound xs y.1 ∧
                    (y.1 = .Exhausted → y.2.val = 0)
                | .cont p => inv p ∧
                    xs.val.length - p.2.1.val + p.1.val <
                      xs.val.length - left.val + remaining.val ⦄ := by
            have hbound := Slice.length_ineq xs
            obtain ⟨next, hn, hnv⟩ := spec_imp_exists
              (Std.Usize.add_spec (x := right) (y := 1#usize) (by scalar_tac))
            have hnval : next.val = right.val + 1 := by simpa using hnv
            rw [hn]
            simp only [bind_tc_ok, spec_ok]
            refine ⟨⟨hl, by dsimp; omega, by dsimp; omega, ?_⟩, by omega⟩
            intro i j hi hj hij hbefore hkey
            by_cases old : i < left.val ∨ (i = left.val ∧ j < right.val)
            · exact hp i j hi hj hij old hkey
            · have hi' : i = left.val := by dsimp at hbefore; omega
              have hj' : j = right.val := by dsimp at hbefore; omega
              subst i
              subst j
              exact hagree hkey
          split
          · rename_i hk
            have hkey : xs.val[left.val].key = xs.val[right.val].key := of_decide_eq_true hk
            split
            · rename_i hv
              have hne : xs.val[left.val].value ≠ xs.val[right.val].value := of_decide_eq_true hv
              simp only [spec_ok]
              exact ⟨by omega, ⟨hleft, hrlt, horder hleft, hkey, hne⟩,
                by intro h; cases h⟩
            · rename_i hv
              have heq : xs.val[left.val].value = xs.val[right.val].value := by
                by_contra hne
                exact hv (decide_eq_true hne)
              convert advance (fun _ => heq) using 1
              funext r
              cases r <;> rfl
          · rename_i hk
            have hne : xs.val[left.val].key ≠ xs.val[right.val].key := by
              intro heq
              exact hk (decide_eq_true heq)
            convert advance (fun h => (hne h).elim) using 1
            funext r
            cases r <;> rfl
    · have hl' : ¬ left < Slice.len xs := by simpa using hleft
      simp only [hl', ite_false, spec_ok]
      refine ⟨hb, ?_, by intro h; cases h⟩
      intro i j hi hj hij _ hk
      exact hp i j hi hj hij (Or.inl (by omega)) hk
  · refine ⟨by simp, by simp, by simp, ?_⟩
    intro i j hi hj hij hbefore
    simp at hbefore
    omega

/-- A single binding denotes its cylinder of extending partial assignments. -/
def atom (binding : assignment.Binding K V) (key : K) : Option V :=
  if key = binding.key then some binding.value else none

omit [DecidableEq V] in
private theorem atom_some (binding : assignment.Binding K V) (key : K) (value : V)
    (h : atom binding key = some value) : key = binding.key ∧ value = binding.value := by
  unfold atom at h
  split at h
  · exact ⟨‹_›, (Option.some.inj h).symm⟩
  · cases h

omit [DecidableEq V] in
/-- The scan's pair invariant supplies the hypotheses of the semantic Helly theorem. -/
theorem agreement_joint (xs : Bindings K V) (agrees : AgreesBefore xs xs.val.length 0) :
    ∃ joint, ∀ i : Fin xs.val.length, Extends joint (atom xs.val[i.val]) := by
  apply (compatible_iff_joint (fun i : Fin xs.val.length => atom xs.val[i.val])).mp
  intro i j key v w hv hw
  obtain ⟨hki, hvi⟩ := atom_some _ _ _ hv
  obtain ⟨hkj, hwj⟩ := atom_some _ _ _ hw
  have hkey := hki.symm.trans hkj
  rw [hvi, hwj]
  rcases lt_trichotomy i.val j.val with hij | hij | hij
  · exact agrees i.val j.val i.isLt j.isLt hij (Or.inl i.isLt) hkey
  · cases Fin.ext hij
    rfl
  · exact (agrees j.val i.val j.isLt i.isLt hij (Or.inl j.isLt) hkey.symm).symm

omit [DecidableEq V] in
/-- Conflict rules out a common extension of the entire retained subject. -/
theorem conflict_no_joint (xs : Bindings K V) (left right : Std.Usize)
    (conflict : DecisionSound xs (.Conflict left right)) :
    ¬ ∃ joint, ∀ i : Fin xs.val.length, Extends joint (atom xs.val[i.val]) := by
  obtain ⟨hl, hr, _, hkey, hne⟩ := conflict
  rintro ⟨joint, hExtends⟩
  have ha := hExtends ⟨left.val, hl⟩ xs.val[left.val].key xs.val[left.val].value
    (by simp [atom])
  have hb := hExtends ⟨right.val, hr⟩ xs.val[left.val].key xs.val[right.val].value
    (by simp [atom, hkey])
  exact hne (Option.some.inj (ha.symm.trans hb))

/-- The public result retains its exact subject and separates refusal from conflict. -/
def ReportSound (xs : Bindings K V) (report : assignment.Report K V) : Prop :=
  match report.outcome with
  | .Agreement evidence => evidence.bindings = xs ∧
      ∃ joint, ∀ i : Fin xs.val.length, Extends joint (atom xs.val[i.val])
  | .Conflict evidence => evidence.bindings = xs ∧
      DecisionSound xs (.Conflict evidence.left evidence.right) ∧
      ¬ ∃ joint, ∀ i : Fin xs.val.length, Extends joint (atom xs.val[i.val])
  | .Exhausted => report.remaining.val = 0

/-- Evidence is obtained from the actual generated caller, not arbitrary Lean records. -/
theorem check_generic_sound (keyEq : core.cmp.Eq K) (valueEq : core.cmp.Eq V)
    (keyLaws : EqualityLaws keyEq) (valueLaws : EqualityLaws valueEq)
    (xs : Bindings K V) (budget : Std.Usize) :
    ∃ report, assignment.check keyEq valueEq xs budget = ok report ∧
      report.remaining.val ≤ budget.val ∧ ReportSound xs report := by
  obtain ⟨⟨decision, remaining⟩, hrun, hbound, hsound, hexhausted⟩ :=
    scan_sound keyEq valueEq keyLaws valueLaws xs budget
  unfold assignment.check
  rw [hrun]
  simp only [bind_tc_ok]
  cases decision with
  | Agreement => exact ⟨_, rfl, hbound, rfl, agreement_joint xs hsound⟩
  | Conflict left right =>
      exact ⟨_, rfl, hbound, rfl, hsound, conflict_no_joint xs left right hsound⟩
  | Exhausted => exact ⟨_, rfl, hbound, hexhausted rfl⟩

/-- The concrete extraction entry point discharges the equality obligations. -/
theorem u64_equality_laws : EqualityLaws core.cmp.EqU64 := by
  constructor <;> intros <;> rfl

theorem check_sound (xs : Bindings Std.U64 Std.U64) (budget : Std.Usize) :
    ∃ report, helly_core.check xs budget = ok report ∧
      report.remaining.val ≤ budget.val ∧ ReportSound xs report :=
  check_generic_sound core.cmp.EqU64 core.cmp.EqU64
    u64_equality_laws u64_equality_laws xs budget

end Minerva.Verification.Helly

/-- info: 'Minerva.Verification.Helly.scan_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.scan_sound
/-- info: 'Minerva.Verification.Helly.agreement_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.agreement_joint
/-- info: 'Minerva.Verification.Helly.check_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.check_sound

/-- info: 'Minerva.Verification.Helly.check_generic_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.check_generic_sound
/-- info: 'Minerva.Verification.Helly.u64_equality_laws' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.u64_equality_laws

/-- info: 'Minerva.Verification.Helly.conflict_no_joint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.Helly.conflict_no_joint
