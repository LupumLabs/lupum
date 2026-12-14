import Petri.Tokens

/-! Total dense traversal under the row widths established by net validation. -/

namespace Petri

open Aeneas Aeneas.Std Result ControlFlow WP
open minerva.metis.petri

def count (row : Slice Std.U64) (place : ℕ) : ℕ :=
  (row.val[place]?.getD 0#u64).val

def Available (marking pre : Slice Std.U64) : Prop :=
  ∀ place, place < marking.val.length → count pre place ≤ count marking place

def balance (marking pre post : Slice Std.U64) (place : ℕ) : ℕ :=
  count marking place - count pre place + count post place

private theorem count_eq (row : Slice Std.U64) (place : ℕ)
    (h : place < row.val.length) : count row place = row.val[place].val := by
  simp [count, List.getElem?_eq_getElem h]

private theorem index_eq (row : Slice Std.U64) (place : Std.Usize)
    (h : place.val < row.val.length) :
    Slice.index_usize row place = ok row.val[place.val] := by
  obtain ⟨value, hv, rfl⟩ := spec_imp_exists (Slice.index_usize_spec row place h)
  exact hv

theorem enabled_spec (marking pre : Slice Std.U64)
    (width : pre.val.length = marking.val.length) :
    ∃ result, firing.enabled marking pre = ok result ∧
      (result = true ↔ Available marking pre) := by
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (measure := fun place : Std.Usize => marking.val.length - place.val)
    (inv := fun place => place.val ≤ marking.val.length ∧
      ∀ i, i < place.val → count pre i ≤ count marking i)
  · intro place ⟨hplace, hprefix⟩
    unfold firing.enabled_loop.body
    by_cases hlt : place.val < marking.val.length
    · have hi : place < Slice.len marking := by simpa using hlt
      have hp : place.val < pre.val.length := by omega
      simp only [hi, if_pos]
      rw [index_eq marking place hlt]
      simp only [bind_tc_ok]
      erw [index_eq pre place hp]
      simp only [bind_tc_ok]
      obtain ⟨result, hr, hs⟩ := check_spec marking.val[place.val] pre.val[place.val]
      erw [hr]
      simp only [bind_tc_ok]
      cases result with
      | none =>
        simp only [core.option.Option.is_none]
        have hn : ¬Available marking pre := by
          intro h
          have h := h place.val hlt
          rw [count_eq pre _ hp, count_eq marking _ hlt] at h
          omega
        simp [hn]
      | some consumed =>
        simp only [core.option.Option.is_none]
        have bound := marking.property
        obtain ⟨next, hn, hv⟩ := spec_imp_exists
          (Std.Usize.add_spec (x := place) (y := 1#usize) (by scalar_tac))
        rw [hn]
        simp only [bind_tc_ok]
        have hv' : next.val = place.val + 1 := by simpa using hv
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        intro i hi
        by_cases he : i = place.val
        · subst i
          rw [count_eq pre _ hp, count_eq marking _ hlt]
          exact hs.1
        · exact hprefix i (by omega)
    · have hi : ¬place < Slice.len marking := by simpa using hlt
      simp only [hi]
      exact ⟨fun _ i hi => hprefix i (by omega), fun _ => rfl⟩
  · exact ⟨by simp, fun _ h => False.elim (by simp at h)⟩

private theorem count_set (row : Slice Std.U64) (place : Std.Usize) (value : Std.U64)
    (h : place.val < row.val.length) (i : ℕ) :
    count (row.set place value) i = if i = place.val then value.val else count row i := by
  by_cases he : i = place.val
  · subst i; simp [count, Slice.set_val_eq, h]
  · simp [count, Slice.set_val_eq, he, Ne.symm he]

structure WrittenPrefix (marking pre post scratch candidate : Slice Std.U64)
    (places : ℕ) : Prop where
  width : candidate.val.length = marking.val.length
  before : ∀ i, i < places → count candidate i = balance marking pre post i
  after : ∀ i, places ≤ i → count candidate i = count scratch i

def FiringResult (marking pre post scratch : Slice Std.U64)
    (result : core.result.Result Unit execution.PetriSelectionError × Slice Std.U64) : Prop :=
  match result.1 with
  | .Ok () => WrittenPrefix marking pre post scratch result.2 marking.val.length
  | .Err (.Overflow place) => place.val < marking.val.length ∧
      U64.max < balance marking pre post place.val ∧
      WrittenPrefix marking pre post scratch result.2 place.val
  | .Err _ => False

theorem prepare_loop_spec (marking pre post scratch : Slice Std.U64)
    (preWidth : pre.val.length = marking.val.length)
    (postWidth : post.val.length = marking.val.length)
    (scratchWidth : scratch.val.length = marking.val.length)
    (available : Available marking pre) :
    ∃ result, firing.prepare_loop marking pre post scratch 0#usize = ok result ∧
      FiringResult marking pre post scratch result := by
  apply spec_imp_exists
  apply loop.spec_decr_nat
    (measure := fun pair : Slice Std.U64 × Std.Usize => marking.val.length - pair.2.val)
    (inv := fun pair => pair.2.val ≤ marking.val.length ∧
      WrittenPrefix marking pre post scratch pair.1 pair.2.val)
  · rintro ⟨candidate, place⟩ ⟨hplace, written⟩
    dsimp only at hplace written
    unfold firing.prepare_loop.body
    by_cases hlt : place.val < marking.val.length
    · have hi : place < Slice.len marking := by simpa using hlt
      have hp : place.val < pre.val.length := by omega
      have ho : place.val < post.val.length := by omega
      simp only [hi, if_pos]
      rw [index_eq marking place hlt]
      simp only [bind_tc_ok]
      erw [index_eq pre place hp]
      simp only [bind_tc_ok]
      obtain ⟨result, hr, hs⟩ := check_spec marking.val[place.val] pre.val[place.val]
      erw [hr]
      simp only [bind_tc_ok]
      have enabled := available place.val hlt
      rw [count_eq pre _ hp, count_eq marking _ hlt] at enabled
      cases result with
      | none => omega
      | some consumed =>
        erw [index_eq post place ho]
        simp only [bind_tc_ok]
        obtain ⟨result, hr, produced⟩ := produce_spec consumed post.val[place.val]
        erw [hr]
        simp only [bind_tc_ok]
        have expected : balance marking pre post place.val = consumed.val + post.val[place.val].val := by
          simp only [balance, count_eq marking _ hlt, count_eq pre _ hp, count_eq post _ ho]
          omega
        cases result with
        | none =>
          simp only [spec_ok, FiringResult]
          exact ⟨hlt, by omega, written⟩
        | some value =>
          dsimp only
          have hc : place.val < candidate.val.length := by rw [written.width]; exact hlt
          obtain ⟨next, hn, rfl⟩ := spec_imp_exists (Slice.update_spec candidate place value hc)
          erw [hn]
          simp only [bind_tc_ok]
          have bound := marking.property
          obtain ⟨nextPlace, hn, hv⟩ := spec_imp_exists
            (Std.Usize.add_spec (x := place) (y := 1#usize) (by scalar_tac))
          rw [hn]
          simp only [bind_tc_ok, spec_ok]
          have hv' : nextPlace.val = place.val + 1 := by simpa using hv
          refine ⟨⟨by omega, ⟨by simpa using written.width, ?_, ?_⟩⟩, by omega⟩
          · intro i hi
            rw [count_set candidate place value hc i]
            by_cases he : i = place.val
            · subst i; simp only [ite_true]; omega
            · rw [if_neg he]; exact written.before i (by omega)
          · intro i hi
            rw [count_set candidate place value hc i, if_neg (by omega)]
            exact written.after i (by omega)
    · have hi : ¬place < Slice.len marking := by simpa using hlt
      simp only [hi, if_false, spec_ok, FiringResult]
      have he : place.val = marking.val.length := by omega
      simpa only [he] using written
  · exact ⟨by simp, ⟨scratchWidth, fun _ h => False.elim (by simp at h), fun _ _ => rfl⟩⟩

theorem prepare_spec (marking pre post scratch : Slice Std.U64) (remaining : Std.U64)
    (preWidth : pre.val.length = marking.val.length)
    (postWidth : post.val.length = marking.val.length)
    (scratchWidth : scratch.val.length = marking.val.length) :
    ∃ result, firing.prepare marking pre post remaining scratch = ok result ∧
      (¬Available marking pre → result = (.Err .Disabled, scratch)) ∧
      (Available marking pre → remaining = 0#u64 → result = (.Err .Budget, scratch)) ∧
      (Available marking pre → remaining ≠ 0#u64 → FiringResult marking pre post scratch result) := by
  obtain ⟨enabled, he, hi⟩ := enabled_spec marking pre preWidth
  cases enabled with
  | false =>
    have hn : ¬Available marking pre := by simpa using hi
    exact ⟨(.Err .Disabled, scratch), by simp [firing.prepare, he, bind_tc_ok],
      fun _ => rfl, fun h => (hn h).elim, fun h => (hn h).elim⟩
  | true =>
    have available := hi.mp rfl
    by_cases budget : remaining = 0#u64
    · exact ⟨(.Err .Budget, scratch), by simp [firing.prepare, he, bind_tc_ok, budget],
        fun h => (h available).elim, fun _ _ => rfl, fun _ h => (h budget).elim⟩
    · obtain ⟨result, hr, hs⟩ := prepare_loop_spec marking pre post scratch
        preWidth postWidth scratchWidth available
      exact ⟨result, by simp [firing.prepare, he, bind_tc_ok, budget, hr],
        fun h => (h available).elim, fun _ h => (budget h).elim, fun _ _ => hs⟩

private theorem count_le (row : Slice Std.U64) (place : ℕ) : count row place ≤ U64.max := by
  have bound := (row.val[place]?.getD 0#u64).hBounds
  unfold count
  scalar_tac

theorem WrittenPrefix.representable {marking pre post scratch candidate : Slice Std.U64}
    {places : ℕ} (written : WrittenPrefix marking pre post scratch candidate places)
    (i : ℕ) (hi : i < places) : balance marking pre post i ≤ U64.max := by
  rw [← written.before i hi]
  exact count_le candidate i

theorem prepare_success (marking pre post scratch : Slice Std.U64) (remaining : Std.U64)
    (preWidth : pre.val.length = marking.val.length)
    (postWidth : post.val.length = marking.val.length)
    (scratchWidth : scratch.val.length = marking.val.length)
    (available : Available marking pre) (budget : remaining ≠ 0#u64)
    (fits : ∀ i, i < marking.val.length → balance marking pre post i ≤ U64.max) :
    ∃ next, firing.prepare marking pre post remaining scratch = ok (.Ok (), next) ∧
      WrittenPrefix marking pre post scratch next marking.val.length := by
  obtain ⟨⟨result, next⟩, hr, disabled, exhausted, hs⟩ := prepare_spec marking pre post scratch remaining
    preWidth postWidth scratchWidth
  have resultSpec := hs available budget
  clear hs disabled exhausted
  cases result with
  | Ok _ => exact ⟨next, hr, resultSpec⟩
  | Err error =>
    cases error <;> simp only [FiringResult] at resultSpec
    case Overflow place => have := fits place.val resultSpec.1; omega

theorem prepare_overflow_first (marking pre post scratch next : Slice Std.U64)
    (remaining : Std.U64) (place : Std.Usize)
    (preWidth : pre.val.length = marking.val.length)
    (postWidth : post.val.length = marking.val.length)
    (scratchWidth : scratch.val.length = marking.val.length)
    (returned : firing.prepare marking pre post remaining scratch = ok (.Err (.Overflow place), next)) :
    Available marking pre ∧ remaining ≠ 0#u64 ∧ place.val < marking.val.length ∧
      U64.max < balance marking pre post place.val ∧
      (∀ i, i < place.val → balance marking pre post i ≤ U64.max) ∧
      WrittenPrefix marking pre post scratch next place.val := by
  obtain ⟨result, hr, disabled, exhausted, prepared⟩ := prepare_spec marking pre post scratch remaining
    preWidth postWidth scratchWidth
  have he : result = (.Err (.Overflow place), next) := by rw [returned] at hr; exact (ok.inj hr).symm
  subst result
  have available : Available marking pre := by
    by_contra hn
    have := disabled hn
    simp at this
  have budget : remaining ≠ 0#u64 := by
    intro hz
    have := exhausted available hz
    simp at this
  obtain ⟨hlt, hover, written⟩ := prepared available budget
  exact ⟨available, budget, hlt, hover, written.representable, written⟩

theorem prepare_success_spec (marking pre post scratch next : Slice Std.U64)
    (remaining : Std.U64)
    (preWidth : pre.val.length = marking.val.length)
    (postWidth : post.val.length = marking.val.length)
    (scratchWidth : scratch.val.length = marking.val.length)
    (returned : firing.prepare marking pre post remaining scratch = ok (.Ok (), next)) :
    Available marking pre ∧ remaining ≠ 0#u64 ∧
      WrittenPrefix marking pre post scratch next marking.val.length := by
  obtain ⟨result, hr, disabled, exhausted, prepared⟩ := prepare_spec marking pre post scratch remaining
    preWidth postWidth scratchWidth
  have he : result = (.Ok (), next) := by rw [returned] at hr; exact (ok.inj hr).symm
  subst result
  have available : Available marking pre := by
    by_contra hn
    have := disabled hn
    simp at this
  have budget : remaining ≠ 0#u64 := by
    intro hz
    have := exhausted available hz
    simp at this
  exact ⟨available, budget, prepared available budget⟩

theorem prepare_success_iff (marking pre post scratch : Slice Std.U64) (remaining : Std.U64)
    (preWidth : pre.val.length = marking.val.length)
    (postWidth : post.val.length = marking.val.length)
    (scratchWidth : scratch.val.length = marking.val.length) :
    (∃ next, firing.prepare marking pre post remaining scratch = ok (.Ok (), next)) ↔
      Available marking pre ∧ remaining ≠ 0#u64 ∧
      ∀ i, i < marking.val.length → balance marking pre post i ≤ U64.max := by
  constructor
  · rintro ⟨next, returned⟩
    obtain ⟨available, budget, written⟩ := prepare_success_spec marking pre post scratch next remaining
      preWidth postWidth scratchWidth returned
    exact ⟨available, budget, written.representable⟩
  · rintro ⟨available, budget, fits⟩
    obtain ⟨next, returned, _⟩ := prepare_success marking pre post scratch remaining
      preWidth postWidth scratchWidth available budget fits
    exact ⟨next, returned⟩

end Petri

/-- info: 'Petri.enabled_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.enabled_spec

/-- info: 'Petri.prepare_loop_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.prepare_loop_spec

/-- info: 'Petri.prepare_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.prepare_spec

/-- info: 'Petri.WrittenPrefix.representable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.WrittenPrefix.representable

/-- info: 'Petri.prepare_success' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.prepare_success

/-- info: 'Petri.prepare_overflow_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.prepare_overflow_first

/-- info: 'Petri.prepare_success_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.prepare_success_spec

/-- info: 'Petri.prepare_success_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Petri.prepare_success_iff
