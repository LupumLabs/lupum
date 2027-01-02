import Anna.Steps
import Anna.Syntax

/-! A strict prefix of a bounded compact JSON object, with no trailing bytes. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP ControlFlow
open anna.json anna.prefix Anna.Paths Anna.Search Anna.Stack Anna.Grammar
open Anna.Numbers Anna.Atoms Anna.Strings Anna.Steps

namespace Anna.Objects

private theorem run (input : Slice Std.U8) (state : Open) (w : Want) (i : Std.Usize)
    {a : Bool} {s : List Bool} (tracks : Tracks state (a :: s)) (le : i.val ≤ input.val.length)
    (init : Strict Object input.val ↔ Strict (Rest (a :: s) w) (input.val.drop i.val)) :
    ∃ b, is_open_object_loop input state w i = ok b ∧ (b = true ↔ Strict Object input.val) := by
  let inv := fun st : Open × Want × Std.Usize =>
    st.2.2.val ≤ input.val.length ∧ ∃ head tail, Tracks st.1 (head :: tail) ∧
      (Strict Object input.val ↔ Strict (Rest (head :: tail) st.2.1) (input.val.drop st.2.2.val))
  suffices result : is_open_object_loop input state w i ⦃ b => b = true ↔ Strict Object input.val ⦄
      from spec_imp_exists result
  unfold is_open_object_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun st => input.val.length - st.2.2.val)
  · rintro ⟨current, want, j⟩ ⟨bound, top, stack, tr, start⟩
    change j.val ≤ input.val.length at bound
    change Tracks current (top :: stack) at tr
    change Strict Object input.val ↔ Strict (Rest (top :: stack) want) (input.val.drop j.val) at start
    simp only [is_open_object_loop.body]
    by_cases more : j < input.len
    · obtain ⟨sub, slice, rest⟩ := remaining input j bound
      obtain ⟨r, next, step, trans⟩ := step_exact tr want sub
      rw [rest] at trans
      simp only [more, ite_true, slice, step, bind_tc_ok]
      cases r with
      | Err e =>
        cases e with
        | Cut =>
          apply (spec_ok _).mpr
          exact ⟨fun _ => start.mpr trans.2, fun _ => rfl⟩
        | Foreign =>
          apply (spec_ok _).mpr
          exact ⟨by simp, fun good => (trans.2 (start.mp good)).elim⟩
      | Ok pair =>
        obtain ⟨w', n⟩ := pair
        obtain ⟨positive, safe, list, track, empty, exact_⟩ := trans
        rw [List.length_drop] at safe
        rw [List.drop_drop] at exact_
        change spec (if next.depth = 0#u32 then ok (ControlFlow.done false) else do
          let p ← j + n
          ok (cont (next, w', p))) _
        cases list with
        | nil =>
          have zero : next.depth = 0#u32 := (UScalar.eq_equiv _ _).mpr track.2.1
          have no := Grammar.done (input.val.drop (j.val + n.val))
          rw [empty rfl] at exact_
          simp only [zero, ite_true, spec_ok]
          exact ⟨by simp, fun good => (no (exact_.mp (start.mp good))).elim⟩
        | cons b rest =>
          have ne : next.depth ≠ 0#u32 := by simp [track.2.1]
          have enough : j.val + n.val ≤ input.val.length := by omega
          obtain ⟨p, add, pv⟩ := spec_imp_exists
            (UScalar.add_spec (x := j) (y := n) (by scalar_tac))
          simp only [ne, ite_false, add, bind_tc_ok, spec_ok]
          refine ⟨⟨by change p.val ≤ input.val.length; omega, b, rest, track, ?_⟩, by omega⟩
          simpa only [pv] using start.trans exact_
    · have last : input.val.length ≤ j.val := by simpa using more
      rw [List.drop_eq_nil_of_le last] at start
      simp only [more, ite_false, spec_ok]
      exact (iff_true_intro (start.mpr (live top stack want))).symm
  · exact ⟨le, a, s, tracks, init⟩

theorem object_exact (input : Slice Std.U8) :
    ∃ b, is_open_object input = ok b ∧ (b = true ↔ Strict Object input.val) := by
  simp only [is_open_object, core.slice.Slice.is_empty, bind_tc_ok, decide_eq_true_eq]
  cases eq : input.val with
  | nil =>
    have no : input.length = 0 := by simp [Slice.length, eq]
    simp only [no, ite_true]
    have obj : Object [123#u8, 125#u8] := ⟨rfl, .close (.inr (.inl rfl)) .done⟩
    exact ⟨true, rfl, fun _ => ⟨_, obj, List.nil_prefix, by simp⟩, fun _ => rfl⟩
  | cons b xs =>
    have ne : input.length ≠ 0 := by simp [Slice.length, eq]
    have pos : 0 < input.val.length := by simp [eq]
    obtain ⟨c, read, val⟩ := spec_imp_exists (input.index_usize_spec 0#usize pos)
    have same : c = b := by simp [val, eq]
    rw [same] at read
    simp only [ne, ite_false, read, bind_tc_ok, bne_iff_ne]
    by_cases brace : b = 123#u8
    · obtain ⟨s, new, tr⟩ := empty_exact
      obtain ⟨t, push, track⟩ := push_exact tr false (by decide)
      simp only [if_neg (not_not.mpr brace), new, push, bind_tc_ok]
      rw [← eq]
      apply run input t .KeyOrEnd 1#usize track pos
      simp [strict_iff, eq, brace, Object]
    simp only [if_pos brace]
    refine ⟨false, rfl, by simp, ?_⟩
    simp [strict_iff, Object, brace]

/-- info: 'Anna.Objects.object_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms object_exact

def Compatible (opening input : Bytes) : Prop := opening <+: input ∨ input <+: opening

def Starting (opening : Bytes) : Language := fun xs => Object xs ∧ opening <+: xs

/-- Inline string checks make a separate UTF-8 scan redundant for the
    deterministic object grammar. Unions still preflight their input. -/
theorem object_preflight (input : Slice Std.U8) :
    (is_text_so_far input >>= fun valid => if valid then is_open_object input else ok false) =
      is_open_object input := by
  obtain ⟨b, check, text⟩ := Utf8.prefix_exact input
  obtain ⟨v, run, exact_⟩ := object_exact input
  have good (h : v = true) : b = true := by
    obtain ⟨_, whole, ⟨rest, rfl⟩, _⟩ := exact_.mp h
    exact text.mpr ⟨rest, Syntax.object_text whole⟩
  change is_text_so_far input = ok b at check
  simp only [check, run, bind_tc_ok]
  cases b with
  | true => rfl
  | false => cases v with
    | false => rfl
    | true => cases good rfl

/-- info: 'Anna.Objects.object_preflight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms object_preflight

/-- For an arbitrary opening, the bytes in common must agree. The
    opening itself is not validated beyond the end of the input. -/
theorem cut_short_exact (opening input : Slice Std.U8) :
    ∃ b, cut_short opening input = ok b ∧
      (b = true ↔ Compatible opening.val input.val ∧ Strict Object input.val) := by
  obtain ⟨r, call, h⟩ := Prefixes.literal_read opening input
  obtain ⟨v, run, exact_⟩ := object_exact input
  simp only [cut_short, call, bind_tc_ok]
  have yes (okPrefix : Compatible opening.val input.val) :
      ∃ b, is_open_object input = ok b ∧
        (b = true ↔ Compatible opening.val input.val ∧ Strict Object input.val) :=
    ⟨_, run, exact_.trans (and_iff_right okPrefix).symm⟩
  cases r with
  | Ok n =>
    obtain ⟨_, rfl, p, _⟩ := h
    exact yes (.inl p)
  | Err e =>
    cases e with
    | Cut =>
      obtain ⟨_, rfl, p, _⟩ := h
      exact yes (.inr p)
    | Foreign =>
      refine ⟨false, rfl, by simp, ?_⟩
      rintro ⟨p | p, _⟩
      · exact (h.2 ⟨_, rfl, p⟩).elim
      · exact (h.1 ⟨_, rfl, p⟩).elim

/-- info: 'Anna.Objects.cut_short_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cut_short_exact

/-- For an opening that can start an object, acceptance means exactly
    that a nonempty suffix completes an object with this opening. -/
theorem completion_exact (opening input : Slice Std.U8) (valid : Admits Object opening.val) :
    ∃ b, cut_short opening input = ok b ∧
      (b = true ↔ Strict (Starting opening.val) input.val) := by
  obtain ⟨b, run, exact_⟩ := cut_short_exact opening input
  refine ⟨b, run, exact_.trans ?_⟩
  constructor
  · rintro ⟨p, x, whole, pre, lt⟩
    by_cases in_ : opening.val <+: input.val
    · exact ⟨x, ⟨whole, in_.trans pre⟩, pre, lt⟩
    obtain ⟨y, h, q⟩ := valid
    have early := p.resolve_left in_
    have short : input.val.length < opening.val.length := by
      refine lt_of_le_of_ne early.length_le ?_
      intro eq
      exact in_ (by rw [early.eq_of_length eq])
    exact ⟨y, ⟨h, q⟩, early.trans q, lt_of_lt_of_le short q.length_le⟩
  · rintro ⟨x, ⟨whole, start⟩, pre, lt⟩
    exact ⟨comparable start pre, x, whole, pre, lt⟩

/-- info: 'Anna.Objects.completion_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms completion_exact

/-- The root closing brace is final even when extra bytes follow. -/
theorem complete_rejected (opening input : Slice Std.U8) {xs : Bytes}
    (whole : Object xs) (p : xs <+: input.val) : cut_short opening input = ok false := by
  obtain ⟨b, run, exact_⟩ := cut_short_exact opening input
  cases b with
  | false => exact run
  | true => exact (Syntax.no_extension whole p (exact_.mp rfl).2).elim

/-- info: 'Anna.Objects.complete_rejected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms complete_rejected

end Anna.Objects
