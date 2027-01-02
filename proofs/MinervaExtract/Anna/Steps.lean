import Anna.Grammar

/-! A complete transition consumes bytes. An unfinished or invalid
    component returns without modifying the container stack. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open core.result.Result.Insts
open anna.json anna.prefix Anna.Paths Anna.Search Anna.Stack Anna.Grammar
open Anna.Numbers Anna.Atoms Anna.Strings

namespace Anna.Steps

abbrev ReadStep := core.result.Result (Want × Std.Usize) Stop

def Transition (before : Open) (good : Prop) (input : Bytes) (after : Open) : ReadStep → Prop
  | .Ok (w, n) => 0 < n.val ∧ n.val ≤ input.length ∧ ∃ s, Tracks after s ∧
      (s = [] → w = .Next) ∧ (good ↔ Strict (Rest s w) (input.drop n.val))
  | .Err .Cut => after = before ∧ good
  | .Err .Foreign => after = before ∧ ¬good

private theorem one {a : Bool} {s : List Bool} {t : Open} {w : Want}
    {good : Prop} {xs : Bytes} {b : Std.U8} {before : Open}
    (tracks : Tracks t (a :: s)) (iff_ : good ↔ Strict (Rest (a :: s) w) xs) :
    Transition before good (b :: xs) t (.Ok (w, 1#usize)) :=
  ⟨by decide, by simp, _, tracks, by simp, iff_⟩

private theorem closes {a : Bool} {s : List Bool} {state : Open}
    (tracks : Tracks state (a :: s)) {w : Want} {b : Std.U8} (ends : Ends a w b) :
    ∃ t, state.close w b = ok (true, t) ∧ Tracks t s := by
  obtain ⟨allowed, eq⟩ := ends
  have run := pop_exact tracks b
  rw [if_pos eq] at run
  rcases allowed with rfl | rfl | rfl <;> exact run

private theorem stays {a : Bool} {s : List Bool} {state : Open}
    (tracks : Tracks state (a :: s)) {w : Want} {b : Std.U8} (active : ¬ Ends a w b) :
    state.close w b = ok (false, state) := by
  by_cases endable : Endable w
  · have missed : b ≠ closer a := fun eq => active ⟨endable, eq⟩
    have run := pop_exact tracks b
    rw [if_neg missed] at run
    rcases endable with rfl | rfl | rfl <;> exact run
  cases w <;> simp [Endable] at endable <;> rfl

private theorem enters {s : List Bool} {state : Open} (tracks : Tracks state s)
    (array : Bool) (b : Std.U8) (xs : Bytes) :
    ∃ r t, state.enter array = ok (r, t) ∧
      Transition state (s.length < 127 ∧ Strict (Rest (array :: s) (first array)) xs)
        (b :: xs) t r := by
  simp only [Open.enter]
  by_cases fits : s.length < 127
  · obtain ⟨t, run, track⟩ := push_exact tracks array fits
    simp only [run, bind_tc_ok, fits, true_and]
    cases array <;> exact ⟨_, t, rfl, one track Iff.rfl⟩
  · have full := push_full state array (by rw [tracks.2.1]; omega)
    simp only [full, bind_tc_ok]
    exact ⟨_, state, rfl, rfl, fun h => fits h.1⟩

private theorem takes {a : Bool} {s : List Bool} {state : Open} {input : Bytes} {good : Prop} {r : Read}
    (tracks : Tracks state (a :: s)) (w : Want)
    (pos : ∀ n, r = .Ok n → 0 < n.val ∧ n.val ≤ input.length)
    (part : good ↔ Continue (Rest (a :: s) w) input r) :
    ∃ step out, (do
      let cf ← CoreOpsTry.branch r
      match cf with
      | core.ops.control_flow.ControlFlow.Continue n => ok (core.result.Result.Ok (w, n), state)
      | core.ops.control_flow.ControlFlow.Break residual =>
        let err ← CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (Want × Std.Usize) (core.convert.FromSame Stop) residual
        ok (err, state)) = ok (step, out) ∧ Transition state good input out step := by
  cases r with
  | Ok n =>
    obtain ⟨lo, hi⟩ := pos n rfl
    exact ⟨_, state, rfl, lo, hi, _, tracks, by simp, part⟩
  | Err e =>
    cases e with
    | Cut => exact ⟨_, state, rfl, rfl, part.mpr trivial⟩
    | Foreign => exact ⟨_, state, rfl, rfl, part.mp⟩

private theorem key_length {input : Bytes} {n : Std.Usize}
    (read : Reads (Quoted none) input (.Ok n)) : 0 < n.val ∧ n.val ≤ input.length := by
  obtain ⟨(_ | ⟨_, xs⟩), word, pre, size⟩ := read
  · cases word
  have := pre.length_le
  simp only [List.length_cons] at *
  omega

/-- For a pending container, each successful step strictly shortens the
    input and preserves both directions of strict-prefix recognition. -/
theorem step_exact {a : Bool} {s : List Bool} {state : Open} (tracks : Tracks state (a :: s))
    (w : Want) (input : Slice Std.U8) :
    ∃ r t, state.step w input = ok (r, t) ∧
      Transition state (Strict (Rest (a :: s) w) input.val) input.val t r := by
  simp only [Open.step, core.slice.Slice.is_empty, bind_tc_ok, decide_eq_true_eq]
  cases eq : input.val with
  | nil =>
    have no : input.length = 0 := by simp [Slice.length, eq]
    simp only [no, ite_true]
    exact ⟨_, _, rfl, rfl, live a s w⟩
  | cons b xs =>
    have ne : input.length ≠ 0 := by simp [Slice.length, eq]
    have pos : 0 < input.val.length := by simp [eq]
    obtain ⟨c, read, val⟩ := spec_imp_exists (input.index_usize_spec 0#usize pos)
    have same : c = b := by simp [val, eq]
    rw [same] at read
    simp only [ne, ite_false, read, bind_tc_ok]
    by_cases ends : Ends a w b
    · obtain ⟨t, run, track⟩ := closes tracks ends
      simp only [run, bind_tc_ok]
      exact ⟨_, t, rfl, by decide, by simp, s, track, fun _ => rfl, closing ends⟩
    simp only [stays tracks ends, bind_tc_ok]
    rw [propext (inside ends)]
    cases w with
    | Colon =>
      simp only [Inside]
      split
      · rename_i colon
        exact ⟨_, _, rfl, one tracks (and_iff_right colon)⟩
      · rename_i miss
        exact ⟨_, _, rfl, rfl, fun h => miss h.1⟩
    | Next =>
      simp only [Inside]
      split
      · rename_i comma
        change ∃ (r : ReadStep) (t : Open), (do
          let array ← state.in_array
          if array then ok (core.result.Result.Ok (Want.Value, 1#usize), state)
          else ok (core.result.Result.Ok (Want.Key, 1#usize), state)) = ok (r, t) ∧ _
        rw [top_exact tracks, bind_tc_ok]
        cases a <;> exact ⟨_, _, rfl, one tracks (and_iff_right comma)⟩
      · rename_i miss
        exact ⟨_, _, rfl, rfl, fun h => miss h.1⟩
    | Key | KeyOrEnd =>
      obtain ⟨r, run, good⟩ := after_string_exact input input.len none (by simp)
      rw [eq] at good
      simp only [Inside, run, bind_tc_ok]
      refine takes tracks .Colon (r := r) ?_ (continue_read (Strings.prefix_free _) good
        (live a s .Colon))
      rintro n rfl
      exact key_length good
    | Value | ValueOrEnd =>
      simp only [Inside]
      split
      · change ∃ r t, state.enter false = ok (r, t) ∧
          Transition state (Inside a s 123#u8 xs .Value) (123#u8 :: xs) t r
        simp only [Inside, ite_true]
        exact enters tracks false _ _
      · change ∃ r t, state.enter true = ok (r, t) ∧
          Transition state (Inside a s 91#u8 xs .Value) (91#u8 :: xs) t r
        simp [Inside]
        exact enters tracks true _ _
      · rename_i obj arr
        change b ≠ 123#u8 at obj
        change b ≠ 91#u8 at arr
        obtain ⟨r, run, rep⟩ := after_scalar_exact input
        rw [eq] at rep
        simp only [obj, arr, ite_false, run, bind_tc_ok]
        refine takes tracks .Next (r := r) ?_ (rep.2 _ (delimited _) (live a s .Next))
        rintro n rfl
        exact ⟨rep.1.1, rep.1.2.1⟩

/-- info: 'Anna.Steps.step_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms step_exact

end Anna.Steps
