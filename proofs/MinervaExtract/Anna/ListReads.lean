import Anna.ListEntries

/-! Each complete child consumes one slot. The unread suffix denotes
    the remaining language, including the final closing bracket. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.read Anna.Paths Anna.Spellings Anna.FieldReads Anna.ListEntries
open Anna.Integers (Input Reply)

namespace Anna.ListReads

variable {S F : Type} {src : Source S F} {s : S}

private def body (item : Input → Result Reply) (most : Std.Usize) (start : Input) :=
  after_list_loop (BuiltinFn _ _) item most start true

private theorem body_exact (limits : Writers.Limits src) (built : Built src s)
    (item : Input → Result Reply)
    (child : ∀ v, ∃ r, item v = ok r ∧ ShapeReads.Reads (src.writes s) v.val r)
    (most : Std.Usize) (start : Input) :
    ∃ r, body item most start = ok r ∧
      FlatReads.Reads (Body (src.writes s) true most.val) start.val r := by
  let atStart := Hit (Body (src.writes s) true most.val) start.val
  let inv := fun p : Std.Usize × Input × Bool =>
    ∀ t, atStart t ↔ Hit (Body (src.writes s) p.2.2 p.1.val) p.2.1.val t
  suffices run : body item most start
      ⦃ r => FlatReads.Reads (Body (src.writes s) true most.val) start.val r ⦄ from
    spec_imp_exists run
  unfold body after_list_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => p.1.val)
  · rintro ⟨left, rest, first⟩ seen
    obtain ⟨e, call, good⟩ := entry_exact limits built first left.val rest
    have step := fun t => (seen t).trans (good t)
    simp only [after_list_loop.body, list_step, call, bind_tc_ok, BuiltinFn]
    rcases e with (tail | v) | (_ | _)
    · simp only [bind_tc_ok, spec_ok]
      intro t
      change _ ↔ atStart t
      rw [step]
      simp [eq_comm]
    · by_cases empty : left = 0#usize
      · subst left
        simp only [ite_true, bind_tc_ok, spec_ok]
        intro t
        change _ ↔ atStart t
        rw [step]
        simp [More, Hit]
      obtain ⟨n, sub, val, _⟩ := spec_imp_exists
        (UScalar.sub_spec (x := left) (y := 1#usize) (by scalar_tac))
      have count : left.val = n.val + 1 := by scalar_tac
      obtain ⟨r, answer, read⟩ := child v
      have next (t : Option Input) : atStart t ↔
          Anna.Continuation.Next (Lists.Rest (src.writes s) n.val) r t := by
        rw [step]
        change Hit (More (src.writes s) left.val) v.val t ↔ _
        rw [count, More]
        exact Anna.Continuation.next_iff built (delimited _ _) read t
      simp only [empty, ite_false, sub, answer, bind_tc_ok]
      rcases r with (_ | tail) | _
      · simp only [bind_tc_ok, spec_ok]
        intro t
        change _ ↔ atStart t
        rw [next]
        simp [Anna.Continuation.Next, eq_comm]
      · simp only [bind_tc_ok, spec_ok]
        refine ⟨?_, by omega⟩
        intro t
        rw [later]
        exact next t
      · simp only [bind_tc_ok, spec_ok]
        intro t
        change _ ↔ atStart t
        rw [next]
        simp [Anna.Continuation.Next]
    · simp only [bind_tc_ok, spec_ok]
      intro t
      change _ ↔ atStart t
      rw [step]
      simp
    · simp only [bind_tc_ok, spec_ok]
      intro t
      change _ ↔ atStart t
      rw [step]
      simp [eq_comm]
  · exact fun _ => Iff.rfl

abbrev read (most : Std.Usize) (input : Input) (item : Input → Result Reply) :=
  after_list (BuiltinFn _ _) most input item

theorem list_exact (limits : Writers.Limits src) (built : Built src s)
    (item : Input → Result Reply)
    (child : ∀ v, ∃ r, item v = ok r ∧ ShapeReads.Reads (src.writes s) v.val r)
    (most : Std.Usize) (input : Input) :
    ∃ r, read most input item = ok r ∧
      ShapeReads.Reads (Lists.ListOf (src.writes s) most.val) input.val r := by
  let mark := Array.to_slice (Array.make 1#usize [91#u8])
  obtain ⟨r, run, good⟩ := FlatReads.before_exact mark input (body item most)
    ⟨_, .inl rfl⟩ (body_exact limits built item child most)
  refine ⟨r, ?_, ?_⟩
  · simp only [read, after_list, lift, bind_tc_ok]
    exact run
  · rw [← opened]
    change FlatReads.Reads (FlatReads.Ahead [91#u8] (Body (src.writes s) true most.val)) input.val r at good
    apply (FlatReads.plain ?_).mp good
    rintro _ ⟨_, _, rfl⟩
    simp [ShapeReads.Numeric, Numbers.Digit]

/-- info: 'Anna.ListReads.list_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms list_exact

end Anna.ListReads
