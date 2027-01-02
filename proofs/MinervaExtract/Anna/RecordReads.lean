import Anna.Continuation

/-! Skipped fields consume neither bytes nor commas. Once a key
    matches, the next delimiter belongs to the remaining layout. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.read Anna.Paths Anna.Spellings Anna.FieldReads
open Anna.Integers (Input Reply)

namespace Anna.RecordReads

variable {S F : Type} {src : Source S F} {s : S} {fields : Slice F}

theorem first (fs : List F) {w : Bytes} (h : Members src fs true w) :
    ∃ d ds, w = d :: ds ∧ (d = 44#u8 ∨ d = 125#u8) := by
  induction fs generalizing w with
  | nil =>
    change w = [125#u8] at h
    subst w
    exact ⟨_, _, rfl, .inr rfl⟩
  | cons f fs ih =>
    rcases h with ⟨_, skip⟩ | ⟨_, _, _, _, rfl⟩
    · exact ih skip
    · exact ⟨_, _, rfl, .inl rfl⟩

/-- info: 'Anna.RecordReads.first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms first

theorem delimiter (fs : List F) (live : ∀ f ∈ fs, ∃ v, src.writes (src.field f) v) :
    Anna.Continuation.Delimited (Members src fs true) := by
  refine ⟨members src fs live true, ?_, ?_⟩
  · intro w h
    obtain ⟨_, _, rfl, _⟩ := first fs h
    simp
  · intro d ds h
    obtain ⟨_, _, eq, rfl | rfl⟩ := first fs h <;> cases eq <;> simp [Numbers.Digit]

/-- info: 'Anna.RecordReads.delimiter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms delimiter

private theorem child_built (built : Built src s) (kind : src.kind s = .Record fields)
    {f : F} (mem : f ∈ fields.val) : Built src (src.field f) := by
  cases built with
  | node shape _ _ _ _ children =>
    rw [← shape, kind] at children
    exact children _ ⟨f, mem, rfl⟩

private theorem unique {f : F} {fs : List F}
    (keys : (fields.val.map fun g => raw (src.key g)).Nodup)
    (remaining : f :: fs <:+ fields.val) :
    ∀ g ∈ fs, raw (src.key f) ≠ raw (src.key g) := by
  have distinct := keys.sublist ((remaining.map fun g => raw (src.key g)).sublist)
  rw [List.map_cons, List.nodup_cons] at distinct
  intro g mem eq
  exact distinct.1 (List.mem_map.mpr ⟨g, mem, eq.symm⟩)

private def bytes (src : Source S F) (f : F) : Input := src.key f

private def project (src : Source S F) (f : F) : Result (Bool × Input) :=
  ok (src.required f, bytes src f)

private def body (src : Source S F) (fields : Slice F) (read : F × Input → Result Reply)
    (start : Input) :=
  after_record_loop (BuiltinFn _ _) (BuiltinFn _ _) fields (project src) read start false 0#usize

private theorem body_exact (limits : Writers.Limits src) (built : Built src s)
    (kind : src.kind s = .Record fields)
    (keys : (fields.val.map fun f => raw (src.key f)).Nodup)
    (read : F × Input → Result Reply)
    (child : ∀ f ∈ fields.val, ∀ v : Input, ∃ r,
      read (f, v) = ok r ∧ ShapeReads.Reads (src.writes (src.field f)) v.val r)
    (start : Input) :
    ∃ r, body src fields read start = ok r ∧
      FlatReads.Reads (Members src fields.val false) start.val r := by
  let atStart := Hit (Members src fields.val false) start.val
  let inv := fun p : Input × Bool × Std.Usize =>
    ∀ t, atStart t ↔ Hit (Members src (fields.val.drop p.2.2.val) p.2.1) p.1.val t
  suffices run : body src fields read start
      ⦃ r => FlatReads.Reads (Members src fields.val false) start.val r ⦄ from spec_imp_exists run
  unfold body after_record_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => fields.val.length - p.2.2.val)
  · rintro ⟨rest, comma, i⟩ seen
    simp only [after_record_loop.body]
    by_cases lt : i < fields.len
    · have valid : i.val < fields.val.length := by simpa using lt
      obtain ⟨f, get, eq⟩ := spec_imp_exists (fields.index_usize_spec i valid)
      obtain ⟨j, inc, val⟩ := spec_imp_exists
        (UScalar.add_spec (x := i) (y := 1#usize)
          (by rw [UScalar.max_USize_eq]; exact valid.trans_le fields.length_ineq))
      have succ : j.val = i.val + 1 := by simpa using val
      let fs := fields.val.drop j.val
      have suffix : fields.val.drop i.val = f :: fs := by
        rw [List.drop_eq_getElem_cons valid, eq]
        simp [fs, succ]
      have remaining : f :: fs <:+ fields.val := suffix ▸ List.drop_suffix _ _
      have mem := remaining.subset (show f ∈ f :: fs from List.mem_cons_self)
      obtain ⟨e, call, good⟩ := member_exact limits built kind remaining (unique keys remaining) comma rest
      change anna.spelling.key comma (src.required f) (bytes src f) rest = ok e at call
      have step (t : Option Input) : atStart t ↔ Hit (Members src (f :: fs) comma) rest.val t := by
        rw [← suffix]
        exact seen t
      simp only [lt, ite_true, get, record_step, BuiltinFn, project, bind_tc_ok, uncurry, call]
      rcases e with (_ | v) | (_ | _)
      · simp only [bind_tc_ok, inc, spec_ok]
        exact ⟨fun t => (step t).trans (good t), by omega⟩
      · obtain ⟨r, answer, exactRead⟩ := child f mem v
        have more := delimiter (src := src) fs (by
          intro g h
          have member := remaining.subset (List.mem_cons_of_mem f h)
          obtain ⟨d, ds, word⟩ := (sound (child_built built kind member)).1
          exact ⟨d :: ds, word⟩)
        have next (t : Option Input) : atStart t ↔
            Anna.Continuation.Next (Members src fs true) r t :=
          (step t).trans ((good t).trans
            (Anna.Continuation.next_iff (child_built built kind mem) more exactRead t))
        simp only [answer, bind_tc_ok]
        rcases r with (_ | tail) | _
        · simp only [bind_tc_ok, spec_ok]
          intro t
          change _ ↔ atStart t
          rw [next]
          simp [Anna.Continuation.Next, eq_comm]
        · simp only [bind_tc_ok, inc, spec_ok]
          exact ⟨next, by omega⟩
        · simp only [bind_tc_ok, spec_ok]
          intro t
          change _ ↔ atStart t
          rw [next]
          simp [Anna.Continuation.Next]
      · simp only [bind_tc_ok, spec_ok]
        intro t
        exact iff_of_false (by simp) (fun h => good t ((step _).mp h))
      · simp only [bind_tc_ok, spec_ok]
        rintro (_ | tail)
        · exact iff_of_true rfl ((step _).mpr good.1)
        · exact iff_of_false (by simp) (fun h => good.2 tail ((step _).mp h))
    · have done : fields.val.length ≤ i.val := by simpa using lt
      let mark := Array.to_slice (Array.make 1#usize [125#u8])
      obtain ⟨r, run, close⟩ := FlatReads.word mark rest (by
        change ¬ShapeReads.Numeric [125#u8]
        simp [ShapeReads.Numeric, Numbers.Digit])
      simp only [lt, ite_false, lift, bind_tc_ok]
      dsimp only [mark] at run
      simp only [run, bind_tc_ok, spec_ok]
      intro t
      have end_ := seen t
      rw [List.drop_eq_nil_of_le done] at end_
      exact (close t).trans end_.symm
  · exact fun _ => Iff.rfl

abbrev read (src : Source S F) (fields : Slice F) (input : Input)
    (value : F × Input → Result Reply) :=
  after_record (BuiltinFn _ _) (BuiltinFn _ _) fields input (project src) value

theorem record_exact (limits : Writers.Limits src) (built : Built src s)
    (kind : src.kind s = .Record fields)
    (keys : (fields.val.map fun f => raw (src.key f)).Nodup)
    (value : F × Input → Result Reply)
    (child : ∀ f ∈ fields.val, ∀ v : Input, ∃ r,
      value (f, v) = ok r ∧ ShapeReads.Reads (src.writes (src.field f)) v.val r)
    (input : Input) :
    ∃ r, read src fields input value = ok r ∧
      ShapeReads.Reads (Values src (.Record fields)) input.val r := by
  let mark := Array.to_slice (Array.make 1#usize [123#u8])
  have live := members src fields.val (by
    intro f mem
    obtain ⟨d, ds, word⟩ := (sound (child_built built kind mem)).1
    exact ⟨d :: ds, word⟩) false
  obtain ⟨r, run, good⟩ := FlatReads.before_exact mark input (body src fields value)
    live (body_exact limits built kind keys value child)
  have object : Values src (.Record fields) = FlatReads.Ahead mark.val (Members src fields.val false) := by
    funext w
    apply propext
    change (∃ y, w = 123#u8 :: y ∧ Members src fields.val false y) ↔
      ∃ y, Members src fields.val false y ∧ w = 123#u8 :: y
    simp [and_comm]
  refine ⟨r, ?_, ?_⟩
  · simp only [read, after_record, lift, bind_tc_ok]
    exact run
  · rw [object]
    apply (FlatReads.plain ?_).mp good
    rintro _ ⟨_, _, rfl⟩
    change ¬ ShapeReads.Numeric (123#u8 :: _)
    simp [ShapeReads.Numeric, Numbers.Digit]

/-- info: 'Anna.RecordReads.record_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms record_exact

end Anna.RecordReads
