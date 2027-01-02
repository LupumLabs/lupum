import Anna.ShapeSummary

/-! Charging a separator for every extra entry attains the maximum.
    Omitting an optional field can remove a comma, never add one. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.shape_summary Anna.Paths Anna.Search Anna.Overlap Anna.Spellings

namespace Anna.ShapeSummary

private structure Peak (a : Language) (n : Nat) : Prop where
  upper : ∀ ⦃x⦄, a x → sat x.length ≤ sat n
  attained : ∃ x, a x ∧ sat x.length = sat n

variable {w : Width} {a b : Language} {n : Nat}

private theorem branch (x : Measures w a) (y : Peak b n) (stop : Bytes)
    (start : Std.U8) (small : stop.length ≤ n + 1) :
    Peak (Lists.Branch stop start a b) (w.longest.val + 1 + n) := by
  constructor
  · rintro _ (rfl | ⟨u, v, hu, hv, rfl⟩)
    · exact min_le_min_left _ (by omega)
    have left := x.upper hu
    have right := y.upper hv
    simp only [List.length_cons, List.length_append]
    unfold sat at *
    omega
  · obtain ⟨u, hu, lu⟩ := x.peak
    obtain ⟨v, hv, lv⟩ := y.attained
    refine ⟨_, .inr ⟨u, v, hu, hv, rfl⟩, ?_⟩
    simp only [List.length_cons, List.length_append]
    unfold sat at *
    omega

private theorem rest (h : Measures w a) (n : Nat) :
    Peak (Lists.Rest a n) ((w.longest.val + 1) * n + 1) := by
  induction n with
  | zero =>
    rw [Nat.mul_zero]
    exact ⟨by rintro _ rfl; exact le_rfl, ⟨_, rfl, rfl⟩⟩
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (_ * _), Nat.add_assoc]
    exact branch h ih _ _ (by simp)

theorem list_exact (h : Measures w a) (count : Std.Usize) :
    ∃ out, w.list count = ok out ∧ Measures out (Lists.ListOf a count.val) := by
  obtain ⟨k, product, val⟩ := repeated_exact (add (sat_val w.longest).symm sat_one)
    (sat_val count).symm
  have computed : repeated (core.num.Usize.saturating_add w.longest 1#usize) count = ok k := product
  simp only [Width.list, lift, bind_tc_ok, computed]
  cases eq : count.val with
  | zero =>
    have zero : count = 0#usize := by rw [UScalar.eq_equiv]; exact eq
    have size := add val sat_two
    rw [eq, Nat.mul_zero, Nat.zero_add, ← sat_two] at size
    simp only [zero, ↓reduceIte, decide_true, bind_tc_ok, Lists.ListOf]
    refine ⟨_, rfl, ⟨?_, ?_, ⟨_, rfl, ?_⟩, ?_⟩⟩
    · exact size.symm ▸ (show 0 < (2#usize).val by decide)
    · rintro _ rfl
      exact sat_two.symm.le.trans size.symm.le
    · exact sat_two.symm.trans size.symm
    · rintro _ _ rfl
      exact sat_two.symm.trans size.symm
  | succ n =>
    have nonzero : count ≠ 0#usize := by simp [eq]
    have size := add val sat_one
    rw [eq, Nat.mul_succ, Nat.add_comm (_ * _), Nat.add_assoc] at size
    have result := branch h (rest h n) [91#u8, 93#u8] 91#u8 (by simp)
    simp only [nonzero, ↓reduceIte, decide_false, bind_tc_ok]
    obtain ⟨u, hu, lu⟩ := result.attained
    refine ⟨_, rfl, ⟨?_, fun _ hx => (result.upper hx).trans size.symm.le,
      ⟨u, hu, lu.trans size.symm⟩, by simp⟩⟩
    dsimp
    rw [size, sat, lt_min_iff]
    exact ⟨by scalar_tac, by omega⟩

/-- info: 'Anna.ShapeSummary.list_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms list_exact

variable {S F : Type} (src : Source S F) (width : S → Width)

private def total : List F → Bool → Nat
  | [], _ => 0
  | f :: fs, comma => (raw (src.key f)).length + (if comma then 4 else 3) +
    (width (src.field f)).longest.val + total fs true

private def rigid (fs : List F) : Prop :=
  ∀ f ∈ fs, src.required f = true ∧ (width (src.field f)).fixed = true

private theorem body (fs : List F) (comma : Bool)
    (each : ∀ f ∈ fs, Measures (width (src.field f)) (src.writes (src.field f))) :
    Peak (Members src fs comma) (total src width fs comma + 1) ∧
    (rigid src width fs → ∀ x, Members src fs comma x →
      sat x.length = sat (total src width fs comma + 1)) := by
  induction fs generalizing comma with
  | nil => exact ⟨⟨by rintro _ rfl; exact le_rfl, ⟨_, rfl, rfl⟩⟩, by rintro _ _ rfl; rfl⟩
  | cons f fs ih =>
    obtain ⟨child, tail⟩ := List.forall_mem_cons.mp each
    obtain ⟨rest, exactRest⟩ := ih true tail
    have present {u v : Bytes} (left : sat u.length = (width (src.field f)).longest.val)
        (right : sat v.length = sat (total src width fs true + 1)) :
        sat ((if comma then [44#u8] else []) ++ Quoted.wrap (raw (src.key f)) ++
          58#u8 :: (u ++ v)).length = sat (total src width (f :: fs) comma + 1) := by
      cases comma <;> simp only [total, Quoted.wrap, List.length_append, List.length_cons,
        List.length_nil, Bool.false_eq_true, ↓reduceIte] <;> unfold sat at * <;> omega
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro x (⟨_, skip⟩ | ⟨u, v, hu, hv, rfl⟩)
      · have le : total src width fs comma ≤ total src width fs true := by
          cases fs <;> cases comma <;> simp [total]
        exact ((ih comma tail).1.upper skip).trans (min_le_min_left _ (by rw [total]; omega))
      · have left := child.upper hu
        have right := rest.upper hv
        cases comma <;> simp only [total, Quoted.wrap, List.length_append, List.length_cons,
          List.length_nil, Bool.false_eq_true, ↓reduceIte] <;> unfold sat at * <;> omega
    · obtain ⟨u, hu, lu⟩ := child.peak
      obtain ⟨v, hv, lv⟩ := rest.attained
      exact ⟨_, .inr ⟨u, v, hu, hv, rfl⟩, present lu lv⟩
    · intro fixed x hx
      obtain ⟨⟨needed, same⟩, all⟩ := List.forall_mem_cons.mp fixed
      rcases hx with ⟨no, _⟩ | ⟨u, v, hu, hv, rfl⟩
      · simp [needed] at no
      · exact present (child.fixed same hu) (exactRest all v hv)

def fields (acc : Width) (comma : Bool) : List F → Result Width
  | [] => ok acc
  | f :: fs => do
    let next ← acc.field comma (Slice.len (src.key f)) (src.required f) (width (src.field f))
    fields next true fs

private theorem fold_fields (acc : Width) (comma : Bool) (fs : List F) :
    ∃ out, fields src width acc comma fs = ok out ∧
      out.longest.val = sat (acc.longest.val + total src width fs comma) ∧
      (out.fixed = true ↔ acc.fixed = true ∧ rigid src width fs) := by
  induction fs generalizing acc comma with
  | nil => exact ⟨_, rfl, by simp [total, sat_val], by simp [rigid]⟩
  | cons f fs ih =>
    let child := width (src.field f)
    let key := Slice.len (src.key f)
    have punctuation : (if comma then 4#usize else 3#usize).val =
        sat (if comma then 4 else 3) := by
      cases comma
      · exact (sat_val 3#usize).symm
      · exact (sat_val 4#usize).symm
    have label := add (sat_val key).symm punctuation
    have increment := add (sat_val acc.longest).symm (add label (sat_val child.longest).symm)
    have step : ∃ next, acc.field comma key (src.required f) child = ok next ∧
        next.longest.val = sat (acc.longest.val + (key.val + (if comma then 4 else 3) +
          child.longest.val)) ∧
        (next.fixed = true ↔ acc.fixed = true ∧ src.required f = true ∧ child.fixed = true) := by
      cases comma <;> cases ha : acc.fixed <;> cases src.required f <;>
        simp only [Width.field, ha, Bool.false_eq_true, ↓reduceIte, lift, bind_tc_ok] <;>
        exact ⟨_, rfl, increment, by simp⟩
    obtain ⟨next, run, size, fix⟩ := step
    obtain ⟨out, finish, val, fixed⟩ := ih next true
    refine ⟨out, by simp only [fields, run, key, child, bind_tc_ok, finish], ?_, ?_⟩
    · have k : key.val = (raw (src.key f)).length := by simp [key, raw]
      rw [k] at size
      rw [val, size, total]
      unfold sat child
      omega
    · rw [fixed, fix]
      simp only [rigid, List.forall_mem_cons, child, and_assoc]

def record (fs : List F) : Result Width := do
  let init ← Width.record
  fields src width init false fs

theorem record_exact (fs : List F)
    (each : ∀ f ∈ fs, Measures (width (src.field f)) (src.writes (src.field f))) :
    ∃ out, record src width fs = ok out ∧ Measures out
      (fun x => ∃ rest, x = 123#u8 :: rest ∧ Members src fs false rest) := by
  obtain ⟨out, run, size, fixed⟩ := fold_fields src width ⟨2#usize, true⟩ false fs
  change out.longest.val = sat (2 + total src width fs false) at size
  obtain ⟨peak, same⟩ := body src width fs false each
  refine ⟨out, run, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [size, sat, lt_min_iff]
    exact ⟨by scalar_tac, by omega⟩
  · rintro _ ⟨x, rfl, h⟩
    have := peak.upper h
    rw [size, List.length_cons]
    unfold sat at *
    omega
  · obtain ⟨x, h, len⟩ := peak.attained
    refine ⟨_, ⟨x, rfl, h⟩, ?_⟩
    rw [size, List.length_cons]
    unfold sat at *
    omega
  · rintro fix _ ⟨x, rfl, h⟩
    have := same (fixed.mp fix).2 x h
    rw [size, List.length_cons]
    unfold sat at *
    omega

/-- info: 'Anna.ShapeSummary.record_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms record_exact

end Anna.ShapeSummary
