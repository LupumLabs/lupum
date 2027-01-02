import Anna.FrameSpot

/-! Each record iteration removes one fixed prefix field or stops
    at its unique candidate. A variable-width suffix rejects it. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.prefix anna.wire Anna.Paths Anna.Construct Anna.Encodings Anna.FrameSpot

namespace Anna.FrameLocate

abbrev Found := Word × Std.Usize × Std.Usize
abbrev Lookup (S : Type) := S → Std.Usize → Result (Option Found)

def view (x : Found) : Spot := ⟨x.1, x.2.1.val, x.2.2.val⟩
def Exact (run : Result (Option Found)) (expected : Option Spot) : Prop :=
  ∃ out, run = ok out ∧ out.map view = expected

variable {S : Type} {src : Source S} {s : S} {d : Nat}
  {l : Layout} {size : Size} {count : Std.U32}

def framing (src : Source S) : Nat → Lookup S
  | 0 => fun _ _ => fail .maximumSizeExceeded
  | n + 1 => fun s offset =>
    anna.framing.locate (BuiltinFn _ _) (BuiltinFn _ _) (src.kind s) (src.size s) offset
      (fun f => ok (src.size f)) (fun z => framing src n z.1 z.2)

private theorem record_exact {fs : Slice S} {n : Nat}
    (chain : Products.Chain (Built src d) fs.val l size n)
    (child : ∀ {s a h c}, Built src d s a h c → ∀ o : Std.Usize,
      Exact (framing src d s o) (locate src d s o.val)) (offset : Std.Usize) :
    Exact (anna.framing.record (BuiltinFn _ _) (BuiltinFn _ _) fs size offset
      (fun s => ok (src.size s)) (fun z => framing src d z.1 z.2))
      (record src (locate src d) fs.val offset.val) := by
  let expected := record src (locate src d) fs.val offset.val
  let inv := fun p : Size × Std.Usize × Std.Usize =>
    ∃ lay k, Products.Chain (Built src d) (fs.val.drop p.2.2.val) lay p.1 k ∧
      record src (locate src d) (fs.val.drop p.2.2.val) p.2.1.val = expected
  apply spec_imp_exists
  unfold anna.framing.record anna.framing.record_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun p => fs.val.length - p.2.2.val)
  · rintro ⟨total, at_, i⟩ ⟨lay, k, suffix, seen⟩
    change Products.Chain (Built src d) (fs.val.drop i.val) lay total k at suffix
    change record src (locate src d) (fs.val.drop i.val) at_.val = expected at seen
    simp only [anna.framing.record_loop.body, uncurry]
    by_cases enough : i < fs.len
    · have valid : i.val < fs.val.length := by simpa using enough
      obtain ⟨f, get, eq⟩ := spec_imp_exists (fs.index_usize_spec i valid)
      rw [List.drop_eq_getElem_cons valid, ← eq] at suffix seen
      cases suffix with
      | @cons _ _ a b head tail _ c rest first later lo hi =>
        have headSize := (stored first).1
        obtain ⟨min, hmin, mv, _⟩ := spec_imp_exists
          (UScalar.sub_spec (x := total.min) (y := head.min) (by omega))
        obtain ⟨max, hmax, xv, _⟩ := spec_imp_exists
          (UScalar.sub_spec (x := total.max) (y := head.max) (by omega))
        have lower : min = tail.min := (UScalar.eq_equiv _ _).mpr (by omega)
        have upper : max = tail.max := (UScalar.eq_equiv _ _).mpr (by omega)
        subst min max
        rw [record, headSize, (span_exact later).2] at seen
        simp only [enough, ite_true, get, BuiltinFn, bind_tc_ok, headSize, hmin, hmax,
          UScalar.lt_equiv, bne_iff_ne, ne_eq, UScalar.eq_equiv]
        by_cases inside : at_.val < head.max.val
        · by_cases fixed : tail.min.val = tail.max.val
          · obtain ⟨out, call, result⟩ := child first at_
            simp only [inside, fixed, ite_true, call, bind_tc_ok, ← result] at seen ⊢
            cases out with
            | none => exact seen
            | some triple =>
              obtain ⟨word, header, trailer⟩ := triple
              have bound := fits first result.symm
              change at_.val + header.val + trailer.val ≤ head.max.val at bound
              have cap : total.max.val ≤ UScalar.max .Usize := by
                rw [UScalar.max]; exact Nat.le_sub_one_of_lt total.max.hBounds
              obtain ⟨t, add, sum⟩ := spec_imp_exists
                (UScalar.add_spec (x := trailer) (y := tail.max) (by omega))
              simp only [Option.bind_some, Option.map_some, Spot.extend, view] at seen
              simpa only [add, bind_tc_ok, spec_ok, Option.map_some, view, sum] using seen
          · simp only [inside, ite_true, fixed, ite_false, Option.bind_none, spec_ok,
              Option.map_none] at seen ⊢
            exact seen
        · by_cases fixed : head.min.val = head.max.val
          · obtain ⟨off, sub, val, _⟩ := spec_imp_exists
              (UScalar.sub_spec (x := at_) (y := head.max) (by omega))
            obtain ⟨j, inc, jv⟩ := spec_imp_exists (UScalar.add_spec (x := i) (y := 1#usize)
              (by rw [UScalar.max_USize_eq]; exact valid.trans_le fs.length_ineq))
            have succ : j.val = i.val + 1 := by simpa using jv
            simp only [inside, ite_false, fixed, ite_true, not_true_eq_false, sub, inc,
              bind_tc_ok, spec_ok] at seen ⊢
            refine ⟨⟨b, rest, ?_, ?_⟩, by omega⟩
            · rw [succ]; exact later
            · rw [succ, val]; exact seen
          · simp only [inside, ite_false, fixed, not_false_eq_true, ite_true, spec_ok,
              Option.map_none] at seen ⊢
            exact seen
    · have empty : fs.val.length ≤ i.val := by simpa using enough
      rw [List.drop_eq_nil_of_le empty, record] at seen
      simpa only [enough, ite_false, spec_ok, Option.map_none] using seen
  · exact ⟨l, n, by simpa using chain, by simp [expected]⟩

theorem locate_exact (built : Built src d s l size count) (offset : Std.Usize) :
    Exact (framing src d s offset) (locate src d s offset.val) := by
  induction d generalizing s l size count offset with
  | zero => cases built
  | succ d ih =>
    simp only [framing, locate]
    cases built with
    | @frame len _ _ _ _ _ _ entry inner bounds cap fit =>
      obtain ⟨w, call, val, _⟩ := header len
      simp only [entry.kind, anna.framing.locate, UScalar.eq_equiv, show (0#usize).val = 0 by rfl,
        call, bind_tc_ok]
      split
      · exact ⟨_, rfl, by simp [view, val]⟩
      · exact ⟨none, rfl, rfl⟩
    | record entry chain _ =>
      rw [entry.kind, entry.size]
      exact record_exact chain (fun h o => ih h o) offset
    | _ =>
      rw [Entry.kind (by assumption)]
      exact ⟨none, rfl, rfl⟩

/-- info: 'Anna.FrameLocate.locate_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms locate_exact

end Anna.FrameLocate
