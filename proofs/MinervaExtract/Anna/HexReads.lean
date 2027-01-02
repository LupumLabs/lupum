import Anna.FlatReads

/-! A short run of lowercase hex digits can be completed. At the
    requested width only the closing quote remains to be checked. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.read Anna.Paths Anna.Quoted Anna.FieldReads
open Anna.Integers (Input Reply)
open Anna.Search (Language)

namespace Anna.HexReads

private def Ended (n : Nat) : Language :=
  fun w => ∃ ds, Digits ds ∧ ds.length = n ∧ w = ds ++ [quote]

private theorem live (n : Nat) : ∃ w, Ended n w := by
  refine ⟨_, List.replicate n 48#u8, ?_, List.length_replicate, rfl⟩
  intro d mem
  rw [(List.mem_replicate.mp mem).2]
  exact .inl (by decide)

private theorem step (n : Nat) (b : Std.U8) (xs : Bytes) (t : Option Input) :
    Hit (Ended (n + 1)) (b :: xs) t ↔ Escapes.Hex b ∧ Hit (Ended n) xs t := by
  have fit (d : Std.U8) (w : Bytes) :
      Fits (b :: xs) t (d :: w) ↔ b = d ∧ Fits xs t w := by
    cases t <;> simp [Fits, eq_comm, and_assoc]
  constructor
  · rintro ⟨_, ⟨(_ | ⟨d, ds⟩), digits, len, rfl⟩, read⟩
    · simp at len
    obtain ⟨rfl, rest⟩ := (fit d (ds ++ [quote])).mp read
    exact ⟨(digits_cons.mp digits).1,
      _, ⟨ds, (digits_cons.mp digits).2, Nat.succ.inj len, rfl⟩, rest⟩
  · rintro ⟨hex, _, ⟨ds, digits, len, rfl⟩, rest⟩
    exact ⟨_, ⟨b :: ds, digits_cons.mpr ⟨hex, digits⟩, by simp [len], rfl⟩,
      (fit b _).mpr ⟨rfl, rest⟩⟩

private theorem split_run (n : Nat) (xs : Bytes) (t : Option Input) :
    Hit (Ended n) xs t ↔ Digits (xs.take n) ∧
      Hit (fun w => w = [quote]) (xs.drop n) t := by
  induction n generalizing xs with
  | zero => simp [Hit, Ended, Digits]
  | succ n ih =>
    cases xs with
    | nil =>
      cases t with
      | none =>
        obtain ⟨_, ds, hd, len, rfl⟩ := live (n + 1)
        exact iff_of_true ⟨_, ⟨ds, hd, len, rfl⟩, List.nil_prefix, by simp⟩ (by
          simp [Hit, Digits, Fits])
      | some tail => simp [Hit, Ended, Fits]
    | cons b xs => rw [step, ih]; simp [digits_cons, and_assoc]

private theorem digit (b : Std.U8) :
    ∃ v, hex_digit b = ok v ∧ (v = true ↔ Escapes.Hex b) := by
  have num (n : Nat) : (⟨BitVec.ofNat 8 n⟩ : Std.U8).val = n % 256 := rfl
  unfold hex_digit
  split_ifs
  all_goals refine ⟨_, rfl, ?_⟩
  all_goals simp [Escapes.Hex, UScalar.le_equiv, num] at *
  all_goals omega

private theorem digits (x : Input) :
    ∃ v, hex_digits x = ok v ∧ (v = true ↔ Digits x.val) := by
  let inv := fun i : Std.Usize => i.val ≤ x.val.length ∧ Digits (x.val.take i.val)
  suffices run : hex_digits x ⦃ v => v = true ↔ Digits x.val ⦄ from spec_imp_exists run
  unfold hex_digits hex_digits_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun i => x.val.length - i.val)
  · rintro i ⟨le, seen⟩
    simp only [hex_digits_loop.body]
    by_cases lt : i < x.len
    · have valid : i.val < x.val.length := by simpa using lt
      obtain ⟨b, get, eq⟩ := spec_imp_exists (x.index_usize_spec i valid)
      obtain ⟨v, test, good⟩ := digit b
      simp only [lt, ite_true, get, bind_tc_ok, test]
      cases check : v with
      | false =>
        simp only [Bool.false_eq_true, ite_false, spec_ok, false_iff]
        intro all
        exact Bool.false_ne_true (check.symm.trans
          (good.mpr (all b (by rw [eq]; exact List.getElem_mem _))))
      | true =>
        obtain ⟨j, inc, val⟩ := spec_imp_exists
          (UScalar.add_spec (x := i) (y := 1#usize) (by
            rw [UScalar.max_USize_eq]; exact valid.trans_le x.length_ineq))
        have succ : j.val = i.val + 1 := by simpa using val
        simp only [ite_true, inc, bind_tc_ok, spec_ok]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        rw [succ, List.take_succ_eq_append_getElem valid, ← eq]
        intro c mem
        rcases List.mem_append.mp mem with prev | last
        · exact seen c prev
        · obtain rfl := List.mem_singleton.mp last
          exact good.mp check
    · have end_ : x.val.length ≤ i.val := by simpa using lt
      rw [List.take_of_length_le end_] at seen
      simp only [lt, ite_false, spec_ok, true_iff]
      exact seen
  · simp [inv, Digits]

private def mark := Array.to_slice (Array.make 1#usize [34#u8])

private def rest (n : Std.Usize) (text : Input) : Result Reply := do
  let i ← core.cmp.Ord.min.trait_default core.cmp.OrdUsize n text.len
  let (held, tail) ← core.slice.Slice.split_at text i
  let valid ← hex_digits held
  if valid then anna.spelling.word mark tail else ok (.Err ())

private theorem after_open (n : Std.Usize) (text : Input) :
    ∃ r, rest n text = ok r ∧ FlatReads.Reads (Ended n.val) text.val r := by
  obtain ⟨i, call, size⟩ := spec_imp_exists
    (core.cmp.Ord.min.trait_default_Usize.spec n text.len)
  have val : i.val = min n.val text.val.length := by simp [size]
  obtain ⟨⟨held, tail⟩, split, _, _, front, back⟩ :=
    spec_imp_exists (core.slice.Slice.split_at.spec text i (by
      rw [Slice.length, val]
      exact min_le_right _ _))
  have left : held.val = text.val.take n.val := by
    rw [front, val]
    rcases le_total n.val text.val.length with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, List.take_length, List.take_of_length_le h]
  have right : tail.val = text.val.drop n.val := by
    rw [back, val]
    rcases le_total n.val text.val.length with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, List.drop_length, List.drop_eq_nil_of_le h]
  obtain ⟨b, test, good⟩ := digits held
  obtain ⟨r, close, correct⟩ := FlatReads.word mark tail (by
    change ¬ShapeReads.Numeric [34#u8]
    simp [ShapeReads.Numeric, Numbers.Digit])
  change FlatReads.Reads (fun w => w = [quote]) tail.val r at correct
  simp only [rest, call, split, bind_tc_ok]
  change ∃ r, (do
    let valid ← hex_digits held
    if valid then anna.spelling.word mark tail else ok (.Err () : Reply)) = ok r ∧
    FlatReads.Reads (Ended n.val) text.val r
  rw [test, bind_tc_ok]
  rw [left] at good
  rw [right] at correct
  cases b with
  | false => exact ⟨.Err (), rfl, fun t => by simp [split_run, ← good]⟩
  | true => exact ⟨r, close, fun t => by simp only [split_run, ← good, true_and, correct t]⟩

theorem hex_exact (n : Std.Usize) (input : Input) :
    ∃ r, after_hex n input = ok r ∧ ShapeReads.Reads (Hex n.val) input.val r := by
  obtain ⟨r, run, good⟩ := FlatReads.before_exact mark input (rest n) (live _) (after_open n)
  have eq : FlatReads.Ahead mark.val (Ended n.val) = Hex n.val := by
    funext x
    apply propext
    constructor
    · rintro ⟨_, ⟨ds, h, len, rfl⟩, rfl⟩
      exact ⟨ds, h, len, rfl⟩
    · rintro ⟨ds, h, len, rfl⟩
      exact ⟨_, ⟨ds, h, len, rfl⟩, rfl⟩
  rw [eq] at good
  refine ⟨r, ?_, (FlatReads.plain ?_).mp good⟩
  · simp only [after_hex, FlatReads.before, rest, mark, lift, bind_tc_ok] at run ⊢
    exact run
  rintro _ ⟨ds, _, _, rfl⟩
  simp [ShapeReads.Numeric, Numbers.Digit, wrap, quote]

/-- info: 'Anna.HexReads.hex_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms hex_exact

end Anna.HexReads
