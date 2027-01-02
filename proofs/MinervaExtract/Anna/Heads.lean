import Anna.Starts

/-! First-byte certificates for flags, compact JSON and compound layouts. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP ControlFlow
open anna.first Anna.Intervals Anna.Words Anna.Starts

namespace Anna.Heads

private theorem table (rule : Rule) (p : Std.U8 → Prop)
    (decides : ∀ b, ∃ x, rule.accepts b = ok x ∧ (x = true ↔ p b)) :
    ∃ out, rule.table = ok out ∧ ∀ b, Marked out b ↔ p b := by
  let inv := fun s : Table × Std.Usize =>
    s.2.val ≤ 256 ∧ ∀ b : Std.U8, b.val < s.2.val → (Marked s.1 b ↔ p b)
  suffices run : rule.table ⦃ out => ∀ b, Marked out b ↔ p b ⦄ from spec_imp_exists run
  unfold Rule.table Rule.table_loop
  apply loop.spec_decr_nat (inv := inv) (measure := fun s => 256 - s.2.val)
  · rintro ⟨out, i⟩ ⟨le, seen⟩
    change i.val ≤ 256 at le
    simp only [Rule.table_loop.body, lift, bind_tc_ok, UScalar.lt_equiv]
    by_cases more : i.val < 256
    · let b := UScalar.cast .U8 i
      have bv : b.val = i.val := UScalar.cast_val_mod_pow_of_inBounds_eq .U8 i more
      obtain ⟨x, test, xp⟩ := decides b
      unfold b at test
      obtain ⟨updated, write, value⟩ := spec_imp_exists
        (Aeneas.Std.Array.update_spec out i x (by simpa using more))
      obtain ⟨j, hj, jv⟩ := spec_imp_exists
        (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
      have succ : j.val = i.val + 1 := by simpa using jv
      simp only [show (256#usize).val = 256 by rfl, more, ite_true, test, write, hj,
        bind_tc_ok, spec_ok]
      refine ⟨⟨by change j.val ≤ 256; omega, ?_⟩, by omega⟩
      intro y
      change y.val < j.val → (Marked updated y ↔ p y)
      intro earlier
      by_cases same : i.val = y.val
      · have eq : b = y := (UScalar.eq_equiv _ _).mpr (bv.trans same)
        subst y
        rw [Marked, value, Aeneas.Std.Array.set_val_eq, bv,
          List.getElem?_set_self (by simpa using more), Option.some.injEq, xp]
      · rw [Marked, value, Aeneas.Std.Array.set_val_eq, List.getElem?_set_ne same]
        exact seen y (by change y.val < i.val; omega)
    · simp only [show (256#usize).val = 256 by rfl, more, ite_false, spec_ok]
      exact fun b => seen b (by change b.val < i.val; have := U8.lt_succ_max b; omega)
  · simp [inv]

/-- A marked flag byte is precisely the head of a word with no forbidden bits. -/
theorem flag_table (little : Bool) (width : Std.Usize) (mask : Std.U64)
    (pos : 0 < width.val) (small : width.val ≤ 8) :
    ∃ r out, flags little width mask = ok r ∧ r.table = ok out ∧
      ∀ b, Marked out b ↔ Flags.Completes little [b] (width.val - 1) mask.val := by
  obtain ⟨s, hs, sv, room⟩ := Flags.shift little width 1#usize pos (by decide) small
  obtain ⟨m, hm, mv, _⟩ := spec_imp_exists (U64.ShiftRight_spec mask s room)
  simp only [flags, hs, hm, bind_tc_ok]
  refine ⟨.Flags m, ?_⟩
  suffices h : ∃ out, (Rule.Flags m).table = ok out ∧
      ∀ b, Marked out b ↔ Flags.Completes little [b] (width.val - 1) mask.val by
    obtain ⟨out, run, eq⟩ := h
    exact ⟨out, rfl, run, eq⟩
  apply table
  intro b
  have val : value (digits little [b]) = b.val := by cases little <;> simp [value, digits]
  simp only [Rule.accepts, lift, bind_tc_ok, ← Flags.visible, val]
  refine ⟨_, rfl, ?_⟩
  rw [decide_eq_true_eq, UScalar.eq_equiv, UScalar.val_and, Flags.mask_eq,
    UScalar.cast_val_mod_pow_greater_numBits_eq .U64 _ (by simp), mv, sv]
  rfl

/-- info: 'Anna.Heads.flag_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms flag_table

def Token (b i : Nat) : Prop :=
  (i = 0 ∧ b = 34) ∨ (i = 1 ∧ (b = 102 ∨ b = 116)) ∨
  (i = 2 ∧ 48 ≤ b ∧ b ≤ 57) ∨ (i = 3 ∧ b = 45) ∨
  (i = 4 ∧ b = 91) ∨ (i = 5 ∧ b = 123) ∨ (i = 6 ∧ b = 110)

private theorem jsonClass (b : Std.U8) :
    ∃ c, anna.first.class b = ok c ∧ ∀ i, c.val.testBit i ↔ Token b.val i := by
  have num (n : Nat) : (⟨BitVec.ofNat 8 n⟩ : Std.U8).val = n % 256 := rfl
  unfold anna.first.class
  split
  all_goals try split
  all_goals try split
  all_goals refine ⟨_, rfl, ?_⟩
  all_goals intro i
  all_goals
    try first
      | rw [show (1#u8).val = 2 ^ (0 : Nat) by rfl, Nat.testBit_two_pow]
      | rw [show (2#u8).val = 2 ^ (1 : Nat) by rfl, Nat.testBit_two_pow]
      | rw [show (4#u8).val = 2 ^ (2 : Nat) by rfl, Nat.testBit_two_pow]
      | rw [show (8#u8).val = 2 ^ (3 : Nat) by rfl, Nat.testBit_two_pow]
      | rw [show (16#u8).val = 2 ^ (4 : Nat) by rfl, Nat.testBit_two_pow]
      | rw [show (32#u8).val = 2 ^ (5 : Nat) by rfl, Nat.testBit_two_pow]
      | rw [show (64#u8).val = 2 ^ (6 : Nat) by rfl, Nat.testBit_two_pow]
  all_goals
    simp [Token, UScalar.eq_equiv, UScalar.le_equiv, num] at * <;> omega

private theorem nonzero (n : Nat) : n ≠ 0 ↔ ∃ i, n.testBit i := by
  constructor
  · intro ne
    by_contra! h
    exact ne (Nat.eq_of_testBit_eq (by intro i; simp [h]))
  · rintro ⟨i, hi⟩ rfl
    simp at hi

theorem json_accepts (classes b : Std.U8) :
    ∃ x, (Rule.Json classes).accepts b = ok x ∧
      (x = true ↔ ∃ i, classes.val.testBit i ∧ Token b.val i) := by
  obtain ⟨c, run, key⟩ := jsonClass b
  simp only [Rule.accepts, run, bind_tc_ok, lift]
  refine ⟨_, rfl, ?_⟩
  rw [bne_iff_ne, ne_eq, UScalar.eq_equiv, UScalar.val_and,
    show (0#u8).val = 0 by rfl, ← ne_eq, nonzero]
  simp only [Nat.testBit_and, Bool.and_eq_true, key]

/-- info: 'Anna.Heads.json_accepts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms json_accepts

/-- The seven leading token classes cover all decimal digits and both booleans. -/
theorem json_table (classes : Std.U8) :
    ∃ out, (Rule.Json classes).table = ok out ∧
      ∀ b, Marked out b ↔ ∃ i, classes.val.testBit i ∧ Token b.val i := by
  exact table _ _ (json_accepts classes)

/-- info: 'Anna.Heads.json_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms json_table

theorem insert (set : Table) (b : Std.U8) :
    ∃ out, mark set b = ok out ∧ ∀ a, Marked out a ↔ Marked set a ∨ b = a := by
  let i := UScalar.cast .Usize b
  have iv : i.val = b.val := UScalar.cast_val_mod_pow_greater_numBits_eq .Usize b (by simp)
  have lt : i.val < set.length := by simp [iv]; exact U8.lt_succ_max b
  obtain ⟨out, write, value⟩ := spec_imp_exists (Aeneas.Std.Array.update_spec set i true lt)
  refine ⟨out, write, ?_⟩
  intro a
  rw [Marked, value, Aeneas.Std.Array.set_val_eq, UScalar.eq_equiv, ← iv]
  by_cases h : i.val = a.val
  · rw [← h, List.getElem?_set_self lt]
    simp
  · rw [List.getElem?_set_ne h, or_iff_left h, Marked]

/-- info: 'Anna.Heads.insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms insert

/-- Attach the selected tag or a nonempty literal to a language of bodies. -/
def Tagged (tag : Std.U8) (body : Language) : Language :=
  fun xs => ∃ tail, xs = tag :: tail ∧ body tail

def Sequence (a b : Language) : Language :=
  fun xs => ∃ x y, xs = x ++ y ∧ a x ∧ b y

/-- A path contributes a length interval. The body may impose further
    restrictions, including a complemented length or a specific size. -/
def Word (little : Bool) (width lo hi : Nat) : Language :=
  fun xs => xs.length = width ∧ lo ≤ value (digits little xs) ∧ value (digits little xs) ≤ hi

/-- Construction rules for the const certificates. Unions accumulate into
    the same table, including disjoint size intervals on different paths. -/
inductive Builds : Result Table → Language → Prop where
  | empty : Builds (ok (Aeneas.Std.Array.repeat 256#usize false)) (fun _ => False)
  | bytes (n : Nat) :
      Builds (ok (Aeneas.Std.Array.repeat 256#usize (decide (n ≠ 0)))) (fun xs => xs.length = n)
  | tag {t : Result Table} {a : Language} (tag : Std.U8) (body : Language)
      (prev : Builds t a) :
      Builds (t >>= fun set => mark set tag) (fun xs => a xs ∨ Tagged tag body xs)
  | word {t : Result Table} {a : Language} (little : Bool) (width : Std.Usize) (lo hi : Std.U64)
      (pos : 0 < width.val) (small : width.val ≤ 8) (ord : lo.val ≤ hi.val)
      (fits : hi.val < 256 ^ width.val) (prev : Builds t a) :
      Builds (t >>= fun set => mark_first set little width lo hi)
        (fun xs => a xs ∨ Word little width.val lo.val hi.val xs)
  | flags (little : Bool) (width : Std.Usize) (mask : Std.U64)
      (pos : 0 < width.val) (small : width.val ≤ 8) :
      Builds (anna.first.flags little width mask >>= Rule.table)
        (fun xs => xs.length = width.val ∧ Flags.Allowed (value (digits little xs)) mask.val)
  | json (classes : Std.U8) :
      Builds (Rule.Json classes).table (fun xs => ∃ b tail i,
        xs = b :: tail ∧ classes.val.testBit i ∧ Token b.val i)
  | skip {t : Result Table} {a b : Language} (silent : ∀ xs, a xs → xs = [])
      (tail : Builds t b) : Builds t (Sequence a b)
  | seq {t : Result Table} {a b : Language} (nonempty : ¬ a [])
      (head : Builds t a) : Builds t (Sequence a b)
  | restrict {t : Result Table} {a b : Language} (sub : ∀ xs, b xs → a xs)
      (wider : Builds t a) : Builds t b

/-- All table operations terminate and a missing head excludes every value
    with that head, including values with a more restrictive body. -/
theorem first_bytes {t : Result Table} {a : Language} (built : Builds t a) :
    ∃ out, t = ok out ∧ Covers out a := by
  induction built with
  | empty => exact ⟨_, rfl, fun _ _ => False.elim⟩
  | bytes n =>
    refine ⟨_, rfl, ?_⟩
    intro b xs len
    have pos : n ≠ 0 := by rw [← len]; simp
    rw [Marked, Aeneas.Std.Array.repeat_val, decide_eq_true pos]
    exact List.getElem?_replicate_of_lt (U8.lt_succ_max b)
  | tag tag body prev ih =>
    obtain ⟨set, run, cover⟩ := ih
    obtain ⟨out, update, cells⟩ := insert set tag
    refine ⟨out, by simp [run, update], ?_⟩
    intro b xs valid
    rw [cells]
    rcases valid with old | ⟨ys, eq, _⟩
    · exact .inl (cover _ _ old)
    · exact .inr (List.cons.inj eq).1.symm
  | word little width lo hi pos small ord fits prev ih =>
    obtain ⟨set, run, cover⟩ := ih
    obtain ⟨out, update, cells⟩ := mark_first_exact set little width lo hi pos small ord fits
    refine ⟨out, by simp [run, update], ?_⟩
    intro b xs valid
    rw [cells]
    rcases valid with old | ⟨len, range⟩
    · exact .inl (cover _ _ old)
    · exact .inr ⟨xs, by simpa [Nat.add_comm] using len, range⟩
  | flags little width mask pos small =>
    obtain ⟨r, out, choose, run, cells⟩ := flag_table little width mask pos small
    refine ⟨out, by simp [choose, run], ?_⟩
    rintro b xs ⟨len, valid⟩
    exact (cells b).mpr ⟨xs, by rw [← len]; simp, valid⟩
  | json classes =>
    obtain ⟨out, run, cells⟩ := json_table classes
    refine ⟨out, run, ?_⟩
    rintro b xs ⟨c, tail, i, eq, hit, valid⟩
    cases eq
    exact (cells b).mpr ⟨i, hit, valid⟩
  | skip silent tail ih =>
    obtain ⟨out, run, cover⟩ := ih
    refine ⟨out, run, ?_⟩
    rintro b xs ⟨ys, zs, eq, y, z⟩
    rw [silent ys y, List.nil_append] at eq
    exact cover b xs (eq.symm ▸ z)
  | seq nonempty head ih =>
    obtain ⟨out, run, cover⟩ := ih
    refine ⟨out, run, ?_⟩
    rintro b xs ⟨_ | ⟨c, ys⟩, zs, eq, y, _⟩
    · exact (nonempty y).elim
    · cases eq
      exact cover _ _ y
  | restrict sub wider ih =>
    obtain ⟨out, run, cover⟩ := ih
    exact ⟨out, run, fun b xs h => cover b xs (sub _ h)⟩

/-- info: 'Anna.Heads.first_bytes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms first_bytes

/-- A positive certificate rules out even a shared strict prefix. -/
theorem separation {t u : Result Table} {a b : Language} (left : Builds t a)
    (right : Builds u b) :
    ∃ r, (t >>= fun x => u >>= fun y => disjoint x y) = ok r ∧
      (r = true → ∀ xs, xs ≠ [] → ¬ (Admits a xs ∧ Admits b xs)) := by
  obtain ⟨x, hx, cx⟩ := first_bytes left
  obtain ⟨y, hy, cy⟩ := first_bytes right
  obtain ⟨r, run, _⟩ := disjoint_exact x y
  exact ⟨r, by simp [hx, hy, run], fun eq =>
    Starts.separate_at_first_byte x y a b cx cy (eq ▸ run)⟩

/-- info: 'Anna.Heads.separation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms separation

end Anna.Heads
