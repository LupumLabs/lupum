import Anna.ShapeSummary

/-! Bulk steps consume only fully covered bytes. A zero step
    leaves both the capacity and the comma state alone. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.skip Anna.Overlap

namespace Anna.JsonSkip

private theorem sub (x y : Std.Usize) :
    (core.num.Usize.saturating_sub x y).val = x.val - y.val := by
  change (BitVec.ofNat UScalarTy.Usize.numBits (max 0 (x.val - y.val))).toNat = _
  rw [Nat.zero_max, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact lt_of_le_of_lt (Nat.sub_le _ _) x.hBounds

theorem text_exact (chars room : Std.Usize) :
    ∃ step, text_skip chars room = ok step ∧
      let k := min chars.val ((room.val - 5) / 6)
      step.left.val = chars.val - k ∧ step.bytes.val = 6 * k ∧
      (k = 0 ∨ 6 * k + 5 ≤ room.val) := by
  obtain ⟨q, div, val⟩ := UScalar.div_spec (core.num.Usize.saturating_sub room 5#usize)
    (y := 6#usize) (by decide)
  obtain ⟨k, least, kv⟩ := spec_imp_exists (core.cmp.Ord.min.trait_default_Usize.spec chars q)
  have count : k.val = min chars.val ((room.val - 5) / 6) := by simp [kv, val, sub]
  obtain ⟨left, cut, lv, _⟩ := spec_imp_exists
    (UScalar.sub_spec (x := chars) (y := k) (by omega))
  obtain ⟨bytes, mul, bv⟩ := spec_imp_exists
    (UScalar.mul_spec (x := 6#usize) (y := k) (by
      change 6 * k.val ≤ _
      exact le_trans (by omega : 6 * k.val ≤ room.val) (by scalar_tac)))
  refine ⟨⟨left, bytes⟩, ?_, ?_⟩
  · simp only [text_skip, lift, bind_tc_ok, div, least, cut, mul]
  · simp only [lv, bv, count, show (6#usize).val = 6 by rfl, true_and]
    omega

/-- info: 'Anna.JsonSkip.text_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms text_exact

def discount (comma : Bool) : Nat := if comma then 0 else 1

def planned (count stride room slack : Nat) (fixed : Bool) :=
  min count (room / stride - if fixed then 0 else slack)

theorem list_exact (count longest : Std.Usize) (fixed comma : Bool) (room slack : Std.Usize) :
    ∃ step after, list_skip count longest fixed comma room slack = ok (step, after) ∧
      let stride := sat (longest.val + 1)
      let k := planned count.val stride room.val slack.val fixed
      step.left.val = count.val - k ∧ step.bytes.val = k * stride - discount comma ∧
        after = (if k = 0 then comma else true) ∧ k * stride ≤ room.val := by
  let w := core.num.Usize.saturating_add longest 1#usize
  have size : w.val = sat (longest.val + 1) :=
    Overlap.add (sat_val longest).symm (sat_val 1#usize).symm
  have pos : 0 < w.val := by
    have max : 1 ≤ UScalar.max .Usize := by scalar_tac
    rw [size, sat]
    omega
  let shorter := if fixed then 0#usize else slack
  have delta : shorter.val = if fixed then 0 else slack.val := by cases fixed <;> rfl
  have reduce : (if fixed then ok 0#usize else ok slack) = ok shorter := by cases fixed <;> rfl
  obtain ⟨q, div, qv⟩ := UScalar.div_spec room (y := w) pos.ne'
  obtain ⟨k, least, kv⟩ := spec_imp_exists
    (core.cmp.Ord.min.trait_default_Usize.spec count (core.num.Usize.saturating_sub q shorter))
  have length : k.val = planned count.val w.val room.val slack.val fixed := by
    simp [kv, sub, qv, delta, planned]
  have le : k.val ≤ count.val := length.trans_le (min_le_left _ _)
  have fits : k.val * w.val ≤ room.val :=
    (Nat.le_div_iff_mul_le pos).mp (length.trans_le ((min_le_right _ _).trans (Nat.sub_le _ _)))
  have norm : core.num.Usize.saturating_add longest 1#usize = w := rfl
  simp only [list_skip, lift, bind_tc_ok, reduce, norm, div, least, ← size, ← length]
  by_cases zero : k = 0#usize
  · rw [zero]
    exact ⟨⟨count, 0#usize⟩, comma, by simp⟩
  · have positive : 0 < k.val := Nat.pos_of_ne_zero (by
      exact fun h => zero ((UScalar.eq_equiv _ _).mpr h))
    obtain ⟨left, cut, lv, _⟩ := spec_imp_exists
      (UScalar.sub_spec (x := count) (y := k) le)
    obtain ⟨bytes, mul, bv⟩ := spec_imp_exists
      (UScalar.mul_spec (x := k) (y := w) (fits.trans (by scalar_tac)))
    let skip := core.convert.num.FromUsizeBool.from (¬ comma)
    have paid : skip.val = discount comma := by cases comma <;> rfl
    have room := Nat.mul_pos positive pos
    obtain ⟨used, take, uv, _⟩ := spec_imp_exists
      (UScalar.sub_spec (x := bytes) (y := skip) (by rw [paid]; unfold discount; split <;> omega))
    refine ⟨⟨left, used⟩, true, ?_, lv, by rw [uv, bv, paid], ?_, fits⟩
    · unfold skip at take
      simp only [zero, ite_false, cut, mul, take, bind_tc_ok]
    · simp [positive.ne']

/-- info: 'Anna.JsonSkip.list_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms list_exact

open Anna.Paths Anna.Search

def Spells (a : Language) (parts : List Bytes) := ∀ p ∈ parts, a p

/-- A branch can improve on the opaque run exactly when it
    has at least one byte left. Preserve the entire suffix. -/
def Past (xs : Bytes) (offset : Nat) (rest : Bytes) :=
  offset < xs.length ∧ xs.drop offset = rest

def Beyond (a : Language) (capacity : Nat) (trailer : Bytes) (offset : Nat) : Language :=
  fun rest => ∃ parts, parts.length ≤ capacity ∧ Spells a parts ∧
    Past (parts.flatten ++ trailer) offset rest

theorem shorten {before after tail rest : Bytes} {n k : Nat} (covered : before.length ≤ n)
    (used : before.length = after.length + k) :
    Past (before ++ tail) n rest ↔ Past (after ++ tail) (n - k) rest := by
  have le : after.length ≤ n - k := by omega
  rw [Past, Past, List.length_append, List.length_append, List.drop_append,
    List.drop_eq_nil_of_le covered, List.drop_append, List.drop_eq_nil_of_le le,
    show n - k - after.length = n - before.length by omega]
  exact and_congr_left' (by omega)

/-- info: 'Anna.JsonSkip.shorten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms shorten

theorem spells_append {a : Language} {xs ys : List Bytes} :
    Spells a (xs ++ ys) ↔ Spells a xs ∧ Spells a ys := by
  simp only [Spells, List.mem_append]
  exact ⟨fun h => ⟨fun x h' => h x (.inl h'), fun y h' => h y (.inr h')⟩,
    fun ⟨l, r⟩ x h => h.elim (l x) (r x)⟩

/-- info: 'Anna.JsonSkip.spells_append' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms spells_append

theorem prepend {a : Language} {x rest trailer : Bytes} {n offset k : Nat} (item : a x)
    (count : k ≤ n) (covered : k * x.length ≤ offset)
    (short : Beyond a (n - k) trailer (offset - k * x.length) rest) :
    Beyond a n trailer offset rest := by
  obtain ⟨ps, len, ok, past⟩ := short
  have fills : Spells a (List.replicate k x) := by
    intro b mem
    exact (List.mem_replicate.mp mem).2.symm ▸ item
  have bytes : (List.replicate k x).flatten.length = k * x.length := by
    clear count covered len past fills
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, List.length_append, Nat.succ_mul]
      omega
  refine ⟨List.replicate k x ++ ps, ?_, spells_append.mpr ⟨fills, ok⟩, ?_⟩
  · rw [List.length_append, List.length_replicate]
    omega
  · rw [List.flatten_append, List.append_assoc]
    apply (shorten (after := []) (k := k * x.length) (by omega) (by simp)).mpr
    exact past

/-- info: 'Anna.JsonSkip.prepend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prepend

end Anna.JsonSkip
