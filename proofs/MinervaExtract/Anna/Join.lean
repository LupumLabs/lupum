import Anna.Pairs

/-! Concatenation advances past an equal whole, or stops in the
    first part. The latter requires the next bytes to be delimited. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result
open anna.common Anna.Paths Anna.Overlap

namespace Anna.Pairs

def join (r s : Outputs) : Outputs := fun x y =>
  ∃ a b u v, r a b ∧ s u v ∧ a ++ u = x ∧ b ++ v = y

def Delimited (r s : Outputs) : Prop :=
  ∀ {a b u v z}, r a b → s u v → a ≠ b → z <+: a ++ u → z <+: b ++ v →
    z <+: a ∧ z <+: b

variable {r s : Outputs} {x y : Best}

/-- A byte continuing a longer value cannot be the first byte after
    the shorter value. For Anna's integer shapes, only a digit can
    continue the shorter value. -/
def Stops (a b u : Bytes) : Prop :=
  ∀ byte more, a ++ byte :: more = b → ¬ [byte] <+: u

private theorem left_limit {a b u v z : Bytes} (ne : a ≠ b) (le : a.length ≤ b.length)
    (block : Stops a b u) (l : z <+: a ++ u) (k : z <+: b ++ v) : z.length ≤ a.length := by
  by_contra! longer
  have az := List.prefix_of_prefix_length_le (List.prefix_append a u) l longer.le
  obtain ⟨extra, rfl⟩ := List.prefix_of_prefix_length_le (az.trans k) (List.prefix_append b v) le
  cases extra with
  | nil => exact ne (by simp)
  | cons byte more =>
    obtain ⟨tail, rfl⟩ := az
    cases tail with
    | nil => simp at longer
    | cons c cs =>
      rw [List.append_assoc, List.prefix_append_right_inj, List.cons_append,
        List.cons_prefix_cons] at k
      rw [List.prefix_append_right_inj] at l
      apply block byte more rfl
      rw [← k.1]
      exact (List.prefix_append [c] cs).trans l

theorem delimited (guard : ∀ {a b u v}, r a b → s u v → Stops a b u ∧ Stops b a v) :
    Delimited r s := by
  intro a b u v z pair tail ne l k
  obtain ⟨left, right⟩ := guard pair tail
  have limit : z.length ≤ a.length ∧ z.length ≤ b.length := by
    rcases le_total a.length b.length with le | le
    · have h := left_limit ne le left l k
      exact ⟨h, h.trans le⟩
    · have h := left_limit (Ne.symm ne) le right k l
      exact ⟨h.trans le, h⟩
  exact ⟨List.prefix_of_prefix_length_le l (List.prefix_append a u) limit.1,
    List.prefix_of_prefix_length_le k (List.prefix_append b v) limit.2⟩

/-- info: 'Anna.Pairs.delimited' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms delimited

theorem Delimited.unique (safe : Delimited r s) {a b u v : Bytes}
    (pair : r a b) (tail : s u v) (eq : a ++ u = b ++ v) : a = b ∧ u = v := by
  have same : a = b := by
    by_contra ne
    obtain ⟨ha, hb⟩ := safe pair tail ne (List.prefix_refl _) (by rw [eq])
    have l := (List.prefix_append a u).eq_of_length (Nat.le_antisymm
      (List.prefix_append a u).length_le ha.length_le)
    have pre : b <+: a ++ u := by rw [eq]; exact List.prefix_append b v
    exact ne (l.trans (hb.eq_of_length (Nat.le_antisymm hb.length_le pre.length_le)))
  subst b
  exact ⟨rfl, List.append_cancel_left eq⟩

/-- info: 'Anna.Pairs.Delimited.unique' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Delimited.unique

private theorem first_bound (x y : Best) : x.shared ≤ (x.seq y).shared := by
  unfold Best.seq
  split
  · exact le_rfl
  · exact le_max_left _ _

private theorem extend_bound (one : Exact r x) (two : Exact s y) {a u v z : Bytes}
    (pair : r a a) (tail : s u v) (l : z <+: a ++ u) (k : z <+: a ++ v) :
    z.length ≤ (x.seq y).shared := by
  obtain ⟨n, whole, fits⟩ := one.whole pair
  simp only [Best.seq, whole]
  apply le_max_of_le_right
  rcases le_total z.length a.length with le | le
  · omega
  obtain ⟨rest, rfl⟩ := List.prefix_of_prefix_length_le (List.prefix_append a u) l le
  have shared := two.upper tail ((List.prefix_append_right_inj a).mp l)
    ((List.prefix_append_right_inj a).mp k)
  rw [List.length_append]
  omega

private theorem extend_witness (one : Exact r x) (two : Exact s y) :
    ∃ a b z, join r s a b ∧ z <+: a ∧ z <+: b ∧ z.length = (x.seq y).shared := by
  obtain ⟨u, v, z, pair, left, right, size⟩ := two.attained
  have initial : ∃ a b w, join r s a b ∧ w <+: a ∧ w <+: b ∧ w.length = x.shared := by
    obtain ⟨a, b, w, ab, l, k, len⟩ := one.attained
    exact ⟨a ++ u, b ++ v, w, ⟨a, b, u, v, ab, pair, rfl, rfl⟩,
      l.trans (List.prefix_append _ _), k.trans (List.prefix_append _ _), len⟩
  cases h : x.whole with
  | none => simpa [Best.seq, h] using initial
  | some n =>
    rcases le_total x.shared (n + y.shared) with le | le
    · obtain ⟨a, equal, len⟩ := one.common h
      exact ⟨a ++ u, a ++ v, a ++ z, ⟨a, a, u, v, equal, pair, rfl, rfl⟩,
        Search.append_left _ left, Search.append_left _ right,
        by simp [Best.seq, h, len, size, max_eq_right le]⟩
    · simpa [Best.seq, h, max_eq_left le] using initial

theorem Exact.seq (one : Exact r x) (two : Exact s y) (safe : Delimited r s) :
    Exact (join r s) (x.seq y) := by
  refine ⟨?_, extend_witness one two, ?_, ?_⟩
  · rintro _ _ z ⟨a, b, u, v, pair, tail, rfl, rfl⟩ l k
    by_cases same : a = b
    · subst b
      exact extend_bound one two pair tail l k
    obtain ⟨pre, pre'⟩ := safe pair tail same l k
    exact (one.upper pair pre pre').trans (first_bound x y)
  · rintro _ ⟨a, b, u, v, pair, tail, rfl, eq⟩
    obtain ⟨rfl, rfl⟩ := safe.unique pair tail eq.symm
    obtain ⟨m, hx, count⟩ := one.whole pair
    obtain ⟨n, hy, extra⟩ := two.whole tail
    exact ⟨m + n, by simp [Best.seq, hx, hy], by rw [List.length_append]; omega⟩
  · intro n eq
    cases hx : x.whole <;> cases hy : y.whole <;> simp [Best.seq, hx, hy] at eq
    obtain ⟨a, pair, left⟩ := one.common hx
    obtain ⟨u, tail, right⟩ := two.common hy
    exact ⟨a ++ u, ⟨a, a, u, u, pair, tail, rfl, rfl⟩,
      by rw [List.length_append, left, right, eq]⟩

/-- info: 'Anna.Pairs.Exact.seq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Exact.seq

def fixed (w : Bytes) : Outputs := fun a b => a = w ∧ b = w

theorem literal (w : Bytes) : Exact (fixed w) (.same w.length) := by
  refine Exact.same _ ?_ ⟨w, ⟨rfl, rfl⟩, rfl⟩
  rintro _ _ _ ⟨rfl, rfl⟩ pre _
  exact pre.length_le

/-- info: 'Anna.Pairs.literal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms literal

theorem Exact.shift (h : Exact r x) (w : Bytes) :
    Exact (join (fixed w) r) (x.shift w.length) := by
  have aligned : Delimited (fixed w) r :=
    fun pair _ ne => (ne (pair.1.trans pair.2.symm)).elim
  simpa [Best.same, Best.seq, Best.shift] using (literal w).seq h aligned

/-- info: 'Anna.Pairs.Exact.shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Exact.shift

theorem choice_exact {a b : Common} (left : Implements r a) (right : Implements s b) :
    ∃ c, a.or b = ok c ∧ Implements (fun i j => r i j ∨ s i j) c := by
  obtain ⟨_, hx, one⟩ := left
  obtain ⟨_, hy, two⟩ := right
  obtain ⟨_, run, stored⟩ := or_exact hx hy
  exact ⟨_, run, _, stored, one.choice two⟩

/-- info: 'Anna.Pairs.choice_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms choice_exact

theorem seq_exact {a b : Common} (left : Implements r a) (right : Implements s b)
    (safe : Delimited r s) :
    ∃ c, a.then b = ok c ∧ Implements (join r s) c := by
  obtain ⟨_, hx, one⟩ := left
  obtain ⟨_, hy, two⟩ := right
  obtain ⟨_, run, stored⟩ := then_exact hx hy
  exact ⟨_, run, _, stored, one.seq two safe⟩

/-- info: 'Anna.Pairs.seq_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms seq_exact

theorem prepend_exact {a : Common} (h : Implements r a) {n : Std.Usize} {w : Bytes}
    (length : n.val = sat w.length) :
    ∃ c, a.prepend n = ok c ∧ Implements (join (fixed w) r) c := by
  obtain ⟨_, hx, one⟩ := h
  obtain ⟨_, run, stored⟩ := Overlap.prepend_exact hx length
  exact ⟨_, run, _, stored, one.shift w⟩

/-- info: 'Anna.Pairs.prepend_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms prepend_exact

end Anna.Pairs
