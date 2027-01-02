import Anna.FrameBounds
import Anna.Leading

/-! A case contributes one distinct byte, a block of paths and the
    interval of its payload. The tag byte is charged once at the end. -/

set_option autoImplicit false

open Aeneas Aeneas.Std Result WP
open anna.prefix anna.summary
open Anna.Nodes Anna.Construct Anna.FrameBounds Anna.Starts
open Anna.Limits (Checked)

namespace Anna.TagBounds

def Fresh (a : Tags) (tag : Std.U8) (b : Summary) : Prop :=
  ¬Marked a.seen tag ∧
    Limits.Room a.limits b.limits (a.limits.paths.val + b.limits.paths.val)

structure Pushed (a : Tags) (tag : Std.U8) (b : Summary) (out : Tags) : Prop where
  seen : ∀ byte, Marked out.seen byte ↔ Marked a.seen byte ∨ tag = byte
  size : Routes.Bounded ⟨out.min, out.max⟩
  low : ∀ n, n ≤ out.min.val ↔ n ≤ a.min.val ∧ n ≤ b.size.min.val
  high : ∀ n, out.max.val ≤ n ↔ a.max.val ≤ n ∧ b.size.max.val ≤ n
  cost : Limits.Joined a.limits b.limits (a.limits.paths.val + b.limits.paths.val) out.limits

theorem push_exact {a : Tags} {b : Summary} (size : a.max.val ≤ Routes.sliceMax.val)
    (left : Limits.Bounded a.limits) (tag : Std.U8) (right : Valid b) :
    Checked (a.push tag b) (Fresh a tag b) (Pushed a tag b) := by
  let i := UScalar.cast .Usize tag
  have iv : i.val = tag.val := UScalar.cast_val_mod_pow_greater_numBits_eq .Usize tag (by simp)
  have lt : i.val < a.seen.length := by simp [iv]; exact U8.lt_succ_max tag
  obtain ⟨bit, read, val⟩ := spec_imp_exists (a.seen.index_usize_spec i lt)
  have marked : Marked a.seen tag ↔ bit = true := by
    rw [Marked, ← iv, List.getElem?_eq_getElem lt, ← val, Option.some.injEq]
  obtain ⟨seen, insert, table⟩ := Heads.insert a.seen tag
  dsimp [i] at read
  unfold Tags.push
  simp only [lift, read, bind_tc_ok, massert, Fresh, marked]
  cases bit with
  | true => exact .inr ⟨fun h => h.1 rfl, rfl⟩
  | false =>
    rcases Limits.case_exact left right.limits with ⟨room, cost, run, joined⟩ | ⟨bad, fail⟩
    · obtain ⟨ord, bound⟩ := right.size
      simp only [Bool.false_eq_true, not_false_eq_true, ite_true, run, insert, bind_tc_ok,
        UScalar.lt_equiv, gt_iff_lt]
      split <;> simp only [bind_tc_ok] <;> split <;>
        refine .inl ⟨⟨by decide, room⟩, _, rfl, ⟨table, ?_, ?_, ?_, joined⟩⟩
      all_goals simp only [Routes.Bounded]; omega
    · rw [fail]
      exact .inr ⟨fun h => bad h.2, rfl⟩

/-- info: 'Anna.TagBounds.push_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms push_exact

variable {S : Type} (get : S → Summary)

def counts (xs : List (Std.U8 × S)) := xs.map fun p => (get p.2).limits.paths
def nodes (xs : List (Std.U8 × S)) := (xs.map fun p => (get p.2).limits.nodes.val).sum

def Room (xs : List (Std.U8 × S)) : Prop :=
  (Choices.tags xs).Nodup ∧ 1 + nodes get xs ≤ 1024 ∧
  Routes.total (counts get xs) ≤ 256 ∧
  ∀ p ∈ xs, (get p.2).limits.wrappers.val < 32

/-- Lower and upper bounds characterize both extrema. The empty prefix has no interval. -/
structure Collected (xs : List (Std.U8 × S)) (t : Tags) : Prop where
  highBound : t.max.val ≤ Routes.sliceMax.val
  ordered : t.limits.paths.val ≠ 0 → t.min.val ≤ t.max.val
  limits : Limits.Bounded t.limits
  seen : ∀ b, Marked t.seen b ↔ b ∈ Choices.tags xs
  blank : t.limits.paths.val = 0 ↔ xs = []
  count : t.limits.paths.val = Routes.total (counts get xs)
  charged : t.limits.nodes.val = 1 + nodes get xs
  above : ∀ p ∈ xs, (get p.2).limits.wrappers.val < t.limits.wrappers.val
  low : ∀ n, n ≤ t.min.val ↔ n ≤ Routes.sliceMax.val ∧ ∀ p ∈ xs, n ≤ (get p.2).size.min.val
  high : ∀ n, (∀ p ∈ xs, (get p.2).size.max.val ≤ n) ↔ t.max.val ≤ n

def collect (xs : List (Std.U8 × S)) : Result Tags := do
  let start ← Tags.new
  xs.foldlM (fun t p => t.push p.1 (get p.2)) start

variable {get} {t next : Tags} {xs : List (Std.U8 × S)} {p : Std.U8 × S}

private theorem more (prev : Collected get xs t) (step : Pushed t p.1 (get p.2) next) :
    Collected get (xs ++ [p]) next := by
  have pos := step.cost.valid.positive
  have high := step.cost.wrappers
  refine ⟨step.size.2, fun _ => step.size.1, step.cost.valid.toBounded, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b
    rw [step.seen, prev.seen]
    simp [Choices.tags, eq_comm]
  · simp [Nat.ne_of_gt pos]
  · rw [step.cost.paths, prev.count]
    simp [counts, Routes.total]
  · rw [step.cost.nodes, prev.charged]
    simp [nodes, Nat.add_assoc]
  · intro q mem
    rcases List.mem_append.mp mem with old | new
    · have := prev.above q old
      omega
    · obtain rfl := List.mem_singleton.mp new
      omega
  · intro n
    rw [step.low, prev.low, List.forall_mem_append, List.forall_mem_singleton, and_assoc]
  · intro n
    rw [step.high, ← prev.high, List.forall_mem_append, List.forall_mem_singleton]

private theorem room_step (p : Std.U8 × S) :
    Room get (xs ++ [p]) ↔
      (Choices.tags xs).Nodup ∧ p.1 ∉ Choices.tags xs ∧
      1 + nodes get xs + (get p.2).limits.nodes.val ≤ 1024 ∧
      Routes.total (counts get xs) + (get p.2).limits.paths.val ≤ 256 ∧
      (∀ q ∈ xs, (get q.2).limits.wrappers.val < 32) ∧ (get p.2).limits.wrappers.val < 32 := by
  have distinct : (Choices.tags (xs ++ [p])).Nodup ↔
      p.1 ∉ Choices.tags xs ∧ (Choices.tags xs).Nodup := by
    rw [← List.nodup_reverse]
    simp [Choices.tags]
  rw [Room, distinct]
  simp only [List.forall_mem_append, List.forall_mem_singleton, nodes, counts, Routes.total,
    List.map_append, List.map_singleton, List.sum_append, List.sum_singleton, Nat.add_assoc]
  tauto

private theorem snoc (get : S → Summary) (xs : List (Std.U8 × S)) (p : Std.U8 × S) :
    collect get (xs ++ [p]) = (collect get xs >>= fun t => t.push p.1 (get p.2)) := by
  simp [collect, List.foldlM_append, bind_assoc]

theorem collect_exact (valid : ∀ p ∈ xs, Valid (get p.2)) :
    Checked (collect get xs) (Room get xs) (Collected get xs) := by
  induction xs using List.reverseRecOn with
  | nil =>
    have zero : (0#usize).val ≤ Routes.sliceMax.val := Nat.zero_le _
    obtain ⟨_, _, _, _, start, bound⟩ := Limits.initial
    refine .inl ⟨by simp [Room, nodes, counts, Routes.total, Choices.tags],
      ⟨Leading.empty, Routes.sliceMax, 0#usize, Limits.start⟩, ?_, ?_⟩
    · simp only [collect, Tags.new, lift, start, bind_tc_ok]
      rfl
    · refine ⟨zero, fun h => (h rfl).elim, bound, ?_, by simp [Limits.start], rfl, rfl,
        by simp, ?_, ?_⟩
      · intro b
        simp [Choices.tags, Leading.clear]
      · intro n
        simp
      · intro n
        exact iff_of_true (by simp) (Nat.zero_le _)
  | append_singleton xs p ih =>
    rw [snoc, room_step]
    have rest := ih (fun q mem => valid q (List.mem_append_left _ mem))
    rcases rest with ⟨⟨uniq, _, _, heights⟩, t, run, state⟩ | ⟨bad, fail⟩
    · rw [run, bind_tc_ok]
      have child := valid p (by simp)
      have step := push_exact state.highBound state.limits p.1 child
      rw [Fresh, Limits.Room, state.seen, state.charged, state.count] at step
      rcases step with ⟨⟨fresh, nodesOk, tall, pathsOk⟩, next, add, info⟩ | ⟨bad, fail⟩
      · exact .inl ⟨⟨uniq, fresh, nodesOk, pathsOk, heights, tall⟩, next, add, more state info⟩
      · refine .inr ⟨?_, fail⟩
        rintro ⟨_, fresh, n, count, _, h⟩
        exact bad ⟨fresh, n, h, count⟩
    · rw [fail]
      refine .inr ⟨?_, rfl⟩
      rintro ⟨uniq, _, n, count, heights, _⟩
      exact bad ⟨uniq, by omega, by omega, heights⟩

/-- info: 'Anna.TagBounds.collect_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms collect_exact

def tagged (get : S → Summary) (xs : List (Std.U8 × S)) : Result Summary := do
  let t ← collect get xs
  t.finish

def Fits (get : S → Summary) (xs : List (Std.U8 × S)) : Prop :=
  Room get xs ∧ xs ≠ [] ∧ ∀ p ∈ xs, 1 + (get p.2).size.max.val ≤ Routes.sliceMax.val

structure Finished (get : S → Summary) (xs : List (Std.U8 × S)) (out : Summary) : Prop where
  valid : Valid out
  count : out.limits.paths.val = Routes.total (counts get xs)
  charged : out.limits.nodes.val = 1 + nodes get xs
  above : ∀ p ∈ xs, (get p.2).limits.wrappers.val < out.limits.wrappers.val
  low : ∀ n, (∀ p ∈ xs, n ≤ (get p.2).size.min.val) ↔ 1 + n ≤ out.size.min.val
  high : ∀ n, (∀ p ∈ xs, (get p.2).size.max.val ≤ n) ↔ out.size.max.val ≤ 1 + n

theorem tagged_exact (valid : ∀ p ∈ xs, Valid (get p.2)) :
    Checked (tagged get xs) (Fits get xs) (Finished get xs) := by
  have one : (1#usize).val ≤ Routes.sliceMax.val := by
    rw [Routes.slice_max]
    rcases System.Platform.numBits_eq with hw | hw <;> rw [hw] <;> decide
  unfold tagged
  rcases collect_exact valid with ⟨room, t, run, state⟩ | ⟨bad, fail⟩
  · rw [run, bind_tc_ok]
    have fit : (∀ p ∈ xs, 1 + (get p.2).size.max.val ≤ Routes.sliceMax.val) ↔
        1 + t.max.val ≤ Routes.sliceMax.val := by
      change 1 ≤ Routes.sliceMax.val at one
      rw [show 1 + t.max.val ≤ Routes.sliceMax.val ↔
        t.max.val ≤ Routes.sliceMax.val - 1 by omega, ← state.high]
      exact forall_congr' fun p => forall_congr' fun _ => by omega
    rw [Fits, fit, ne_eq, ← state.blank]
    simp only [Tags.finish, massert, bne_iff_ne, ne_eq, UScalar.eq_equiv,
      show (0#u32).val = 0 by rfl]
    split
    · rename_i nonempty
      simp only [fixed_eq one, bind_tc_ok]
      rcases add_exact (a := fixed 1#usize) (b := ⟨t.min, t.max⟩) ⟨le_rfl, one⟩
        (state.ordered nonempty) with
        ⟨small, size, add, safe, lo, hi⟩ | ⟨bad, fail⟩
      · change size.min.val = 1 + t.min.val at lo
        change size.max.val = 1 + t.max.val at hi
        rw [add]
        refine .inl ⟨⟨room, nonempty, small⟩, ⟨size, t.limits⟩, rfl,
          ⟨⟨safe, ⟨state.limits, by dsimp; omega⟩⟩, state.count, state.charged, state.above, ?_, ?_⟩⟩
        · intro n
          change _ ↔ 1 + n ≤ size.min.val
          rw [lo, Nat.add_le_add_iff_left, state.low]
          refine ⟨fun below => ⟨?_, below⟩, And.right⟩
          obtain ⟨p, mem⟩ := List.exists_mem_of_ne_nil xs (mt state.blank.mpr nonempty)
          exact (below p mem).trans ((valid p mem).size.1.trans (valid p mem).size.2)
        · intro n
          change _ ↔ size.max.val ≤ 1 + n
          rw [hi, Nat.add_le_add_iff_left, state.high]
      · rw [fail]
        exact .inr ⟨fun h => bad h.2.2, rfl⟩
    · exact .inr ⟨fun h => by omega, rfl⟩
  · rw [fail]
    exact .inr ⟨fun h => bad h.1, rfl⟩

/-- info: 'Anna.TagBounds.tagged_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tagged_exact

variable {src : Source S} {d : Nat} {out : Summary}

private theorem labels (unique : (Choices.tags xs).Nodup)
    (children : ∀ p ∈ xs, ∃ l, Built src d p.2 l (get p.2).size (get p.2).limits.paths) :
    ∃ label : Choices.Label, ∀ p ∈ xs,
      Built src d p.2 (label p.1) (get p.2).size (get p.2).limits.paths := by
  induction xs with
  | nil => exact ⟨fun _ => .field (Leaves.opaqueBytes 0), by simp⟩
  | cons p xs ih =>
    obtain ⟨⟨l, first⟩, rest⟩ := List.forall_mem_cons.mp children
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp unique
    obtain ⟨label, found⟩ := ih distinct rest
    refine ⟨fun b => if b = p.1 then l else label b, List.forall_mem_cons.mpr ⟨?_, ?_⟩⟩
    · simpa using first
    · intro q mem
      have ne : q.1 ≠ p.1 := fun h => fresh (List.mem_map.mpr ⟨q, mem, h⟩)
      simpa only [if_neg ne] using found q mem

private theorem length_le (valid : ∀ p ∈ xs, Valid (get p.2)) :
    xs.length ≤ Routes.total (counts get xs) := by
  induction xs with
  | nil => exact le_rfl
  | cons p xs ih =>
    obtain ⟨head, rest⟩ := List.forall_mem_cons.mp valid
    have h := head.limits.positive
    have t := ih rest
    simp only [counts, Routes.total, List.map_cons, List.sum_cons, List.length_cons] at t ⊢
    omega

private theorem bounds (valid : ∀ p ∈ xs, Valid (get p.2))
    (info : Finished get xs out) (mem : p ∈ xs) :
    out.size.min.val ≤ 1 + (get p.2).size.min.val ∧
    1 + (get p.2).size.max.val ≤ out.size.max.val ∧
    (out.limits.paths.val = 1 → Selectors.Raised 1 (get p.2).size out.size) := by
  have small := info.valid.size.1
  have pos : 1 ≤ out.size.min.val := by
    exact (info.low 0).mp (fun _ _ => Nat.zero_le _)
  have lo := (info.low (out.size.min.val - 1)).mpr (by omega) p mem
  have hi := (info.high (out.size.max.val - 1)).mpr (by omega) p mem
  refine ⟨by omega, by omega, ?_⟩
  intro one
  have len := length_le valid
  rw [← info.count, one] at len
  obtain ⟨left, right, eq⟩ := List.append_of_mem mem
  rw [eq, List.length_append, List.length_cons] at len
  have sole : xs = [p] := by
    rw [eq, List.length_eq_zero_iff.mp (show left.length = 0 by omega),
      List.length_eq_zero_iff.mp (show right.length = 0 by omega)]
    rfl
  have l := (info.low (get p.2).size.min.val).mp (by simp [sole])
  have h := (info.high (get p.2).size.max.val).mp (by simp [sole])
  exact ⟨by omega, by omega⟩

private theorem related {label : Choices.Label}
    (all : ∀ p ∈ xs, Choices.Case (Built src d) label out.size out.limits.paths p
      (get p.2).limits.paths) :
    List.Forall₂ (Choices.Case (Built src d) label out.size out.limits.paths) xs (counts get xs) := by
  induction xs with
  | nil => exact .nil
  | cons p xs ih =>
    obtain ⟨head, rest⟩ := List.forall_mem_cons.mp all
    exact .cons head (ih rest)

/-- Built children and a matching stored fold result supply the scanner's case family. -/
theorem tagged_built {s : S} {cases : Slice (Std.U8 × S)}
    (entry : Entry src s (.Tagged cases) out.size out.limits.paths)
    (children : ∀ p ∈ cases.val, ∃ l, Built src d p.2 l (get p.2).size (get p.2).limits.paths)
    (valid : ∀ p ∈ cases.val, Valid (get p.2)) (run : tagged get cases.val = ok out) :
    ∃ l, Built src (d + 1) s l out.size out.limits.paths := by
  obtain ⟨⟨⟨unique, _⟩, _⟩, info⟩ := (tagged_exact valid).accepted run
  obtain ⟨label, childrenAt⟩ := labels unique children
  have family : Choices.Family (Built src d) cases.val label (counts get cases.val)
      out.size out.limits.paths := by
    refine ⟨unique, info.valid.limits.positive, info.count, info.valid.size, related (out := out) ?_⟩
    intro p mem
    exact ⟨_, childrenAt p mem, bounds valid info mem⟩
  exact ⟨_, Layer.tagged entry family⟩

/-- info: 'Anna.TagBounds.tagged_built' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms tagged_built

end Anna.TagBounds
