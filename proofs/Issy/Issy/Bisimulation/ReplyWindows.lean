import Mathlib.Data.List.Dedup
import Mathlib.Data.List.Infix
import Mathlib.Data.List.Permutation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

/-! Exact contiguous reply windows, projection, and one-identification layouts. -/

namespace Issy.Bisimulation.Quotient.ReplyWindow

open List

variable {α : Type*}

/-- A contiguous block whose symbols are a permutation of the requirement.
Set requirements are represented by duplicate-free lists. -/
def ExactWindow (buffer required : List α) : Prop :=
  ∃ n : Fin (buffer.length + 1), ((buffer.drop n.val).take required.length).Perm required

instance [DecidableEq α] (buffer required : List α) : Decidable (ExactWindow buffer required) := by
  unfold ExactWindow
  infer_instance

theorem exactWindow_iff_infix {buffer required : List α} :
    ExactWindow buffer required ↔ ∃ w, w <:+: buffer ∧ w.Perm required := by
  constructor
  · rintro ⟨n, h⟩
    refine ⟨_, ⟨buffer.take n.val, (buffer.drop n.val).drop required.length, ?_⟩, h⟩
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  · rintro ⟨w, ⟨before, after, rfl⟩, h⟩
    refine ⟨⟨before.length, by simp; omega⟩, ?_⟩
    change (((before ++ w ++ after).drop before.length).take required.length).Perm required
    rw [List.append_assoc, List.drop_left, ← h.length_eq, List.take_left]
    exact h

theorem ExactWindow.of_infix {buffer w required : List α} (h : w <:+: buffer)
    (perm : w.Perm required) : ExactWindow buffer required :=
  exactWindow_iff_infix.mpr ⟨_, h, perm⟩

/-- Deleting symbols outside a subalphabet retains the part of an exact window in that
subalphabet, including an empty window if every required symbol was deleted. -/
theorem ExactWindow.filter {buffer required : List α} (h : ExactWindow buffer required)
    (keep : α → Bool) : ExactWindow (buffer.filter keep) (required.filter keep) := by
  obtain ⟨w, hinfix, hperm⟩ := exactWindow_iff_infix.mp h
  exact ExactWindow.of_infix (hinfix.filter keep) (hperm.filter keep)

/-- Projection simultaneously preserves every exact window and weakly reduces storage. -/
theorem projection {buffer : List α} {family : List α → Prop}
    (cover : ∀ required, family required → ExactWindow buffer required) (keep : α → Bool) :
    (buffer.filter keep).length ≤ buffer.length ∧
      ∀ required, family required → ExactWindow (buffer.filter keep) (required.filter keep) :=
  ⟨List.length_filter_le .., fun required h => (cover required h).filter keep⟩

/-- Length lower bounds for complementary projections add in a shared buffer. -/
theorem projection_additive_lower_bound {buffer : List α} {family : List α → Prop}
    (cover : ∀ required, family required → ExactWindow buffer required) (keep : α → Bool)
    {left right : Nat}
    (lowerLeft : ∀ w, (∀ required, family required → ExactWindow w (required.filter keep)) →
      left ≤ w.length)
    (lowerRight : ∀ w, (∀ required, family required →
      ExactWindow w (required.filter fun a => !(keep a))) → right ≤ w.length) :
    left + right ≤ buffer.length := by
  rw [List.length_eq_length_filter_add keep]
  exact Nat.add_le_add (lowerLeft _ (projection cover keep).2)
    (lowerRight _ (projection cover fun a => !(keep a)).2)

/-- Projection preserves the global multiplicity of each retained symbol. -/
theorem projection_count [DecidableEq α] {keep : α → Bool} {a : α} (ha : keep a = true)
    (buffer : List α) : (buffer.filter keep).count a = buffer.count a :=
  List.count_filter ha

/-- Every source interval requires one copy of each of its image symbols at the destination. -/
def CoversIntervalSupports [DecidableEq α] (source destination : List α) : Prop :=
  ∀ interval, interval <:+: source → ExactWindow destination interval.dedup

theorem CoversIntervalSupports.mapped_interval {β : Type*} [DecidableEq β]
    {source : List α} {destination : List β} {q : α → β}
    (cover : CoversIntervalSupports (source.map q) destination)
    {interval : List α} (h : interval <:+: source) :
    ExactWindow destination (interval.map q).dedup :=
  cover _ (h.map q)

/-- The report's one-identification layout for the image `A x B x C`. -/
def singleIdentificationLayout (A B C : List α) (x : α) : List α :=
  ((A ++ x :: B) ++ C) ++ C.dropLast.reverse ++ x :: (B.drop 1).reverse

private theorem singleIdentificationLayout_prefix (A B C : List α) (x : α) :
    ((A ++ x :: B) ++ C) <+: singleIdentificationLayout A B C x :=
  (List.prefix_append _ _).trans (List.prefix_append _ _)

private theorem infix_of_suffix_prefix {left right L R : List α}
    (hl : left <:+ L) (hr : right <+: R) : left ++ right <:+: L ++ R :=
  List.infix_append_iff.mpr (Or.inr (Or.inr ⟨_, _, rfl, hl, hr⟩))

private theorem suffix_at_first_copy {left A B : List α} {x : α}
    (hl : left <:+ A ++ x :: B) :
    left <:+ B ∨ ∃ a, a <:+ A ∧ left = a ++ x :: B := by
  obtain ⟨before, hb⟩ := hl
  rcases List.append_eq_append_iff.mp hb with ⟨a, ha, hleft⟩ | ⟨rest, _, hrest⟩
  · exact Or.inr ⟨a, ⟨before, ha.symm⟩, hleft⟩
  · rcases List.suffix_cons_iff.mp (show left <:+ x :: B from ⟨rest, hrest.symm⟩) with h | h
    · exact Or.inr ⟨[], List.nil_suffix, h⟩
    · exact Or.inl h

private theorem reverse_suffix_at_turn (C : List α) : C.reverse <:+ C ++ C.dropLast.reverse := by
  by_cases hC : C = []
  · simp [hC]
  · have heq : C.reverse = C.getLast hC :: C.dropLast.reverse := by
      have h := congrArg List.reverse (List.dropLast_append_getLast hC)
      simpa using h.symm
    refine ⟨C.dropLast, ?_⟩
    rw [heq]
    change C.dropLast ++ ([C.getLast hC] ++ C.dropLast.reverse) = C ++ C.dropLast.reverse
    rw [← List.append_assoc, List.dropLast_append_getLast hC]

private theorem proper_suffix_of_drop_one {left B : List α} (h : left <:+ B) (ne : left ≠ B) :
    left <:+ B.drop 1 := by
  cases B with
  | nil => exact False.elim (ne (h.eq_of_length_le (by simp)))
  | cons b B => exact (List.suffix_cons_iff.mp h).resolve_left ne

private theorem exactWindow_of_nodup_support [DecidableEq α] {w source buffer : List α}
    (contiguous : w <:+: buffer) (distinct : w.Nodup)
    (support : ∀ a, a ∈ w ↔ a ∈ source) : ExactWindow buffer source.dedup :=
  ExactWindow.of_infix contiguous <| (List.perm_ext_iff_of_nodup distinct (List.nodup_dedup _)).mpr
    fun a => (support a).trans List.mem_dedup.symm

private theorem singleIdentificationLayout_second_copy [DecidableEq α]
    {A B C left right : List α} {x : α} (distinct : ((A ++ x :: B) ++ C).Nodup)
    (hl : left <:+ B) (hr : right <+: C) :
    ExactWindow (singleIdentificationLayout A B C x) (left ++ x :: right).dedup := by
  have moved : (left ++ x :: right).Perm (x :: (left ++ right)) := List.perm_middle
  have hsub : x :: (left ++ right) <+ (A ++ x :: B) ++ C := by
    rw [List.append_assoc, List.cons_append]
    exact ((hl.sublist.append hr.sublist).cons_cons x).trans (List.sublist_append_right _ _)
  rw [(moved.symm.nodup (List.Nodup.sublist hsub distinct)).dedup]
  by_cases hfull : left = B
  · subst left
    have h : x :: (B ++ right) <:+: (A ++ x :: B) ++ C := by
      rw [List.append_assoc, List.cons_append]
      exact (List.cons_prefix_cons.mpr ⟨rfl, (List.prefix_self_append_iff).mpr hr⟩).isInfix.trans
        List.infix_append_right
    exact ExactWindow.of_infix (h.trans (singleIdentificationLayout_prefix A B C x).isInfix) moved.symm
  · have hp : left.reverse <+: (B.drop 1).reverse := (proper_suffix_of_drop_one hl hfull).reverse
    have hs : right.reverse <:+ C ++ C.dropLast.reverse := hr.reverse.trans (reverse_suffix_at_turn C)
    have h : right.reverse ++ x :: left.reverse <:+: singleIdentificationLayout A B C x := by
      have htail : right.reverse ++ x :: left.reverse <:+:
          (C ++ C.dropLast.reverse) ++ x :: (B.drop 1).reverse :=
        infix_of_suffix_prefix hs (List.cons_prefix_cons.mpr ⟨rfl, hp⟩)
      simpa only [singleIdentificationLayout, List.append_assoc] using
        (List.infix_append_of_infix_right (l₂ := A ++ x :: B) htail)
    exact ExactWindow.of_infix h (by simpa using List.reverse_perm (left ++ x :: right))

/-- The explicit layout covers all intervals, with deduplication applied to the source interval.
The list consisting of one copy of `x` and all three blocks must be duplicate-free. -/
theorem singleIdentificationLayout_covers [DecidableEq α] {A B C : List α} {x : α}
    (distinct : ((A ++ x :: B) ++ C).Nodup) :
    CoversIntervalSupports ((A ++ x :: B) ++ x :: C) (singleIdentificationLayout A B C x) := by
  have fitPrefix {w : List α} (h : w <:+: (A ++ x :: B) ++ C) :
      ExactWindow (singleIdentificationLayout A B C x) w.dedup := by
    rw [(h.nodup distinct).dedup]
    exact ExactWindow.of_infix
      (h.trans (singleIdentificationLayout_prefix A B C x).isInfix) (List.Perm.refl _)
  intro interval hi
  rcases List.infix_append_iff_ne_nil.mp hi with hl | hr | ⟨left, right, _, hn, rfl, hl, hr⟩
  · exact fitPrefix (List.infix_append_of_infix_left hl)
  · rcases List.infix_cons_iff.mp hr with hr | hr
    · rcases List.prefix_cons_iff.mp hr with rfl | ⟨right, rfl, hrC⟩
      · exact fitPrefix List.nil_infix
      · exact singleIdentificationLayout_second_copy distinct List.nil_suffix hrC
    · exact fitPrefix (List.infix_append_of_infix_right hr)
  · obtain ⟨r, rfl, hrC⟩ := (List.prefix_cons_iff.mp hr).resolve_left hn
    rcases suffix_at_first_copy hl with hs | ⟨a, ha, rfl⟩
    · exact singleIdentificationLayout_second_copy distinct hs hrC
    · have w : (a ++ x :: B) ++ r <:+: (A ++ x :: B) ++ C :=
        infix_of_suffix_prefix (List.suffix_append_self_iff.mpr ha) hrC
      refine exactWindow_of_nodup_support
        (w.trans (singleIdentificationLayout_prefix A B C x).isInfix) (w.nodup distinct) ?_
      intro u
      simp only [List.mem_append, List.mem_cons]
      tauto

/-- With nonempty `B` and `C`, the layout costs `|B| + |C| - 2` extra cells. -/
theorem singleIdentificationLayout_length {A B C : List α} {x : α}
    (hB : B ≠ []) (hC : C ≠ []) :
    (singleIdentificationLayout A B C x).length =
      ((A ++ x :: B) ++ x :: C).length + B.length + C.length - 2 := by
  have b := List.length_pos_iff.mpr hB
  have c := List.length_pos_iff.mpr hC
  simp only [singleIdentificationLayout, List.length_append, List.length_cons, List.length_reverse,
    List.length_dropLast, List.length_drop]
  omega

theorem CoversIntervalSupports.reverse [DecidableEq α] {source buffer : List α}
    (cover : CoversIntervalSupports source buffer) : CoversIntervalSupports source.reverse buffer.reverse := by
  intro interval h
  have rev : interval.reverse <:+: source := by simpa using h.reverse
  obtain ⟨w, hw, hperm⟩ := exactWindow_iff_infix.mp (cover _ rev)
  exact ExactWindow.of_infix hw.reverse
    ((List.reverse_perm w).trans (hperm.trans (List.reverse_perm interval).dedup))

/-- Choosing the forward or reversed construction gives the report's shorter upper bound. -/
theorem singleIdentification_upper_bound [DecidableEq α] {A B C : List α} {x : α}
    (distinct : ((A ++ x :: B) ++ C).Nodup) (hA : A ≠ []) (hB : B ≠ []) (hC : C ≠ []) :
    ∃ buffer, CoversIntervalSupports ((A ++ x :: B) ++ x :: C) buffer ∧
      buffer.length = ((A ++ x :: B) ++ x :: C).length + B.length + min A.length C.length - 2 := by
  by_cases hCA : C.length ≤ A.length
  · exact ⟨singleIdentificationLayout A B C x, singleIdentificationLayout_covers distinct,
      by simpa [Nat.min_eq_right hCA] using singleIdentificationLayout_length (A := A) (x := x) hB hC⟩
  · have hAC : A.length ≤ C.length := by omega
    have hperm : (((A ++ x :: B) ++ C).reverse).Perm ((C.reverse ++ x :: B.reverse) ++ A.reverse) := by
      simpa [List.cons_append, List.append_assoc] using
        ((List.perm_middle (a := x) (l₁ := B.reverse) (l₂ := A.reverse)).append_left C.reverse)
    have hSource : ((A ++ x :: B) ++ x :: C).reverse = (C.reverse ++ x :: B.reverse) ++ x :: A.reverse := by
      simp [List.cons_append, List.append_assoc]
    have hc := singleIdentificationLayout_covers (hperm.nodup (List.nodup_reverse.mpr distinct))
    have hlen := singleIdentificationLayout_length (A := C.reverse) (x := x)
      (B := B.reverse) (C := A.reverse) (by simpa using hB) (by simpa using hA)
    rw [← hSource] at hc hlen
    refine ⟨(singleIdentificationLayout C.reverse B.reverse A.reverse x).reverse,
      by simpa using hc.reverse, ?_⟩
    simpa only [List.length_reverse, Nat.min_eq_left hAC] using hlen

/-- The construction covers every interval of the report's seven-cell source using eight cells. -/
theorem sevenSourceInterval_upper :
    CoversIntervalSupports ([0, 1, 2, 3, 2, 4, 5] : List (Fin 6)) [0, 1, 2, 3, 4, 5, 4, 2] :=
  singleIdentificationLayout_covers (A := ([0, 1] : List (Fin 6))) (B := [3]) (C := [4, 5])
    (x := 2) (by decide +kernel)

section Controls

abbrev Letter := Fin 5

def SmallWindows (b : List Letter) : Prop :=
  ExactWindow b [1,2] ∧ ExactWindow b [1,3] ∧ ExactWindow b [2,3] ∧
    ExactWindow b [0,1,2,3] ∧ ExactWindow b [1,2,3,4]

instance (b : List Letter) : Decidable (SmallWindows b) := by unfold SmallWindows; infer_instance

def alphabet : List Letter := [0,1,2,3,4]

def Covers (b : List Letter) : Prop := SmallWindows b ∧ ExactWindow b alphabet

instance (b : List Letter) : Decidable (Covers b) := by unfold Covers; infer_instance

/-- This seven-cell packing contains each of the six exact contiguous reply sets. -/
theorem seven : Covers [0,1,2,3,1,4,0] := by decide +kernel

/-- The five-distinct-letter window occupies one of the two ends in a six-cell buffer. -/
private theorem end_window (a b c d e f : Letter) (h : ExactWindow [a,b,c,d,e,f] alphabet) :
    [a,b,c,d,e] ∈ alphabet.permutations' ∨ [b,c,d,e,f] ∈ alphabet.permutations' := by
  obtain ⟨n, perm⟩ := h
  have eq := perm.length_eq
  simp only [List.length_take, List.length_drop] at eq
  change min 5 (6 - n.val) = 5 at eq
  have cases : n.val = 0 ∨ n.val = 1 := by omega
  rcases cases with atStart | atEnd
  · left
    rw [atStart] at perm
    exact List.mem_permutations'.2 perm
  · right
    rw [atEnd] at perm
    exact List.mem_permutations'.2 perm

/-- With the five-permutation fixed, only its one extra end cell can vary.
The finite check covers 120 permutations, five symbols and both ends. -/
private theorem end_exhaustion (x : Letter) :
    alphabet.permutations'.all
      (fun w => !decide (SmallWindows (x :: w)) && !decide (SmallWindows (w ++ [x]))) = true := by
  fin_cases x <;> decide +kernel

private theorem sixLetters (a b c d e f : Letter) : ¬ Covers [a,b,c,d,e,f] := by
  rintro ⟨small, big⟩
  rcases end_window a b c d e f big with front | back
  · have checks := List.all_eq_true.1 (end_exhaustion f) _ front
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at checks
    exact checks.2 small
  · have checks := List.all_eq_true.1 (end_exhaustion a) _ back
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at checks
    exact checks.1 small

theorem no_six (b : List Letter) (len : b.length = 6) : ¬ Covers b := by
  rcases b with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g,t⟩⟩⟩⟩⟩⟩⟩ <;>
    simp_all [sixLetters]

private theorem exactWindow_append {buffer required : List α} (h : ExactWindow buffer required)
    (tail : List α) : ExactWindow (buffer ++ tail) required := by
  obtain ⟨word, contiguous, perm⟩ := exactWindow_iff_infix.mp h
  exact ExactWindow.of_infix (List.infix_append_of_infix_left contiguous) perm

private theorem covers_append {b : List Letter} (h : Covers b) (tail : List Letter) :
    Covers (b ++ tail) := by
  obtain ⟨⟨h₁,h₂,h₃,h₄,h₅⟩,h₆⟩ := h
  exact ⟨⟨exactWindow_append h₁ tail, exactWindow_append h₂ tail, exactWindow_append h₃ tail,
    exactWindow_append h₄ tail, exactWindow_append h₅ tail⟩, exactWindow_append h₆ tail⟩

/-- Every packing costs at least seven leaf indices, including all shorter buffers. -/
theorem length_ge_seven {b : List Letter} (h : Covers b) : 7 ≤ b.length := by
  by_contra! short
  let pad := List.replicate (6 - b.length) (0 : Letter)
  have full : (b ++ pad).length = 6 := by simp [pad]; omega
  exact no_six _ full (covers_append h pad)

/-- One identification in an injective six-cell source forces a seventh cell. -/
theorem sixSource_optimum :
    let source : List (Fin 6) := [0, 1, 2, 3, 5, 4]
    let project : Fin 6 → Letter := fun i => if h : i.val < 5 then ⟨i.val, h⟩ else 1
    source.Nodup ∧ source.length = 6 ∧
    (∀ a b, project a = project b ↔ a = b ∨ (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1)) ∧
    (∃ w, w.length = 7 ∧ CoversIntervalSupports (source.map project) w) ∧
    (∀ w, CoversIntervalSupports (source.map project) w → 7 ≤ w.length) := by
  intro source project
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_⟩
  · refine ⟨singleIdentificationLayout [0] [2, 3] [4] 1, by decide +kernel, ?_⟩
    exact singleIdentificationLayout_covers (A := [0]) (B := [2, 3]) (C := [4]) (x := 1)
      (by decide +kernel)
  · intro w cover
    have window {interval : List (Fin 6)} {required : List Letter}
        (inSource : interval <:+: source) (perm : ((interval.map project).dedup).Perm required) :
        ExactWindow w required := by
      obtain ⟨actual, contiguous, exactList⟩ :=
        exactWindow_iff_infix.mp (cover.mapped_interval inSource)
      exact ExactWindow.of_infix contiguous (exactList.trans perm)
    exact length_ge_seven
      ⟨⟨window (interval := [1, 2]) (by decide +kernel) (by decide +kernel),
        window (interval := [3, 5]) (by decide +kernel) (by decide +kernel),
        window (interval := [2, 3]) (by decide +kernel) (by decide +kernel),
        window (interval := [0, 1, 2, 3]) (by decide +kernel) (by decide +kernel),
        window (interval := [2, 3, 5, 4]) (by decide +kernel) (by decide +kernel)⟩,
        window (interval := source) List.infix_rfl (by decide +kernel)⟩

private def keepTriangle (a : Letter) : Bool := a == 1 || a == 2 || a == 3

/-- Projecting the existing seven-cell control retains the three exact pair windows. -/
theorem projectedSeven_triangle :
    ExactWindow (α := Letter) [1, 2, 3, 1] [1, 2] ∧
      ExactWindow (α := Letter) [1, 2, 3, 1] [1, 3] ∧
      ExactWindow (α := Letter) [1, 2, 3, 1] [2, 3] := by
  have h₁ : ExactWindow (α := Letter) [0, 1, 2, 3, 1, 4, 0] [1, 2] := seven.1.1
  have h₂ : ExactWindow (α := Letter) [0, 1, 2, 3, 1, 4, 0] [1, 3] := seven.1.2.1
  have h₃ : ExactWindow (α := Letter) [0, 1, 2, 3, 1, 4, 0] [2, 3] := seven.1.2.2.1
  exact ⟨h₁.filter keepTriangle, h₂.filter keepTriangle, h₃.filter keepTriangle⟩

/-- The report's stutter-free rank-four word has the required support and no exact window. -/
theorem rankFour_support_counterexample :
    ([0, 1, 0, 2, 1, 2, 3] : List Letter).dedup.Perm [0, 1, 2, 3] ∧
      ¬ ExactWindow (α := Letter) [0, 1, 0, 2, 1, 2, 3] [0, 1, 2, 3] := by
  decide +kernel

/-- If one of the identified source identifiers recurs elsewhere, the displayed construction
can lose an exact requirement even though the corresponding source interval is duplicate-free. -/
theorem repeatedSource_construction_counterexample :
    let quotient := fun a : Letter => if a = 4 then 0 else a
    let source : List Letter := [1, 0, 4, 2, 4, 3]
    let interval : List Letter := [1, 0, 4, 2]
    (∀ a b, quotient a = quotient b ↔ a = b ∨ (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0)) ∧
      ¬ source.Nodup ∧ interval.Nodup ∧ interval <:+: source ∧
      source.map quotient = [1, 0, 0, 2, 0, 3] ∧
      ¬ ExactWindow (singleIdentificationLayout [1] [0, 2] [3] 0) (interval.map quotient).dedup := by
  decide +kernel

end Controls

end Issy.Bisimulation.Quotient.ReplyWindow

/-- info: 'Issy.Bisimulation.Quotient.ReplyWindow.exactWindow_iff_infix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.ReplyWindow.exactWindow_iff_infix

/-- info: 'Issy.Bisimulation.Quotient.ReplyWindow.ExactWindow.of_infix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.ReplyWindow.ExactWindow.of_infix

/-- info: 'Issy.Bisimulation.Quotient.ReplyWindow.ExactWindow.filter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.ReplyWindow.ExactWindow.filter

/-- info: 'Issy.Bisimulation.Quotient.ReplyWindow.projection' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.ReplyWindow.projection

/-- info: 'Issy.Bisimulation.Quotient.ReplyWindow.projection_additive_lower_bound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.ReplyWindow.projection_additive_lower_bound

/-- info: 'Issy.Bisimulation.Quotient.ReplyWindow.projection_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.ReplyWindow.projection_count

/-- info: 'Issy.Bisimulation.Quotient.ReplyWindow.CoversIntervalSupports.mapped_interval' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.ReplyWindow.CoversIntervalSupports.mapped_interval

/--
info: 'Issy.Bisimulation.Quotient.ReplyWindow.singleIdentificationLayout_covers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.ReplyWindow.singleIdentificationLayout_covers

/-- info: 'Issy.Bisimulation.Quotient.ReplyWindow.singleIdentificationLayout_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.ReplyWindow.singleIdentificationLayout_length

/--
info: 'Issy.Bisimulation.Quotient.ReplyWindow.CoversIntervalSupports.reverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.ReplyWindow.CoversIntervalSupports.reverse

/--
info: 'Issy.Bisimulation.Quotient.ReplyWindow.singleIdentification_upper_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.ReplyWindow.singleIdentification_upper_bound

/--
info: 'Issy.Bisimulation.Quotient.ReplyWindow.sevenSourceInterval_upper' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.ReplyWindow.sevenSourceInterval_upper

/-- info: 'Issy.Bisimulation.Quotient.ReplyWindow.seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.ReplyWindow.seven

/-- info: 'Issy.Bisimulation.Quotient.ReplyWindow.no_six' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.ReplyWindow.no_six

/-- info: 'Issy.Bisimulation.Quotient.ReplyWindow.length_ge_seven' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.ReplyWindow.length_ge_seven

/-- info: 'Issy.Bisimulation.Quotient.ReplyWindow.sixSource_optimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.ReplyWindow.sixSource_optimum

/--
info: 'Issy.Bisimulation.Quotient.ReplyWindow.projectedSeven_triangle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.ReplyWindow.projectedSeven_triangle

/--
info: 'Issy.Bisimulation.Quotient.ReplyWindow.rankFour_support_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.ReplyWindow.rankFour_support_counterexample

/--
info: 'Issy.Bisimulation.Quotient.ReplyWindow.repeatedSource_construction_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Issy.Bisimulation.Quotient.ReplyWindow.repeatedSource_construction_counterexample
