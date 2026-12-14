import Minerva.Verification.DotAgreement

/-! Observe original frames before a causal merge can hide a disagreement. -/

open Aeneas Aeneas.Std

noncomputable section

namespace Minerva.Verification.DotAgreement

open DotFunCausalMerge DeliveryAudit CapturedDelivery DeliveryProjection EffectTransport

local instance : LinearOrder Dot := dotOrder

variable {V : Type}

def observe (s : Frame V) : Book V := fun d =>
  match lookup s d with
  | none => .empty
  | some v => .live v

def collect [DecidableEq V] : List (Frame V) → Book V
  | [] => fun _ => .empty
  | s :: rest => combine (observe s) (collect rest)

def summarize [DecidableEq V] (xs : List (Frame V)) := trim (collect xs)

variable [DecidableEq V]

theorem allows_iff (xs : List (Frame V)) (d : Dot) (v : V) :
    (collect xs d).allows v ↔ ∀ s ∈ xs, ∀ w, lookup s d = some w → w = v := by
  induction xs with
  | nil => simp [collect, Cell.allows]
  | cons a rest ih =>
    rw [collect, combine, Cell.combine_allows, ih, List.forall_mem_cons]
    cases h : lookup a d <;> simp [observe, h, Cell.allows]

/-- A conflict has two original live witnesses. Context-only removals never
supply a value and cannot make such a witness disappear. -/
theorem conflict_iff [Nonempty V] (xs : List (Frame V)) (d : Dot) :
    collect xs d = .conflict ↔
      ∃ a ∈ xs, ∃ b ∈ xs, ∃ v w, lookup a d = some v ∧ lookup b d = some w ∧ v ≠ w := by
  constructor
  · intro conflict
    by_contra none
    apply ((Cell.consistent _).mpr ?_) conflict
    by_cases found : ∃ a ∈ xs, ∃ v, lookup a d = some v
    · obtain ⟨a, ha, v, read⟩ := found
      exact ⟨v, (allows_iff ..).mpr fun b hb w other =>
        Classical.byContradiction fun ne => none ⟨b, hb, a, ha, w, v, other, read, ne⟩⟩
    · obtain ⟨v⟩ := ‹Nonempty V›
      exact ⟨v, (allows_iff ..).mpr fun b hb w other => (found ⟨b, hb, w, other⟩).elim⟩
  · rintro ⟨a, ha, b, hb, v, w, read, other, ne⟩
    by_contra good
    obtain ⟨x, ok⟩ := (Cell.consistent _).mp good
    have same := (allows_iff ..).mp ok
    exact ne ((same a ha v read).trans (same b hb w other).symm)

theorem collect_append (xs ys : List (Frame V)) :
    collect (xs ++ ys) = combine (collect xs) (collect ys) := by
  induction xs with
  | nil => rfl
  | cons s rest ih => rw [List.cons_append, collect, ih, collect, combine_assoc]

theorem summarize_append (xs ys : List (Frame V)) :
    summarize (xs ++ ys) = reduce (summarize xs) (summarize ys) := by
  rw [summarize, collect_append, reduce, summarize, summarize, trim_combine]

/-- A single clean result characterizes agreement in both orders of
every pair of actual captured byte calls, including the entire context. -/
theorem generated_iff {xs : List (Frame Std.U8)} (valid : ∀ a ∈ xs, Valid a) :
    (¬ ∃ d, summarize xs d = .conflict) ↔
      ∀ a ∈ xs, ∀ b ∈ xs, SameResult bytes a b := by
  simp only [summarize, trim_conflict, first_exists]
  constructor
  · intro clean a ha b hb
    apply (bytes_iff (valid a ha) (valid b hb)).mpr
    intro d v w left right
    by_contra ne
    exact clean ⟨d, (conflict_iff ..).mpr ⟨a, ha, b, hb, v, w, left, right, ne⟩⟩
  · rintro same ⟨d, bad⟩
    obtain ⟨a, ha, b, hb, v, w, left, right, ne⟩ := (conflict_iff ..).mp bad
    exact ne ((bytes_iff (valid a ha) (valid b hb)).mp (same a ha b hb) d v w left right)

theorem singleton (d : Dot) (v : Std.U8) : collect [probe d v] = single d v := by
  funext e
  by_cases same : e = d <;> simp [collect, combine, observe, probe_read, same, Cell.combine, single]

/-- Any exact cache for arbitrary valid continuations must distinguish
different summaries. The empty continuation and captured singletons suffice. -/
theorem continuation_iff (xs ys : List (Frame Std.U8)) :
    summarize xs = summarize ys ↔
      ∀ more : List (Frame Std.U8), (∀ m ∈ more, Valid m) → ∀ d,
        (summarize (xs ++ more) d = .conflict ↔ summarize (ys ++ more) d = .conflict) := by
  letI : Nontrivial Std.U8 := ⟨0#u8, 1#u8, by decide⟩
  constructor
  · intro same more _ d
    rw [summarize_append, summarize_append, same]
  · intro tests
    apply (singleton_tests ..).mpr
    constructor
    · intro d
      simpa only [List.append_nil, summarize, trim_conflict] using tests [] (by simp) d
    · intro d v
      have valid : ∀ m ∈ [probe d v], Valid m := by simpa using probe_valid d v
      simpa only [summarize, collect_append, singleton, trim_conflict] using
        tests [probe d v] valid d

end Minerva.Verification.DotAgreement

/-- info: 'Minerva.Verification.DotAgreement.allows_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.allows_iff

/-- info: 'Minerva.Verification.DotAgreement.conflict_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.conflict_iff

/-- info: 'Minerva.Verification.DotAgreement.collect_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.collect_append

/-- info: 'Minerva.Verification.DotAgreement.summarize_append' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.summarize_append

/-- info: 'Minerva.Verification.DotAgreement.generated_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.generated_iff

/-- info: 'Minerva.Verification.DotAgreement.continuation_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.continuation_iff

/-- info: 'Minerva.Verification.DotAgreement.singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.singleton
