import Minerva.Verification.DotAgreementDelivery

/-! Model the sorted walk in metis/agreement.rs. A book contains at most
one conflict marker, with payloads strictly below it. Map lookup, split_off
and entry insertion have their ordinary extensional meaning. -/

open Aeneas Aeneas.Std

noncomputable section

namespace Minerva.Verification.DotAgreement.Scan

open DotFunCausalMerge DotFunCausalMergeEntries DeliveryProjection EffectTransport

local instance : LinearOrder Dot := dotOrder
open scoped Classical

variable {V : Type}

def Clear (a : Book V) (d : Dot) : Prop := ∀ e, e ≤ d → a e ≠ .conflict

def clip (a : Book V) (d : Dot) : Book V :=
  fun e => if e < d then a e else if e = d then .conflict else .empty

def mark (d : Dot) (x : Cell V) : Book V := fun e => if e = d then x else .empty

def rows (xs : List (Dot × V)) : Book V := fun d =>
  match read d xs with
  | none => .empty
  | some v => .live v

private theorem below {xs : List (Dot × V)} {d : Dot} (later : ∀ x ∈ xs, d < x.1)
    {q : Dot} (le : q ≤ d) : rows xs q = .empty := by
  unfold rows
  cases h : read q xs with
  | none => rfl
  | some v => exact (le.not_gt (later (q, v) (read_mem h))).elim

variable [DecidableEq V]

/-- A vacant entry is installed, equal values keep the old binding, and
conflict drops the entire suffix. A peer can supply its marker directly. -/
def step (a : Book V) (d : Dot) (x : Cell V) : Book V :=
  if Clear a d then
    let next := (a d).combine x
    if next = .conflict then clip a d else Function.update a d next
  else a

def walk (a : Book V) : List (Dot × V) → Book V
  | [] => a
  | (d, v) :: tail =>
    if Clear a d then
      let next := step a d (.live v)
      if next d = .conflict then next else walk next tail
    else a

omit [DecidableEq V] in
private theorem stable {a : Book V} (normal : trim a = a) (d : Dot) :
    ¬ ClearBefore a d → a d = .empty := by
  intro blocked
  exact (congrFun normal d).symm.trans (by simp [trim, blocked])

private theorem skip {a b : Book V} {d : Dot} (normal : trim a = a)
    (blocked : ¬ Clear a d) (quiet : ∀ q, q < d → b q = .empty) :
    reduce a b = a := by
  have eq : trim a = trim (combine a b) := by
    have agree (q : Dot) (good : ClearBefore a q) : a q = combine a b q := by
      by_cases lt : q < d
      · rw [combine, quiet q lt]
        cases a q <;> rfl
      have bad : a q = .conflict := by
        by_contra ok
        apply blocked
        intro e le
        rcases (le.trans (le_of_not_gt lt)).eq_or_lt with rfl | l
        · exact ok
        · exact good e l
      rw [combine, bad]
      cases b q <;> rfl
    exact trim_congr agree
  exact eq.symm.trans normal

private theorem step_exact {a : Book V} (normal : trim a = a) (d : Dot) (x : Cell V) :
    step a d x = reduce a (mark d x) := by
  by_cases clear : Clear a d
  · let next := (a d).combine x
    have update : combine a (mark d x) = Function.update a d next := by
      funext q
      by_cases eq : q = d
      · subst q; simp [combine, mark, next]
      rw [combine, Function.update_of_ne eq]
      simp only [mark, if_neg eq]
      cases a q <;> rfl
    have before (q : Dot) (le : q ≤ d) : ClearBefore (Function.update a d next) q := by
      intro e lt
      rw [Function.update_of_ne (ne_of_lt (lt_of_lt_of_le lt le))]
      exact clear e (le_trans lt.le le)
    rw [step, if_pos clear, reduce, update]
    change (if next = .conflict then clip a d else Function.update a d next) = _
    funext q
    by_cases earlier : q ≤ d
    · rw [trim, if_pos (before q earlier)]
      rcases earlier.eq_or_lt with rfl | lt
      · split <;> simp_all only [clip, lt_self_iff_false, if_false, if_true, Function.update_self]
      · split <;> simp [clip, lt, ne_of_lt lt]
    · have lt := lt_of_not_ge earlier
      by_cases conflict : next = .conflict
      · have blocked : ¬ ClearBefore (Function.update a d next) q :=
          fun ok => ok d lt (by simp [conflict])
        rw [if_pos conflict, trim, if_neg blocked]
        simp [clip, not_lt_of_ge lt.le, ne_of_gt lt]
      · rw [if_neg conflict, trim]
        split
        · rfl
        · next notClear =>
          have blocked : ¬ ClearBefore a q := by
            intro ok
            apply notClear
            intro e l
            by_cases eq : e = d
            · subst e; simpa using conflict
            · rw [Function.update_of_ne eq]; exact ok e l
          rw [Function.update_of_ne (ne_of_gt lt), stable normal q blocked]
  · rw [step, if_neg clear]
    exact (skip normal clear (fun q lt => by simp [mark, ne_of_lt lt])).symm

private theorem cons {xs : List (Dot × V)} {d : Dot} (v : V)
    (later : ∀ x ∈ xs, d < x.1) :
    rows ((d, v) :: xs) = combine (mark d (.live v)) (rows xs) := by
  funext q
  rw [combine]
  rcases lt_trichotomy q d with lt | rfl | gt
  · rw [below later lt.le]
    simp [rows, DotFunCausalMergeEntries.read, lt, mark, ne_of_lt lt, Cell.combine]
  · rw [below later le_rfl]
    simp [rows, DotFunCausalMergeEntries.read, mark, Cell.combine]
  · simp [rows, DotFunCausalMergeEntries.read, mark, ne_of_gt gt, not_lt_of_ge gt.le, Cell.combine]

theorem walk_exact {a : Book V} (normal : trim a = a) {xs : List (Dot × V)}
    (ordered : Ordered xs) : walk a xs = reduce a (rows xs) := by
  induction xs generalizing a with
  | nil =>
    have same : combine a (rows []) = a := by
      funext e
      unfold combine
      cases a e <;> rfl
    rw [walk, reduce, same, normal]
  | cons entry xs ih =>
    obtain ⟨d, v⟩ := entry
    obtain ⟨later, ordered⟩ := List.pairwise_cons.mp ordered
    rw [walk]
    by_cases clear : Clear a d
    · rw [if_pos clear, cons v later]
      let next := step a d (.live v)
      have canon : trim next = next := by
        unfold next
        rw [step_exact normal]
        exact trim_idem _
      have advance : reduce a (combine (mark d (.live v)) (rows xs)) = reduce next (rows xs) := by
        unfold next
        rw [step_exact normal, reduce, ← combine_assoc]
        exact (reduce_left ..).symm
      rw [advance]
      change (if next d = .conflict then next else walk next xs) = _
      split
      · next clash =>
        exact (skip canon (d := d) (fun ok => ok d le_rfl clash)
          (fun q lt => below later lt.le)).symm
      · exact ih canon ordered
    · rw [if_neg clear]
      exact (skip normal clear (fun q lt => by simp [rows, DotFunCausalMergeEntries.read, lt])).symm

/-- Reading a canonical store needs neither its context nor a prior merge. -/
theorem observe_exact (xs : List (Frame V)) {s : Frame V} (canonical : Canonical s.1) :
    walk (summarize xs) s.1.entries.entries = summarize (xs ++ [s]) := by
  rw [walk_exact (a := summarize xs) (trim_idem _) canonical, summarize_append]
  have same : collect [s] = rows s.1.entries.entries := by
    funext d
    change ((rows s.1.entries.entries) d).combine .empty = _
    cases rows s.1.entries.entries d <;> rfl
  have one : summarize [s] = trim (rows s.1.entries.entries) := congrArg trim same
  rw [one, reduce_comm _ (trim _), reduce_left, reduce_comm (rows _)]

def marker : Option Dot → Book V
  | none => fun _ => .empty
  | some d => mark d .conflict

def truncate (a : Book V) : Option Dot → Book V
  | none => a
  | some d => step a d .conflict

/-- The peer's local conflict bounds the walk. A still earlier mismatch
between the two prefixes can replace it. -/
def incorporate (a : Book V) (first : Option Dot) (entries : List (Dot × V)) : Book V :=
  walk (truncate a first) entries

theorem combine_exact (xs ys : List (Frame V)) (first : Option Dot) (entries : List (Dot × V))
    (ordered : Ordered entries) (rep : combine (marker first) (rows entries) = summarize ys) :
    incorporate (summarize xs) first entries = summarize (xs ++ ys) := by
  have initial : truncate (summarize xs) first = reduce (summarize xs) (marker first) := by
    cases first with
    | some d => exact step_exact (trim_idem _) d _
    | none =>
      have same : combine (summarize xs) (marker none) = summarize xs := by
        funext d
        unfold combine
        cases summarize xs d <;> rfl
      exact (congrArg trim same |>.trans (trim_idem _)).symm
  rw [incorporate, initial,
    walk_exact (a := reduce (summarize xs) (marker first)) (trim_idem _) ordered,
    summarize_append, ← rep]
  unfold reduce
  rw [← combine_assoc]
  exact reduce_left ..

end Minerva.Verification.DotAgreement.Scan

/-- info: 'Minerva.Verification.DotAgreement.Scan.walk_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.Scan.walk_exact

/-- info: 'Minerva.Verification.DotAgreement.Scan.observe_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.Scan.observe_exact

/-- info: 'Minerva.Verification.DotAgreement.Scan.combine_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotAgreement.Scan.combine_exact
