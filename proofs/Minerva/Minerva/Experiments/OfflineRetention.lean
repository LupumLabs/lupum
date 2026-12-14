import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

/-! One authenticated station. Indices are operation numbers minus one.
Only successful serialized commits enter the log. The window is fixed at
enrollment. Recovering an older head or changing policy is outside this model. -/

namespace Minerva.Experiments.OfflineRetention

variable {Q R : Type}

structure Window (Q R : Type) where
  retired : Nat
  suffix : List (Q × R)
  deriving DecidableEq

inductive Answer (R : Type) where
  | expired
  | replay (receipt : R)
  | conflict
  | absent
  deriving DecidableEq

def compact (width : Nat) (log : List (Q × R)) : Window Q R :=
  let cut := log.length - width
  ⟨cut, log.drop cut⟩

def Window.spent (w : Window Q R) := w.retired + w.suffix.length

def Window.commit (width : Nat) (w : Window Q R) (entry : Q × R) : Window Q R :=
  let next := compact width (w.suffix ++ [entry])
  ⟨w.retired + next.retired, next.suffix⟩

theorem spent_compact (width : Nat) (log : List (Q × R)) :
    (compact width log).spent = log.length := by
  simp only [Window.spent, compact, List.length_drop]
  omega

/-- Online eviction agrees with compacting the whole authoritative history. -/
theorem commit_compact (width : Nat) (log : List (Q × R)) (entry : Q × R) :
    (compact width log).commit width entry = compact width (log ++ [entry]) := by
  simp only [Window.commit, compact, List.length_append, List.length_cons, List.length_nil,
    List.length_drop]
  rw [← List.drop_append_of_le_length (Nat.sub_le log.length width), List.drop_drop]
  congr 1
  · omega
  · congr 1
    omega

theorem continue_compact (width : Nat) (log more : List (Q × R)) :
    more.foldl (Window.commit width) (compact width log) = compact width (log ++ more) := by
  induction more generalizing log with
  | nil => simp
  | cons head tail ih => rw [List.foldl_cons, commit_compact, ih]; simp

variable [DecidableEq Q]

private def compareEntry (q : Q) : Option (Q × R) → Answer R
  | none => .absent
  | some (winner, receipt) => if q = winner then .replay receipt else .conflict

def Window.lookup (w : Window Q R) (i : Nat) (q : Q) : Answer R :=
  if i < w.retired then .expired else compareEntry q w.suffix[i - w.retired]?

theorem lookup_compact (width : Nat) (log : List (Q × R)) (i : Nat) (q : Q) :
    (compact width log).lookup i q =
      if i < log.length - width then .expired else
        match log[i]? with
        | none => .absent
        | some (winner, receipt) => if q = winner then .replay receipt else .conflict := by
  simp only [Window.lookup, compact, List.getElem?_drop]
  split
  · rfl
  · next h => rw [Nat.add_sub_of_le (Nat.le_of_not_lt h)]; cases log[i]? <;> rfl

theorem absent_iff (w : Window Q R) (i : Nat) (q : Q) :
    w.lookup i q = .absent ↔ w.spent ≤ i := by
  simp only [Window.lookup, Window.spent]
  split
  · simp; omega
  · cases h : w.suffix[i - w.retired]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp h
      simp [compareEntry]; omega
    | some entry =>
      obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp h
      simp [compareEntry, apply_ite, show ¬ w.retired + w.suffix.length ≤ i by omega]
      split <;> simp

/-- The entire eligible record is observable, including receipt fields that
a rendering of the allocated interval might hide. -/
theorem lookup_ext [Nonempty Q] (a b : Window Q R) :
    (∀ i q, a.lookup i q = b.lookup i q) ↔ a = b := by
  refine ⟨fun same => ?_, by rintro rfl; simp⟩
  obtain ⟨q⟩ := ‹Nonempty Q›
  have cut : a.retired = b.retired := by
    have expired (w : Window Q R) (i : Nat) : w.lookup i q = .expired ↔ i < w.retired := by
      unfold Window.lookup
      split
      · next h => simp [h]
      · next h =>
          cases w.suffix[i - w.retired]? <;> simp [compareEntry, h]
          split <;> simp
    have both (i : Nat) : i < a.retired ↔ i < b.retired := by
      rw [← expired, ← expired, same]
    have := both a.retired
    have := both b.retired
    omega
  have records : a.suffix = b.suffix := by
    apply List.ext_getElem?
    intro j
    have answers (x : Q) := same (a.retired + j) x
    simp only [Window.lookup, ← cut, Nat.not_lt.mpr (Nat.le_add_right _ _),
      if_false, Nat.add_sub_cancel_left] at answers
    cases left : a.suffix[j]? with
    | none =>
      cases right : b.suffix[j]? with
      | none => rfl
      | some pair => simpa [left, right, compareEntry] using answers pair.1
    | some pair =>
      have replay := answers pair.1
      cases right : b.suffix[j]? <;> simp [left, right, compareEntry] at replay
      split at replay
      · exact congrArg some (Prod.ext (by assumption) (Answer.replay.inj replay))
      · contradiction
  cases a; cases b; congr

/-- A new reader can shorten a horizon. Even one extra promised slot needs
evidence outside the old window in the worst case. -/
theorem rewindow_iff (old new : Nat) :
    (∃ convert : Window Bool Unit → Window Bool Unit,
      ∀ log, convert (compact old log) = compact new log) ↔ new ≤ old := by
  constructor
  · rintro ⟨convert, correct⟩
    by_contra h
    let padding := List.replicate old (false, ())
    have hidden : compact old ((false, ()) :: padding) = compact old ((true, ()) :: padding) := by
      simp [compact, padding]
    have exposed := (correct _).symm.trans ((congrArg convert hidden).trans (correct _))
    have cut : old + 1 - new = 0 := by omega
    simp [compact, padding, cut] at exposed
  · intro shrink
    refine ⟨fun w =>
      let next := compact new w.suffix
      ⟨w.retired + next.retired, next.suffix⟩, fun log => ?_⟩
    simp only [compact, List.length_drop, List.drop_drop]
    have cut : log.length - old + (log.length - (log.length - old) - new) =
        log.length - new := by omega
    rw [cut]

/-- Independent choices in a fixed projection. The first component chooses
an empty range on either side of a permanent seed. The second records which
old instances an origin predicate selected before their payloads arrive. -/
abbrev Choices (n m : Nat) := (Fin n → Bool) × (Fin m → Bool)

variable {n m : Nat}

def gaps (choices : Choices n m) : List ((Nat × Bool) × Unit) :=
  List.ofFn fun i => ((i.val, choices.1 i), ())

/-- A stale singleton appears exactly when its removal did not precede it. -/
def visibleAfterOffer (choices : Choices n m) (dot : Fin m) : Bool := !choices.2 dot

/-- Querying only the left gap at each revision and offering one old dot at
a time already forces the product bound. No independent side channel is free. -/
theorem joint_lower_bound {bits : Nat} (save : Choices n m → Fin bits → Bool)
    (retry : (Fin bits → Bool) → Fin n → Answer Unit)
    (offer : (Fin bits → Bool) → Fin m → Bool)
    (exact : ∀ h i, retry (save h) i = (compact n (gaps h)).lookup i.val (i.val, false))
    (faithful : ∀ h d, offer (save h) d = visibleAfterOffer h d) :
    n + m ≤ bits := by
  have inj : Function.Injective save := by
    intro a b eq
    apply Prod.ext
    · funext i
      have obs := (exact a i).symm.trans ((congrArg (fun s => retry s i) eq).trans (exact b i))
      simp [lookup_compact, gaps, i.isLt] at obs
      cases ha : a.1 i <;> cases hb : b.1 i <;> simp [ha, hb] at obs ⊢
    · funext d
      have obs := (faithful a d).symm.trans ((congrArg (fun s => offer s d) eq).trans (faithful b d))
      simpa [visibleAfterOffer] using obs
  have card := Fintype.card_le_of_injective save inj
  apply (Nat.pow_le_pow_iff_right (a := 2) (by decide)).mp
  simpa [Choices, Fintype.card_fun, pow_add] using card

end Minerva.Experiments.OfflineRetention

/-- info: 'Minerva.Experiments.OfflineRetention.spent_compact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineRetention.spent_compact

/-- info: 'Minerva.Experiments.OfflineRetention.commit_compact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineRetention.commit_compact

/-- info: 'Minerva.Experiments.OfflineRetention.continue_compact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineRetention.continue_compact

/-- info: 'Minerva.Experiments.OfflineRetention.lookup_compact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineRetention.lookup_compact

/-- info: 'Minerva.Experiments.OfflineRetention.absent_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineRetention.absent_iff

/-- info: 'Minerva.Experiments.OfflineRetention.lookup_ext' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineRetention.lookup_ext

/-- info: 'Minerva.Experiments.OfflineRetention.rewindow_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineRetention.rewindow_iff

/-- info: 'Minerva.Experiments.OfflineRetention.joint_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.OfflineRetention.joint_lower_bound
