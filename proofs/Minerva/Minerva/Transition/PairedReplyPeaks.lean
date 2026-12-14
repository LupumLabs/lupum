import Minerva.Transition.PairedRowBudget
import Std.Data.HashSet.Lemmas

set_option autoImplicit false

/-! # Batched replies of a priced command

Continuation keys pair a reply with a state in its successor view. The
affordable batch combines the attained spends at each key. The support batch
stores the keys of returning outcomes for a history whose spend is saturated.
-/

namespace Minerva.Transition.PairedRowBudget

open Minerva.Transition.TypedExitTesting (Interface)
open Minerva.Transition.PairedRowSpend (Pricing Maxima advance maxima_equivalent Equivalent)

universe i
variable {I : Interface.{i}} {v : I.View} {b : Nat} {p : Pricing I}

private abbrev ReplyTarget (a : I.Command v) := Σ r : I.Response a, I.State (I.next r)

-- The list gives the specification of the folded rows and is used only in proofs.
private def incomingTotals (T : Table p) (peaks : Peaks I b v) (a : I.Command v) :
    List (ReplyTarget a × Nat) :=
  (T.states v).flatMap fun s =>
    (peaks s).toList.flatMap fun past =>
      (T.rows s a).filterMap fun
        | (.inl target, inc) => some (target, past.val + inc)
        | (.inr _, _) => none

private theorem mem_incomingTotals_iff (T : Table p) (peaks : Peaks I b v) (a : I.Command v)
    (r : I.Response a) (t : I.State (I.next r)) (k : Nat) :
    (⟨r, t⟩, k) ∈ incomingTotals T peaks a ↔ advance p peaks.history a r t k := by
  simp only [incomingTotals, List.mem_flatMap, Option.mem_toList, List.mem_filterMap]
  constructor
  · rintro ⟨s, _, past, present, ⟨o, inc⟩, row, eq⟩
    rcases o with delivered | reason
    · change some (delivered, past.val + inc) = some ((⟨r, t⟩ : ReplyTarget a), k) at eq
      obtain ⟨same, total⟩ := Prod.mk.inj (Option.some.inj eq)
      subst delivered
      exact ⟨s, past.val, inc, Option.map_eq_some_iff.2 ⟨past, present, rfl⟩,
        (T.exactRow ..).1 row, total.symm⟩
    · cases eq
  · rintro ⟨s, past, inc, reached, row, rfl⟩
    obtain ⟨j, present, rfl⟩ := Option.map_eq_some_iff.1 reached
    exact ⟨s, T.allStates s, j, present, (.inl ⟨r, t⟩, inc), (T.exactRow ..).2 row, rfl⟩

private def amountsAt {S : Type i} [DecidableEq S] (incoming : List (S × Nat)) (t : S) : List Nat :=
  incoming.filterMap fun (u, k) => if u = t then some k else none

private theorem mem_amountsAt_iff {S : Type i} [DecidableEq S] (incoming : List (S × Nat))
    (t : S) (k : Nat) : k ∈ amountsAt incoming t ↔ (t, k) ∈ incoming := by
  simp only [amountsAt, List.mem_filterMap]
  constructor
  · rintro ⟨⟨u, j⟩, listed, eq⟩
    change (if u = t then some j else none) = some k at eq
    by_cases same : u = t
    · subst u
      simp at eq
      subst j
      exact listed
    · simp [same] at eq
  · intro listed
    exact ⟨(t, k), listed, by simp⟩

variable [stateEq : ∀ w, DecidableEq (I.State w)] [stateHash : ∀ w, Hashable (I.State w)]

local instance replyTargetDecidableEq (a : I.Command v) [DecidableEq (I.Response a)] :
    DecidableEq (ReplyTarget a) :=
  @Sigma.instDecidableEqSigma _ _ (inferInstance : DecidableEq (I.Response a))
    (fun r => stateEq (I.next r))

local instance replyTargetHash (a : I.Command v) [Hashable (I.Response a)] :
    Hashable (ReplyTarget a) where
  hash x := mixHash (hash x.1) ((stateHash (I.next x.1)).hash x.2)

private abbrev ArrivalIndex (a : I.Command v) [DecidableEq (I.Response a)]
    [Hashable (I.Response a)] := Std.HashMap (ReplyTarget a) Nat

section ArrivalFold

variable {a : I.Command v} [DecidableEq (I.Response a)] [Hashable (I.Response a)]

@[inline] private def tally (index : ArrivalIndex a) (target : ReplyTarget a)
    (total : Nat) : ArrivalIndex a :=
  index.alter target fun previous => some (previous.elim total (fun peak => max peak total))

@[inline] private def tallyRow (past : Nat) (index : ArrivalIndex a) :
    Outcome a × Nat → ArrivalIndex a
  | (.inl target, inc) => tally index target (past + inc)
  | (.inr _, _) => index

private def collectArrivals (T : Table p) (peaks : Peaks I b v) : ArrivalIndex a :=
  (T.states v).foldl (fun index s =>
    match peaks s with
    | none => index
    | some past => (T.rows s a).foldl (tallyRow past.val) index) ∅

private theorem collectArrivals_eq_fold (T : Table p) (peaks : Peaks I b v) :
    collectArrivals (a := a) T peaks = (incomingTotals T peaks a).foldl
      (fun index (target, total) => tally index target total) ∅ := by
  simp only [collectArrivals, incomingTotals, List.foldl_flatMap, List.foldl_filterMap]
  congr 1
  funext index s
  cases peaks s <;> simp only [Option.toList_none, Option.toList_some,
    List.foldl_nil, List.foldl_cons]
  congr 1
  funext seen row
  rcases row with ⟨returned | terminal, inc⟩ <;> rfl

private theorem lookup_fold (incoming : List (ReplyTarget a × Nat)) (t : ReplyTarget a)
    (index : ArrivalIndex a) :
    (incoming.foldl (fun index (target, total) => tally index target total) index)[t]? =
      ((index[t]?).toList ++ amountsAt incoming t).max? := by
  induction incoming generalizing index with
  | nil =>
    simp [amountsAt]
    cases index[t]? <;> rfl
  | cons arrival rest ih =>
    obtain ⟨u, k⟩ := arrival
    rw [List.foldl_cons, ih]
    simp only [tally]
    by_cases same : u = t
    · subst u
      rw [Std.HashMap.getElem?_alter_self]
      simp only [amountsAt, List.filterMap_cons]
      cases index[t]? <;> rfl
    · rw [Std.HashMap.getElem?_alter]
      simp [beq_eq_false_iff_ne.2 same, amountsAt, same]

private theorem lookup_collectArrivals (T : Table p) (peaks : Peaks I b v) (t : ReplyTarget a) :
    (collectArrivals (a := a) T peaks)[t]? = (amountsAt (incomingTotals T peaks a) t).max? := by
  rw [collectArrivals_eq_fold, lookup_fold]
  simp

end ArrivalFold

/-- Prepare every reply's bounded peaks in a single sparse index. The entries
are attained maxima over actual rows, keyed by reply and its typed target. -/
@[macro_inline] def preparePeaks (T : Table p) (peaks : Peaks I b v) (a : I.Command v)
    [DecidableEq (I.Response a)] [Hashable (I.Response a)]
    (ok : affordable T peaks a = true) : (r : I.Response a) → Peaks I b (I.next r) :=
  let index := collectArrivals (a := a) T peaks
  fun r t => (index[(⟨r, t⟩ : ReplyTarget a)]?).pmap (p := fun k => k < b + 1)
    (fun k bound => ⟨k, bound⟩) (by
      intro k hit
      rw [lookup_collectArrivals] at hit
      obtain ⟨s, past, inc, reached, row, rfl⟩ := (mem_incomingTotals_iff T peaks a r t k).1
        ((mem_amountsAt_iff ..).1 (List.max?_mem hit))
      exact Nat.lt_succ_of_le ((affordable_iff ..).1 ok s past reached (.inl ⟨r, t⟩) inc row))

theorem preparePeaks_maxima (T : Table p) (peaks : Peaks I b v) (a : I.Command v)
    [DecidableEq (I.Response a)] [Hashable (I.Response a)]
    (ok : affordable T peaks a = true) (r : I.Response a) :
    Maxima (advance p peaks.history a r) (fun t => (preparePeaks T peaks a ok r t).map Fin.val) := by
  let incoming := incomingTotals T peaks a
  have forget (t : I.State (I.next r)) : (preparePeaks T peaks a ok r t).map Fin.val =
      (amountsAt incoming (⟨r, t⟩ : ReplyTarget a)).max? := by
    simp [preparePeaks, Option.map_pmap, lookup_collectArrivals, incoming]
  constructor
  · intro t k hit
    exact (mem_incomingTotals_iff ..).1 ((mem_amountsAt_iff ..).1
      (List.max?_mem ((forget t).symm.trans hit)))
  · intro t k reached
    have mem := (mem_amountsAt_iff incoming (⟨r, t⟩ : ReplyTarget a) k).2
      ((mem_incomingTotals_iff T peaks a r t k).2 reached)
    obtain ⟨j, hit⟩ := Option.isSome_iff_exists.1 (List.isSome_max?_of_mem mem)
    exact ⟨j, (forget t).trans hit, by simpa [hit] using List.le_max?_getD_of_mem (k := j) mem⟩

theorem preparePeaks_equivalent (T : Table p) (peaks : Peaks I b v) (a : I.Command v)
    [DecidableEq (I.Response a)] [Hashable (I.Response a)]
    (ok : affordable T peaks a = true) (r : I.Response a) :
    Equivalent (advance p peaks.history a r) (preparePeaks T peaks a ok r).history :=
  maxima_equivalent (preparePeaks_maxima T peaks a ok r)

theorem preparePeaks_eq_advancePeaks (T : Table p) (peaks : Peaks I b v) (a : I.Command v)
    [DecidableEq (I.Response a)] [Hashable (I.Response a)]
    (ok : affordable T peaks a = true) (r : I.Response a) :
    preparePeaks T peaks a ok r = advancePeaks T peaks a r ok := by
  have first := preparePeaks_maxima T peaks a ok r
  have second := advancePeaks_maxima T peaks a r ok
  funext t
  apply Option.map_injective (f := @Fin.val (b + 1)) Fin.val_injective
  cases seen : (preparePeaks T peaks a ok r t).map Fin.val with
  | none =>
    cases old : (advancePeaks T peaks a r ok t).map Fin.val with
    | none => rfl
    | some k =>
      obtain ⟨_, hit, _⟩ := first.2 t k (second.1 t k old)
      simp [seen] at hit
  | some k =>
    obtain ⟨j, old, le⟩ := second.2 t k (first.1 t k seen)
    obtain ⟨l, hit, le'⟩ := first.2 t j (second.1 t j old)
    change (preparePeaks T peaks a ok r t).map Fin.val = some l at hit
    rw [seen] at hit
    cases hit
    change (advancePeaks T peaks a r ok t).map Fin.val = some j at old
    rw [old, Nat.le_antisymm le le']

section ReplyMinimumFold

variable {a : I.Command v} [DecidableEq (I.Response a)] [Hashable (I.Response a)]

private abbrev ReplyMinimumIndex (a : I.Command v) [DecidableEq (I.Response a)]
    [Hashable (I.Response a)] := Std.HashMap (I.Response a) Nat

@[inline] private def tallyMinimum (index : ReplyMinimumIndex a) (r : I.Response a)
    (k : Nat) : ReplyMinimumIndex a :=
  index.alter r fun previous => some (previous.elim k (fun peak => min peak k))

omit stateEq stateHash in
private theorem lookup_minimum_fold (entries : List (I.Response a × Nat)) (r : I.Response a)
    (seed : ReplyMinimumIndex a) :
    (entries.foldl (fun index (u, k) => tallyMinimum index u k) seed)[r]? =
      ((seed[r]?).toList ++ amountsAt entries r).min? := by
  induction entries generalizing seed with
  | nil =>
    simp [amountsAt]
    cases seed[r]? <;> rfl
  | cons entry tail ih =>
    obtain ⟨u, k⟩ := entry
    rw [List.foldl_cons, ih]
    simp only [tallyMinimum]
    by_cases same : u = r
    · subst u
      rw [Std.HashMap.getElem?_alter_self]
      simp only [amountsAt, List.filterMap_cons]
      cases seed[r]? <;> rfl
    · rw [Std.HashMap.getElem?_alter]
      simp [beq_eq_false_iff_ne.2 same, amountsAt, same]

private def collectReplyMinimums (T : Table p) (peaks : Peaks I b v) : ReplyMinimumIndex a :=
  (collectArrivals (a := a) T peaks).fold (fun index target k => tallyMinimum index target.1 k) ∅

private theorem lookup_collectReplyMinimums (T : Table p) (peaks : Peaks I b v) (r : I.Response a) :
    (collectReplyMinimums (a := a) T peaks)[r]? =
      (amountsAt ((collectArrivals (a := a) T peaks).toList.map fun (target, k) => (target.1, k)) r).min? := by
  let arrivals := collectArrivals (a := a) T peaks
  have fold_eq : arrivals.fold (fun index target k => tallyMinimum index target.1 k) ∅ =
      (arrivals.toList.map fun (target, k) => (target.1, k)).foldl
        (fun index (u, k) => tallyMinimum index u k) ∅ := by
    rw [Std.HashMap.fold_eq_foldl_toList, List.foldl_map]
  rw [collectReplyMinimums, fold_eq, lookup_minimum_fold]
  simp [arrivals]

/-- Index the minimum of each reply's attained target maxima. Replies with no
arrivals have amount zero. The fold visits only entries of the arrival index. -/
@[macro_inline] def prepareReplyMinimums (T : Table p) (peaks : Peaks I b v) (a : I.Command v)
    [DecidableEq (I.Response a)] [Hashable (I.Response a)] : I.Response a → Nat :=
  let index := collectReplyMinimums (a := a) T peaks
  fun r => index[r]?.getD 0

/-- The sparse minimum agrees with the minimum over present bounded peaks of
this exact reply. Each target's own maximum is taken before the minimum. -/
theorem prepareReplyMinimums_eq (T : Table p) (peaks : Peaks I b v) (a : I.Command v)
    [DecidableEq (I.Response a)] [Hashable (I.Response a)]
    (ok : affordable T peaks a = true) (r : I.Response a) :
    prepareReplyMinimums T peaks a r = ((T.states (I.next r)).filterMap fun t =>
      (preparePeaks T peaks a ok r t).map Fin.val).min?.getD 0 := by
  let arrivals := collectArrivals (a := a) T peaks
  have lookup (t : I.State (I.next r)) :
      (preparePeaks T peaks a ok r t).map Fin.val = arrivals[(⟨r, t⟩ : ReplyTarget a)]? := by
    simp [preparePeaks, Option.map_pmap, arrivals]
  have mem (k : Nat) :
      k ∈ amountsAt (arrivals.toList.map fun (target, fee) => (target.1, fee)) r ↔
        k ∈ (T.states (I.next r)).filterMap fun t => (preparePeaks T peaks a ok r t).map Fin.val := by
    simp only [mem_amountsAt_iff, List.mem_map, List.mem_filterMap]
    constructor
    · rintro ⟨⟨⟨u, t⟩, fee⟩, listed, pair⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
      exact ⟨t, T.allStates t, (lookup t).trans (Std.HashMap.mem_toList_iff_getElem?_eq_some.1 listed)⟩
    · rintro ⟨t, _, seen⟩
      exact ⟨(⟨r, t⟩, k), Std.HashMap.mem_toList_iff_getElem?_eq_some.2
        ((lookup t).symm.trans seen), rfl⟩
  change (collectReplyMinimums (a := a) T peaks)[r]?.getD 0 = _
  rw [lookup_collectReplyMinimums T peaks r]
  apply congrArg (fun result : Option Nat => result.getD 0)
  apply Option.ext
  intro k
  constructor
  · intro found
    obtain ⟨present, least⟩ := List.min?_eq_some_iff.1 found
    exact List.min?_eq_some_iff.2 ⟨(mem k).1 present, fun j listed => least j ((mem j).2 listed)⟩
  · intro found
    obtain ⟨present, least⟩ := List.min?_eq_some_iff.1 found
    exact List.min?_eq_some_iff.2 ⟨(mem k).2 present, fun j listed => least j ((mem j).1 listed)⟩

end ReplyMinimumFold

section SupportFold

variable {a : I.Command v} [DecidableEq (I.Response a)] [Hashable (I.Response a)]

private def insertOutcome (index : Std.HashSet (ReplyTarget a)) :
    Outcome a → Std.HashSet (ReplyTarget a)
  | .inl target => index.insert target
  | .inr _ => index

private theorem mem_foldSupport (os : List (Outcome a)) (target : ReplyTarget a)
    (seed : Std.HashSet (ReplyTarget a)) :
    target ∈ os.foldl insertOutcome seed ↔ target ∈ seed ∨ (Sum.inl target : Outcome a) ∈ os := by
  induction os generalizing seed with
  | nil => simp
  | cons o rest ih =>
    rw [List.foldl_cons, ih]
    cases o with
    | inl x =>
      simp only [insertOutcome, Std.HashSet.mem_insert, beq_iff_eq, List.mem_cons, Sum.inl.injEq]
      rw [eq_comm (a := x) (b := target)]
      tauto
    | inr reason => simp [insertOutcome]

/-- Prepare a typed support lookup for all replies in a single pass over the outcomes. -/
@[macro_inline] def prepareSupport (os : List (Outcome a)) :
    (r : I.Response a) → I.State (I.next r) → Bool :=
  let index := os.foldl insertOutcome ∅
  fun r t => index.contains (⟨r, t⟩ : ReplyTarget a)

theorem prepareSupport_iff (os : List (Outcome a)) (r : I.Response a) (t : I.State (I.next r)) :
    prepareSupport os r t = true ↔ (Sum.inl ⟨r, t⟩ : Outcome a) ∈ os := by
  simp only [prepareSupport, ← Std.HashSet.mem_iff_contains, mem_foldSupport,
    Std.HashSet.not_mem_empty, false_or]

end SupportFold

end Minerva.Transition.PairedRowBudget

/-- info: 'Minerva.Transition.PairedRowBudget.preparePeaks_maxima' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.preparePeaks_maxima

/--
info: 'Minerva.Transition.PairedRowBudget.preparePeaks_eq_advancePeaks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.preparePeaks_eq_advancePeaks

/-- info: 'Minerva.Transition.PairedRowBudget.preparePeaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.preparePeaks

/-- info: 'Minerva.Transition.PairedRowBudget.preparePeaks_equivalent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.preparePeaks_equivalent

/-- info: 'Minerva.Transition.PairedRowBudget.prepareSupport' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.prepareSupport

/-- info: 'Minerva.Transition.PairedRowBudget.prepareSupport_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.prepareSupport_iff

/-- info: 'Minerva.Transition.PairedRowBudget.prepareReplyMinimums' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.prepareReplyMinimums

/-- info: 'Minerva.Transition.PairedRowBudget.prepareReplyMinimums_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.PairedRowBudget.prepareReplyMinimums_eq
