import Minerva.Transition.PairedReplyPeaks

set_option autoImplicit false

/-! # Normalized peak rays of exact typed rows

A nonempty profile retains every supported coordinate and has an attained
zero. A single scalar translates all its present peaks. Empty support has its
own profile and a canonical zero offset. The command guard and the reply
updates are computed from the same actual rows as the bounded peak semantics.
-/

namespace Minerva.Transition.NormalizedRowPeaks

open TypedExitTesting (Interface)
open PairedRowSpend (Pricing Maxima advance)
open PairedRowBudget (Table Peaks Outcome affordable affordable_iff preparePeaks preparePeaks_maxima
  arrivalIndex arrivalIndex_maxima reachedState reachedState_eq_some)

universe i u
variable {S : Type i}

/-- A missing coordinate denotes absence, including when another coordinate is zero. -/
inductive Profile (S : Type i) where
  | empty
  | supported (delta : S → Option Nat) (attainsZero : ∃ s, delta s = some 0)

/-- The differences from the smallest present peak. -/
def Profile.delta : Profile S → S → Option Nat
  | .empty => fun _ => none
  | .supported delta _ => delta

theorem Profile.eq_empty_iff (profile : Profile S) :
    profile = .empty ↔ ∀ s, profile.delta s = none := by
  cases profile with
  | empty => simp [Profile.delta]
  | supported delta attainsZero =>
    obtain ⟨s, zero⟩ := attainsZero
    constructor
    · intro h
      cases h
    · intro absent
      have conflict := zero.symm.trans (absent s)
      cases conflict

/-- At most one state has a present coordinate. -/
def Profile.SingleSupport (profile : Profile S) : Prop :=
  ∀ s t d e, profile.delta s = some d → profile.delta t = some e → s = t

theorem Profile.delta_zero_of_singleSupport (profile : Profile S) (single : profile.SingleSupport)
    {s : S} {d : Nat} (hit : profile.delta s = some d) : d = 0 := by
  cases profile with
  | empty => cases hit
  | supported delta zero =>
    obtain ⟨t, ht⟩ := zero
    have same := single s t d 0 hit ht
    subst t
    exact Option.some.inj (hit.symm.trans ht)

/-- Translate present coordinates by the same amount. -/
def Profile.shift (profile : Profile S) (z : Nat) (s : S) : Option Nat :=
  (profile.delta s).map (z + ·)

/-- An absent coordinate has no contribution to the height. -/
def Profile.height (profile : Profile S) (states : List S) : Nat :=
  (states.filterMap profile.delta).max?.getD 0

structure Ray (S : Type i) where
  profile : Profile S
  offset : Nat
  offset_empty : profile = .empty → offset = 0

def Ray.values (ray : Ray S) : S → Option Nat := ray.profile.shift ray.offset

theorem Ray.values_eq_some_iff (ray : Ray S) (s : S) (k : Nat) :
    ray.values s = some k ↔ ∃ d, ray.profile.delta s = some d ∧ k = ray.offset + d := by
  simp only [values, Profile.shift, Option.map_eq_some_iff, eq_comm (a := k)]

theorem Ray.values_eq_none_iff (ray : Ray S) (s : S) :
    ray.values s = none ↔ ray.profile.delta s = none := by
  simp [values, Profile.shift]

theorem Ray.delta_eq_sub (ray : Ray S) (s : S) :
    ray.profile.delta s = (ray.values s).map (· - ray.offset) := by
  cases h : ray.profile.delta s <;> simp [values, Profile.shift, h]

theorem Ray.offset_lower (ray : Ray S) {s : S} {k : Nat} (h : ray.values s = some k) :
    ray.offset ≤ k := by
  obtain ⟨d, _, rfl⟩ := (ray.values_eq_some_iff s k).1 h
  exact Nat.le_add_right _ _

theorem Ray.offset_attains (ray : Ray S) (supported : ray.profile ≠ .empty) :
    ∃ s, ray.values s = some ray.offset := by
  obtain ⟨profile, offset, _⟩ := ray
  cases profile with
  | empty => exact (supported rfl).elim
  | supported delta zero =>
    obtain ⟨s, hs⟩ := zero
    exact ⟨s, by simp [values, Profile.shift, Profile.delta, hs]⟩

private theorem Ray.offset_eq_of_values (left right : Ray S) (same : left.values = right.values) :
    left.offset = right.offset := by
  by_cases empty : left.profile = .empty
  · have rightEmpty : right.profile = .empty := (right.profile.eq_empty_iff).2 (fun s => by
      apply (right.values_eq_none_iff s).1
      rw [← same]
      exact (left.values_eq_none_iff s).2 ((left.profile.eq_empty_iff).1 empty s))
    rw [left.offset_empty empty, right.offset_empty rightEmpty]
  · obtain ⟨s, hs⟩ := left.offset_attains empty
    have rightEmpty : right.profile ≠ .empty := by
      intro h
      have absent := (right.values_eq_none_iff s).2 ((right.profile.eq_empty_iff).1 h s)
      rw [← same, hs] at absent
      cases absent
    obtain ⟨t, ht⟩ := right.offset_attains rightEmpty
    exact Nat.le_antisymm (left.offset_lower (same ▸ ht)) (right.offset_lower (same ▸ hs))

private theorem Profile.delta_injective : Function.Injective (@Profile.delta S) := by
  intro left right same
  cases left with
  | empty =>
    exact ((right.eq_empty_iff).2 (fun s => by rw [← same]; rfl)).symm
  | supported lhs lhsZero =>
    cases right with
    | empty =>
      exact ((Profile.eq_empty_iff (.supported lhs lhsZero)).2 (fun s => by rw [same]; rfl))
    | supported rhs rhsZero =>
      change lhs = rhs at same
      subst rhs
      rfl

/-- The represented vector determines both its profile and its common offset. -/
theorem Ray.values_injective : Function.Injective (@Ray.values S) := by
  intro left right same
  have offsetEq := left.offset_eq_of_values right same
  have profileEq : left.profile = right.profile := by
    apply Profile.delta_injective
    funext s
    apply Option.map_injective (f := fun d => left.offset + d) (fun _ _ => Nat.add_left_cancel)
    simpa only [values, Profile.shift, ← offsetEq] using congrFun same s
  cases left
  cases right
  cases profileEq
  cases offsetEq
  rfl

/-- Normalize using the minimum of the present entries in a complete enumeration. -/
def normalize (states : List S) (values : S → Option Nat) : Ray S :=
  match found : (states.filterMap values).min? with
  | none => ⟨.empty, 0, fun _ => rfl⟩
  | some z =>
    ⟨.supported (fun s => (values s).map (· - z)) (by
      obtain ⟨s, _, hs⟩ := List.mem_filterMap.1 (List.min?_mem found)
      exact ⟨s, by simp [hs]⟩), z, fun h => by cases h⟩

@[simp] theorem normalize_offset (states : List S) (values : S → Option Nat) :
    (normalize states values).offset = ((states.filterMap values).min?).getD 0 := by
  unfold normalize
  split <;> simp_all

@[simp] theorem normalize_values (states : List S) (allStates : ∀ s, s ∈ states)
    (values : S → Option Nat) : (normalize states values).values = values := by
  funext s
  unfold normalize
  split
  · rename_i missing
    cases hit : values s with
    | none => rfl
    | some k =>
      have listed := List.mem_filterMap.2 ⟨s, allStates s, hit⟩
      rw [List.min?_eq_none_iff.1 missing] at listed
      cases listed
  · rename_i z found
    cases hit : values s with
    | none => simp [Ray.values, Profile.shift, Profile.delta, hit]
    | some k =>
      have lower := (List.min?_eq_some_iff.1 found).2 k
        (List.mem_filterMap.2 ⟨s, allStates s, hit⟩)
      simp [Ray.values, Profile.shift, Profile.delta, hit, Nat.add_sub_of_le lower]

@[simp] theorem normalize_ray (states : List S) (allStates : ∀ s, s ∈ states) (ray : Ray S) :
    normalize states ray.values = ray :=
  Ray.values_injective (normalize_values states allStates ray.values)

/-- Translate a ray while leaving the offset of empty support at zero. -/
def Ray.translate (z : Nat) : Ray S → Ray S
  | ⟨.empty, _, _⟩ => ⟨.empty, 0, fun _ => rfl⟩
  | ⟨.supported delta zero, offset, _⟩ =>
      ⟨.supported delta zero, z + offset, fun h => by cases h⟩

@[simp] theorem Ray.translate_profile (ray : Ray S) (z : Nat) :
    (ray.translate z).profile = ray.profile := by
  obtain ⟨profile, _, _⟩ := ray
  cases profile <;> rfl

theorem Ray.translate_offset (ray : Ray S) (z : Nat) (h : ray.profile ≠ .empty) :
    (ray.translate z).offset = z + ray.offset := by
  obtain ⟨profile, _, _⟩ := ray
  cases profile with
  | empty => exact (h rfl).elim
  | supported => rfl

theorem Ray.translate_offset_empty (ray : Ray S) (z : Nat) (h : ray.profile = .empty) :
    (ray.translate z).offset = 0 :=
  (ray.translate z).offset_empty ((ray.translate_profile z).trans h)

@[simp] theorem Ray.translate_values (ray : Ray S) (z : Nat) (s : S) :
    (ray.translate z).values s = (ray.values s).map (z + ·) := by
  obtain ⟨profile, offset, _⟩ := ray
  cases profile with
  | empty => rfl
  | supported delta zero =>
    cases h : delta s <;>
      simp [translate, values, Profile.shift, Profile.delta, h, Nat.add_assoc]

private theorem add_max_le_iff (amounts : List Nat) (z b : Nat) :
    z + amounts.max?.getD 0 ≤ b ↔ z ≤ b ∧ ∀ k ∈ amounts, z + k ≤ b := by
  constructor
  · intro h
    exact ⟨Nat.le_trans (Nat.le_add_right _ _) h, fun k hk =>
      Nat.le_trans (Nat.add_le_add_left (List.le_max?_getD_of_mem hk) _) h⟩
  · rintro ⟨offset, bound⟩
    cases h : amounts.max? with
    | none => simpa [h] using offset
    | some m => exact bound m (List.max?_mem h)

theorem Ray.offset_le_of_bounds (ray : Ray S) {b : Nat}
    (bound : ∀ s k, ray.values s = some k → k ≤ b) : ray.offset ≤ b := by
  by_cases empty : ray.profile = .empty
  · simp [ray.offset_empty empty]
  · obtain ⟨s, hs⟩ := ray.offset_attains empty
    exact bound s ray.offset hs

/-- A legal offset fits exactly when the translated profile height fits. -/
theorem Ray.bounded_iff (states : List S) (allStates : ∀ s, s ∈ states) (ray : Ray S)
    (b : Nat) : (∀ s k, ray.values s = some k → k ≤ b) ↔
      ray.offset + ray.profile.height states ≤ b := by
  rw [Profile.height, add_max_le_iff]
  constructor
  · intro bound
    refine ⟨ray.offset_le_of_bounds bound, ?_⟩
    intro d listed
    obtain ⟨s, _, hs⟩ := List.mem_filterMap.1 listed
    exact bound s _ ((ray.values_eq_some_iff ..).2 ⟨d, hs, rfl⟩)
  · rintro ⟨_, bound⟩ s k hs
    obtain ⟨d, hd, rfl⟩ := (ray.values_eq_some_iff ..).1 hs
    exact bound d (List.mem_filterMap.2 ⟨s, allStates s, hd⟩)

variable {I : Interface.{i}} {v : I.View} {p : Pricing I} {b : Nat}

/-- Encode the actual bounded peaks in their typed view. -/
def ofPeaks (T : Table p) (peaks : Peaks I b v) : Ray (I.State v) :=
  normalize (T.states v) (fun s => (peaks s).map Fin.val)

@[simp] theorem ofPeaks_values (T : Table p) (peaks : Peaks I b v) :
    (ofPeaks T peaks).values = fun s => (peaks s).map Fin.val :=
  normalize_values (T.states v) (fun s => T.allStates s) _

theorem ofPeaks_history_iff (T : Table p) (peaks : Peaks I b v) (s : I.State v) (k : Nat) :
    peaks.history s k ↔ (ofPeaks T peaks).values s = some k := by
  rw [ofPeaks_values, Peaks.history]

theorem ofPeaks_bounded (T : Table p) (peaks : Peaks I b v) :
    (ofPeaks T peaks).offset + (ofPeaks T peaks).profile.height (T.states v) ≤ b :=
  (Ray.bounded_iff (T.states v) (fun s => T.allStates s) _ _).1 (by
    intro s k hit
    rw [ofPeaks_values] at hit
    exact Peaks.history_le peaks hit)

/-- Decode a ray with its exact cap bound. -/
def Ray.toPeaks (T : Table p) (ray : Ray (I.State v))
    (ok : ray.offset + ray.profile.height (T.states v) ≤ b) : Peaks I b v :=
  fun s => (ray.values s).pmap (p := fun k => k < b + 1) (fun k hk => ⟨k, hk⟩)
    (fun k hk => Nat.lt_succ_of_le ((Ray.bounded_iff (T.states v) (fun t => T.allStates t)
      ray b).2 ok s k hk))

@[simp] theorem Ray.toPeaks_values (T : Table p) (ray : Ray (I.State v))
    (ok : ray.offset + ray.profile.height (T.states v) ≤ b) (s : I.State v) :
    (ray.toPeaks T ok s).map Fin.val = ray.values s := by
  simp [Ray.toPeaks, Option.map_pmap]

@[simp] theorem ofPeaks_toPeaks (T : Table p) (ray : Ray (I.State v))
    (ok : ray.offset + ray.profile.height (T.states v) ≤ b) :
    ofPeaks T (ray.toPeaks T ok) = ray := by
  apply Ray.values_injective
  rw [ofPeaks_values]
  funext s
  exact ray.toPeaks_values T ok s

@[simp] theorem toPeaks_ofPeaks (T : Table p) (peaks : Peaks I b v) :
    (ofPeaks T peaks).toPeaks T (ofPeaks_bounded T peaks) = peaks := by
  funext s
  apply Option.map_injective (f := @Fin.val (b + 1)) Fin.val_injective
  rw [Ray.toPeaks_values, ofPeaks_values]

-- Apply a projection to each actual row at a supported source. The command
-- selects every fee. A reply selects only its own continuing targets.
private def supportedRows {A : Type u} (T : Table p) (profile : Profile (I.State v))
    (a : I.Command v) (project : Outcome a → Nat → Nat → Option A) : List A :=
  (T.states v).flatMap fun s =>
    (profile.delta s).toList.flatMap fun d =>
      (T.rows s a).filterMap fun (o, inc) => project o d inc

private theorem mem_supportedRows_iff {A : Type u} (T : Table p) (profile : Profile (I.State v))
    (a : I.Command v) (project : Outcome a → Nat → Nat → Option A) (x : A) :
    x ∈ supportedRows T profile a project ↔ ∃ s d o inc,
      profile.delta s = some d ∧ p.priced s a o inc ∧ project o d inc = some x := by
  simp only [supportedRows, List.mem_flatMap, Option.mem_toList, List.mem_filterMap]
  constructor
  · rintro ⟨s, _, d, hs, ⟨o, inc⟩, member, hit⟩
    exact ⟨s, d, o, inc, hs, (T.exactRow ..).1 member, hit⟩
  · rintro ⟨s, d, o, inc, hs, row, hit⟩
    exact ⟨s, T.allStates s, d, hs, (o, inc), (T.exactRow ..).2 row, hit⟩

private def commandAmounts (T : Table p) (profile : Profile (I.State v)) (a : I.Command v) :
    List Nat := supportedRows T profile a fun _ d inc => some (d + inc)

private theorem mem_commandAmounts_iff (T : Table p) (profile : Profile (I.State v))
    (a : I.Command v) (k : Nat) : k ∈ commandAmounts T profile a ↔
      ∃ s d o inc, profile.delta s = some d ∧ p.priced s a o inc ∧ k = d + inc := by
  simp only [commandAmounts, mem_supportedRows_iff, Option.some.injEq, eq_comm (a := k)]

/-- The exact local requirement, including every terminal and repeated fee. -/
def requirement (T : Table p) (profile : Profile (I.State v)) (a : I.Command v) : Nat :=
  (commandAmounts T profile a).max?.getD 0

@[simp] theorem requirement_empty (T : Table p) (a : I.Command v) :
    requirement T .empty a = 0 := by
  have empty : commandAmounts T .empty a = [] := by
    cases amounts : commandAmounts T .empty a with
    | nil => rfl
    | cons k rest =>
      have listed : k ∈ commandAmounts T .empty a := by simp [amounts]
      obtain ⟨_, _, _, _, hs, _, _⟩ := (mem_commandAmounts_iff ..).1 listed
      cases hs
  simp [requirement, empty]

theorem row_le_requirement (T : Table p) (profile : Profile (I.State v)) (a : I.Command v)
    {s : I.State v} {d : Nat} {o : Outcome a} {inc : Nat}
    (hs : profile.delta s = some d) (row : p.priced s a o inc) :
    d + inc ≤ requirement T profile a :=
  List.le_max?_getD_of_mem ((mem_commandAmounts_iff ..).2 ⟨s, d, o, inc, hs, row, rfl⟩)

theorem requirement_attained (T : Table p) (profile : Profile (I.State v)) (a : I.Command v)
    (supported : profile ≠ .empty) :
    ∃ s d o inc, profile.delta s = some d ∧ p.priced s a o inc ∧
      requirement T profile a = d + inc := by
  have support : ∃ s d, profile.delta s = some d := by
    cases profile with
    | empty => exact (supported rfl).elim
    | supported delta zero =>
      obtain ⟨s, hs⟩ := zero
      exact ⟨s, 0, hs⟩
  obtain ⟨s, d, hs⟩ := support
  obtain ⟨o, row⟩ := I.total s a
  obtain ⟨inc, priced⟩ := (p.project s a o).1 row
  have member := (mem_commandAmounts_iff T profile a (d + inc)).2 ⟨s, d, o, inc, hs, priced, rfl⟩
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 (List.isSome_max?_of_mem member)
  simpa [requirement, hk] using (mem_commandAmounts_iff ..).1 (List.max?_mem hk)

theorem height_le_requirement (T : Table p) (profile : Profile (I.State v)) (a : I.Command v) :
    profile.height (T.states v) ≤ requirement T profile a := by
  rw [← Nat.zero_add (profile.height (T.states v)), Profile.height, add_max_le_iff]
  refine ⟨Nat.zero_le _, ?_⟩
  intro d listed
  obtain ⟨s, _, hs⟩ := List.mem_filterMap.1 listed
  obtain ⟨o, row⟩ := I.total s a
  obtain ⟨inc, priced⟩ := (p.project s a o).1 row
  exact Nat.le_trans (by simp) (row_le_requirement T profile a hs priced)

/-- Affordability is universal over actual rows and depends on the offset by translation. -/
theorem affordable_iff_requirement (T : Table p) (peaks : Peaks I b v) (a : I.Command v) :
    affordable T peaks a = true ↔
      (ofPeaks T peaks).offset + requirement T (ofPeaks T peaks).profile a ≤ b := by
  let ray := ofPeaks T peaks
  rw [affordable_iff, requirement, add_max_le_iff]
  constructor
  · intro check
    refine ⟨ray.offset_le_of_bounds (fun s k h => Peaks.history_le peaks ((ofPeaks_history_iff T peaks s k).2 h)), ?_⟩
    intro k listed
    obtain ⟨s, d, o, inc, hs, row, rfl⟩ := (mem_commandAmounts_iff ..).1 listed
    have h := (ofPeaks_history_iff T peaks s _).2 ((ray.values_eq_some_iff ..).2 ⟨d, hs, rfl⟩)
    simpa only [Nat.add_assoc] using check s _ h o inc row
  · rintro ⟨_, bound⟩ s past hs o inc row
    obtain ⟨d, hd, rfl⟩ := (ray.values_eq_some_iff s past).1 ((ofPeaks_history_iff T peaks s past).1 hs)
    have listed := (mem_commandAmounts_iff T ray.profile a _).2 ⟨s, d, o, inc, hd, row, rfl⟩
    simpa only [Nat.add_assoc] using bound _ listed

/-- The command guard applies at every legal offset on the supplied profile. -/
theorem affordable_toPeaks_iff (T : Table p) (ray : Ray (I.State v))
    (legal : ray.offset + ray.profile.height (T.states v) ≤ b) (a : I.Command v) :
    affordable T (ray.toPeaks T legal) a = true ↔ ray.offset + requirement T ray.profile a ≤ b := by
  simpa only [ofPeaks_toPeaks] using affordable_iff_requirement T (ray.toPeaks T legal) a

private theorem maxima_unique {w : I.View} {H : I.State w → Nat → Prop}
    {left right : I.State w → Option Nat} (hl : Maxima H left) (hr : Maxima H right) :
    left = right := by
  funext t
  cases seen : left t with
  | none =>
    cases old : right t with
    | none => rfl
    | some k =>
      obtain ⟨_, hit, _⟩ := hl.2 t k (hr.1 t k old)
      rw [seen] at hit
      cases hit
  | some k =>
    obtain ⟨j, old, le⟩ := hr.2 t k (hl.1 t k seen)
    obtain ⟨l, hit, le'⟩ := hl.2 t j (hr.1 t j old)
    have eq : k = l := Option.some.inj (seen.symm.trans hit)
    subst l
    rw [old, Nat.le_antisymm le le']

private theorem advance_ofPeaks_iff (T : Table p) (peaks : Peaks I b v)
    {a : I.Command v} (r : I.Response a)
    (t : I.State (I.next r)) (k : Nat) :
    advance p peaks.history a r t k ↔ ∃ j,
      advance p (fun s d => (ofPeaks T peaks).profile.delta s = some d) a r t j ∧
      k = (ofPeaks T peaks).offset + j := by
  let ray := ofPeaks T peaks
  constructor
  · rintro ⟨s, past, inc, hp, row, rfl⟩
    obtain ⟨d, hs, rfl⟩ := (ray.values_eq_some_iff ..).1 ((ofPeaks_history_iff T peaks s past).1 hp)
    exact ⟨d + inc, ⟨s, d, inc, hs, row, rfl⟩, Nat.add_assoc _ _ _⟩
  · rintro ⟨j, ⟨s, d, inc, hs, row, rfl⟩, rfl⟩
    refine ⟨s, ray.offset + d, inc, (ofPeaks_history_iff T peaks s _).2 ((ray.values_eq_some_iff ..).2 ⟨d, hs, rfl⟩),
      row, (Nat.add_assoc _ _ _).symm⟩

section Replies

variable {a : I.Command v} [DecidableEq (I.Response a)]

private def replyTotals (T : Table p) (profile : Profile (I.State v)) (r : I.Response a) :
    List (I.State (I.next r) × Nat) :=
  supportedRows T profile a fun o d inc => (reachedState r o).map fun t => (t, d + inc)

private theorem mem_replyTotals_iff (T : Table p) (profile : Profile (I.State v))
    (r : I.Response a) (t : I.State (I.next r)) (k : Nat) :
    (t, k) ∈ replyTotals T profile r ↔
      advance p (fun s d => profile.delta s = some d) a r t k := by
  simp only [replyTotals, mem_supportedRows_iff, Option.map_eq_some_iff]
  constructor
  · rintro ⟨s, d, o, inc, hd, row, target, reached, hit⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hit
    obtain rfl := (reachedState_eq_some r o _).1 reached
    exact ⟨s, d, inc, hd, row, rfl⟩
  · rintro ⟨s, d, inc, hd, row, rfl⟩
    exact ⟨s, d, .inl ⟨r, t⟩, inc, hd, row, t, (reachedState_eq_some r _ t).2 rfl, rfl⟩

variable [stateEq : ∀ w, DecidableEq (I.State w)] [stateHash : ∀ w, Hashable (I.State w)]

/-- Prepare the unshifted arrival maxima for one tagged reply. The returned
lookup captures the completed index of its actual arrivals. -/
@[macro_inline] def replyAmounts (T : Table p) (profile : Profile (I.State v)) (r : I.Response a) :
    I.State (I.next r) → Option Nat :=
  let index := arrivalIndex (replyTotals T profile r)
  fun t => index[t]?

/-- Each present arrival maximum is attained under this tag and bounds all its actual arrivals. -/
theorem replyAmounts_maxima (T : Table p) (profile : Profile (I.State v))
    (r : I.Response a) :
    Maxima (advance p (fun s d => profile.delta s = some d) a r) (replyAmounts T profile r) := by
  constructor
  · intro t k peak
    have maxima := arrivalIndex_maxima (replyTotals T profile r) t
    exact (mem_replyTotals_iff ..).1 (maxima.1 k peak)
  · intro t k reached
    have maxima := arrivalIndex_maxima (replyTotals T profile r) t
    exact maxima.2 k ((mem_replyTotals_iff ..).2 reached)

/-- A list specification for the indexed lookup, using only the actual rows of this tag
and their supported source coordinates. -/
theorem replyAmounts_eq_list_max (T : Table p) (profile : Profile (I.State v))
    (r : I.Response a) : replyAmounts T profile r = fun t =>
      ((T.states v).flatMap fun s =>
        (profile.delta s).toList.flatMap fun d =>
          (T.rows s a).filterMap fun (o, inc) =>
            if reachedState r o = some t then some (d + inc) else none).max? := by
  apply maxima_unique (replyAmounts_maxima T profile r)
  let amounts (t : I.State (I.next r)) := supportedRows T profile a fun o d inc =>
    if reachedState r o = some t then some (d + inc) else none
  change Maxima (advance p (fun s d => profile.delta s = some d) a r) (fun t => (amounts t).max?)
  have exactList (t : I.State (I.next r)) (k : Nat) :
      k ∈ amounts t ↔ advance p (fun s d => profile.delta s = some d) a r t k := by
    simp only [amounts, mem_supportedRows_iff]
    constructor
    · rintro ⟨s, d, o, inc, reached, row, hit⟩
      split at hit
      · rename_i tagged
        obtain rfl := (reachedState_eq_some r o t).1 tagged
        exact ⟨s, d, inc, reached, row, (Option.some.inj hit).symm⟩
      · cases hit
    · rintro ⟨s, d, inc, reached, row, rfl⟩
      have tagged := (reachedState_eq_some r (.inl ⟨r, t⟩) t).2 rfl
      exact ⟨s, d, .inl ⟨r, t⟩, inc, reached, row, if_pos tagged⟩
  constructor
  · intro t k hit
    exact (exactList t k).1 (List.max?_mem hit)
  · intro t k reached
    have member := (exactList t k).2 reached
    obtain ⟨j, hit⟩ := Option.isSome_iff_exists.1 (List.isSome_max?_of_mem member)
    exact ⟨j, hit, by simpa [hit] using List.le_max?_getD_of_mem (k := j) member⟩

theorem replyAmounts_eq_none_iff (T : Table p) (profile : Profile (I.State v))
    (r : I.Response a) (t : I.State (I.next r)) : replyAmounts T profile r t = none ↔
      ¬ ∃ s d inc, profile.delta s = some d ∧ p.priced s a (.inl ⟨r, t⟩) inc := by
  have maxima := replyAmounts_maxima T profile r
  constructor
  · rintro absent ⟨s, d, inc, hs, row⟩
    obtain ⟨_, peak, _⟩ := maxima.2 t (d + inc) ⟨s, d, inc, hs, row, rfl⟩
    rw [absent] at peak
    cases peak
  · intro absent
    cases peak : replyAmounts T profile r t with
    | none => rfl
    | some k =>
      obtain ⟨s, d, inc, hs, hr, _⟩ := maxima.1 t k peak
      exact (absent ⟨s, d, inc, hs, hr⟩).elim

/-- The reply's cap-independent successor profile and its nonnegative offset increment. -/
def reply (T : Table p) (profile : Profile (I.State v)) (r : I.Response a) :
    Ray (I.State (I.next r)) :=
  normalize (T.states (I.next r)) (replyAmounts T profile r)

@[simp] theorem reply_values (T : Table p) (profile : Profile (I.State v)) (r : I.Response a) :
    (reply T profile r).values = replyAmounts T profile r :=
  normalize_values (T.states (I.next r)) (fun s => T.allStates s) _

theorem reply_offset (T : Table p) (profile : Profile (I.State v)) (r : I.Response a) :
    (reply T profile r).offset =
      ((T.states (I.next r)).filterMap (replyAmounts T profile r)).min?.getD 0 :=
  normalize_offset ..

theorem reply_delta_eq_some_iff (T : Table p) (profile : Profile (I.State v))
    (r : I.Response a) (t : I.State (I.next r)) (d : Nat) :
    (reply T profile r).profile.delta t = some d ↔
      replyAmounts T profile r t = some ((reply T profile r).offset + d) := by
  rw [← congrFun (reply_values T profile r) t, Ray.values_eq_some_iff]
  constructor
  · exact fun hit => ⟨d, hit, rfl⟩
  · rintro ⟨d', hit, eq⟩
    obtain rfl := Nat.add_left_cancel eq
    exact hit

theorem reply_delta (T : Table p) (profile : Profile (I.State v)) (r : I.Response a)
    (t : I.State (I.next r)) : (reply T profile r).profile.delta t =
      (replyAmounts T profile r t).map (· - (reply T profile r).offset) := by
  rw [(reply T profile r).delta_eq_sub t, reply_values]

theorem reply_profile_empty_iff (T : Table p) (profile : Profile (I.State v)) (r : I.Response a) :
    (reply T profile r).profile = .empty ↔
      ∀ t, ¬ ∃ s d inc, profile.delta s = some d ∧ p.priced s a (.inl ⟨r, t⟩) inc := by
  rw [Profile.eq_empty_iff]
  simp only [← Ray.values_eq_none_iff (reply T profile r), reply_values, replyAmounts_eq_none_iff]

/-- The successor offset and height fit within this command's relative requirement. -/
theorem reply_height_le_requirement (T : Table p) (profile : Profile (I.State v))
    (r : I.Response a) :
    (reply T profile r).offset + (reply T profile r).profile.height (T.states (I.next r)) ≤
      requirement T profile a := by
  apply (Ray.bounded_iff (T.states (I.next r)) (fun s => T.allStates s) _ _).1
  intro t k hit
  rw [reply_values] at hit
  obtain ⟨s, d, inc, hs, row, rfl⟩ := (replyAmounts_maxima T profile r).1 t k hit
  exact row_le_requirement T profile a hs row

/-- An affine child fits whenever its parent passes the exact command guard. -/
theorem reply_translate_bounded (T : Table p) (ray : Ray (I.State v)) (r : I.Response a)
    (ok : ray.offset + requirement T ray.profile a ≤ b) :
    let child := (reply T ray.profile r).translate ray.offset
    child.offset + child.profile.height (T.states (I.next r)) ≤ b := by
  apply (Ray.bounded_iff (T.states (I.next r)) (fun s => T.allStates s) _ _).1
  intro t k hit
  rw [Ray.translate_values] at hit
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hit
  have bound := (Ray.bounded_iff (T.states (I.next r)) (fun s => T.allStates s) _ _).2
    (reply_height_le_requirement T ray.profile r) t j hj
  exact Nat.le_trans (Nat.add_le_add_left bound _) ok

/-- A single supported lineage stays single when the table has at most one continuing target
per source on this reply. Rows with different fees may use that same target. -/
theorem reply_singleSupport (T : Table p) (profile : Profile (I.State v)) (r : I.Response a)
    (single : profile.SingleSupport)
    (uniqueTargets : ∀ (s : I.State v) (t u : I.State (I.next r)) (k l : Nat),
      ((.inl ⟨r, t⟩, k) : Outcome a × Nat) ∈ T.rows s a →
      ((.inl ⟨r, u⟩, l) : Outcome a × Nat) ∈ T.rows s a → t = u) :
    (reply T profile r).profile.SingleSupport := by
  intro t u d e ht hu
  have maxima := replyAmounts_maxima T profile r
  obtain ⟨s, m, k, hs, row, _⟩ := maxima.1 t _ ((reply_delta_eq_some_iff ..).1 ht)
  obtain ⟨s', n, l, hs', row', _⟩ := maxima.1 u _ ((reply_delta_eq_some_iff ..).1 hu)
  have same := single s s' m n hs hs'
  subst s'
  exact uniqueTargets s t u k l ((T.exactRow ..).2 row) ((T.exactRow ..).2 row')

variable [Hashable (I.Response a)]

/-- The actual bounded child vector is the common shift of the exact tagged arrival maxima. -/
theorem preparePeaks_values (T : Table p) (peaks : Peaks I b v)
    (ok : affordable T peaks a = true) (r : I.Response a) :
    (fun t => (preparePeaks T peaks a ok r t).map Fin.val) =
      fun t => (replyAmounts T (ofPeaks T peaks).profile r t).map ((ofPeaks T peaks).offset + ·) := by
  apply maxima_unique (preparePeaks_maxima T peaks a ok r)
  have unshifted := replyAmounts_maxima T (ofPeaks T peaks).profile r
  constructor
  · intro t k peak
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 peak
    exact (advance_ofPeaks_iff T peaks r t _).2 ⟨j, unshifted.1 t j hj, rfl⟩
  · intro t k reached
    obtain ⟨j, hj, rfl⟩ := (advance_ofPeaks_iff T peaks r t k).1 reached
    obtain ⟨l, peak, le⟩ := unshifted.2 t j hj
    exact ⟨_, Option.map_eq_some_iff.2 ⟨l, peak, rfl⟩, Nat.add_le_add_left le _⟩

/-- A supported child has the exact translated offset and unchanged normalized differences.
An empty child has its separate profile and the canonical zero offset. -/
theorem ofPeaks_preparePeaks (T : Table p) (peaks : Peaks I b v)
    (ok : affordable T peaks a = true) (r : I.Response a) :
    ofPeaks T (preparePeaks T peaks a ok r) =
      (reply T (ofPeaks T peaks).profile r).translate (ofPeaks T peaks).offset := by
  apply Ray.values_injective
  rw [ofPeaks_values, preparePeaks_values T peaks ok r]
  funext t
  rw [Ray.translate_values, reply_values]

/-- The exact child computation for a supplied profile at any legal offset. -/
theorem ofPeaks_preparePeaks_toPeaks (T : Table p) (ray : Ray (I.State v))
    (legal : ray.offset + ray.profile.height (T.states v) ≤ b)
    (ok : affordable T (ray.toPeaks T legal) a = true) (r : I.Response a) :
    ofPeaks T (preparePeaks T (ray.toPeaks T legal) a ok r) =
      (reply T ray.profile r).translate ray.offset := by
  simpa only [ofPeaks_toPeaks] using ofPeaks_preparePeaks T (ray.toPeaks T legal) ok r

end Replies

end Minerva.Transition.NormalizedRowPeaks

/-- info: 'Minerva.Transition.NormalizedRowPeaks.Ray.values_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.Ray.values_injective

/-- info: 'Minerva.Transition.NormalizedRowPeaks.normalize_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.normalize_values

/-- info: 'Minerva.Transition.NormalizedRowPeaks.Ray.bounded_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.Ray.bounded_iff

/-- info: 'Minerva.Transition.NormalizedRowPeaks.ofPeaks_toPeaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.ofPeaks_toPeaks

/-- info: 'Minerva.Transition.NormalizedRowPeaks.toPeaks_ofPeaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.toPeaks_ofPeaks

/-- info: 'Minerva.Transition.NormalizedRowPeaks.requirement_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.requirement_attained

/--
info: 'Minerva.Transition.NormalizedRowPeaks.affordable_iff_requirement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.affordable_iff_requirement

/--
info: 'Minerva.Transition.NormalizedRowPeaks.affordable_toPeaks_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.affordable_toPeaks_iff

/-- info: 'Minerva.Transition.NormalizedRowPeaks.replyAmounts_maxima' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.replyAmounts_maxima

/-- info: 'Minerva.Transition.NormalizedRowPeaks.reply_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.reply_offset

/-- info: 'Minerva.Transition.NormalizedRowPeaks.reply_delta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.reply_delta

/--
info: 'Minerva.Transition.NormalizedRowPeaks.reply_profile_empty_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.reply_profile_empty_iff

/--
info: 'Minerva.Transition.NormalizedRowPeaks.reply_translate_bounded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.reply_translate_bounded

/-- info: 'Minerva.Transition.NormalizedRowPeaks.reply_singleSupport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.reply_singleSupport

/-- info: 'Minerva.Transition.NormalizedRowPeaks.ofPeaks_preparePeaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.ofPeaks_preparePeaks

/--
info: 'Minerva.Transition.NormalizedRowPeaks.ofPeaks_preparePeaks_toPeaks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.ofPeaks_preparePeaks_toPeaks

/-- info: 'Minerva.Transition.NormalizedRowPeaks.Profile.eq_empty_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.Profile.eq_empty_iff

/-- info: 'Minerva.Transition.NormalizedRowPeaks.Profile.delta_zero_of_singleSupport' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.Profile.delta_zero_of_singleSupport

/-- info: 'Minerva.Transition.NormalizedRowPeaks.Ray.values_eq_some_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.Ray.values_eq_some_iff

/-- info: 'Minerva.Transition.NormalizedRowPeaks.Ray.values_eq_none_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.Ray.values_eq_none_iff

/-- info: 'Minerva.Transition.NormalizedRowPeaks.Ray.delta_eq_sub' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.Ray.delta_eq_sub

/-- info: 'Minerva.Transition.NormalizedRowPeaks.Ray.offset_lower' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.Ray.offset_lower

/-- info: 'Minerva.Transition.NormalizedRowPeaks.Ray.offset_attains' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.Ray.offset_attains

/-- info: 'Minerva.Transition.NormalizedRowPeaks.normalize_offset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.normalize_offset

/-- info: 'Minerva.Transition.NormalizedRowPeaks.normalize_ray' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.normalize_ray

/-- info: 'Minerva.Transition.NormalizedRowPeaks.Ray.translate_profile' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.Ray.translate_profile

/-- info: 'Minerva.Transition.NormalizedRowPeaks.Ray.translate_offset' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.Ray.translate_offset

/-- info: 'Minerva.Transition.NormalizedRowPeaks.Ray.translate_offset_empty' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.Ray.translate_offset_empty

/-- info: 'Minerva.Transition.NormalizedRowPeaks.Ray.translate_values' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.Ray.translate_values

/--
info: 'Minerva.Transition.NormalizedRowPeaks.Ray.offset_le_of_bounds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.Ray.offset_le_of_bounds

/-- info: 'Minerva.Transition.NormalizedRowPeaks.ofPeaks_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.ofPeaks_values

/-- info: 'Minerva.Transition.NormalizedRowPeaks.ofPeaks_history_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.ofPeaks_history_iff

/-- info: 'Minerva.Transition.NormalizedRowPeaks.ofPeaks_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.ofPeaks_bounded

/-- info: 'Minerva.Transition.NormalizedRowPeaks.Ray.toPeaks_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.Ray.toPeaks_values

/-- info: 'Minerva.Transition.NormalizedRowPeaks.requirement_empty' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.requirement_empty

/-- info: 'Minerva.Transition.NormalizedRowPeaks.row_le_requirement' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.row_le_requirement

/-- info: 'Minerva.Transition.NormalizedRowPeaks.height_le_requirement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.height_le_requirement

/--
info: 'Minerva.Transition.NormalizedRowPeaks.replyAmounts_eq_none_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.replyAmounts_eq_none_iff

/-- info: 'Minerva.Transition.NormalizedRowPeaks.reply_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.reply_values

/--
info: 'Minerva.Transition.NormalizedRowPeaks.reply_delta_eq_some_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.reply_delta_eq_some_iff

/--
info: 'Minerva.Transition.NormalizedRowPeaks.reply_height_le_requirement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.reply_height_le_requirement

/-- info: 'Minerva.Transition.NormalizedRowPeaks.preparePeaks_values' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.preparePeaks_values

/--
info: 'Minerva.Transition.NormalizedRowPeaks.replyAmounts_eq_list_max' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.replyAmounts_eq_list_max
