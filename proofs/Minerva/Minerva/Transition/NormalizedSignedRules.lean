import Minerva.Transition.NormalizedRowPeaks
import Minerva.Transition.PairedRowBudgetRules

set_option autoImplicit false

/-!
# Signed rules at relative spend

The profile carries the signed obligations as well as the relative peaks.
A uniform shift preserves the fitting clients when the cap shifts with it.
For an actual action, the same negative routing is available at every
affordable offset, and each declared reply determines its own increment.
-/

namespace Minerva.Transition.NormalizedRowPeaks

open TypedExitTesting (Interface Client)
open PairedRowSpend (Pricing Safe)
open PairedRowBudget (Table Goal Action affordable)

universe i
variable {I : Interface.{i}} {p : Pricing I} {v : I.View} {b d : Nat}

structure SignedProfile (I : Interface.{i}) (v : I.View) where
  positive : Finset (I.State v)
  negative : Finset (I.State v)
  profile : Profile (I.State v)

def SignedProfile.height (T : Table p) (q : SignedProfile I v) : Nat :=
  q.profile.height (T.states v)

def SignedProfile.ofGoal (T : Table p) (g : Goal I b v) : SignedProfile I v :=
  ⟨g.positive, g.negative, (ofPeaks T g.peaks).profile⟩

private def SignedProfile.atRay (q : SignedProfile I v) (z : Nat) : Ray (I.State v) :=
  (⟨q.profile, 0, fun _ => rfl⟩ : Ray _).translate z

private theorem SignedProfile.atRay_values (q : SignedProfile I v) (z : Nat) :
    (q.atRay z).values = q.profile.shift z := by
  funext s
  rw [atRay, Ray.translate_values]
  change (q.profile.shift 0 s).map (z + ·) = q.profile.shift z s
  cases hs : q.profile.delta s <;>
    simp [Profile.shift, hs]

private theorem SignedProfile.atRay_legal (T : Table p) (q : SignedProfile I v)
    {z : Nat} (ok : z + q.height T ≤ b) :
    (q.atRay z).offset + (q.atRay z).profile.height (T.states v) ≤ b := by
  have hz : (q.atRay z).offset ≤ z := by
    by_cases empty : q.profile = .empty
    · simp [atRay, Ray.translate_offset_empty, empty]
    · simp [atRay, Ray.translate_offset, empty]
  simpa [atRay, height] using (Nat.add_le_add_right hz (q.height T)).trans ok

/-- Realize the signed profile with a shift on the present peaks only. -/
def SignedProfile.goal (T : Table p) (q : SignedProfile I v) (z : Nat)
    (ok : z + q.height T ≤ b) : Goal I b v :=
  ⟨q.positive, q.negative, (q.atRay z).toPeaks T (q.atRay_legal T ok)⟩

theorem SignedProfile.goal_history (T : Table p) (q : SignedProfile I v) (z : Nat)
    (ok : z + q.height T ≤ b) (s : I.State v) (k : Nat) :
    (q.goal T z ok).peaks.history s k ↔ ∃ δ, q.profile.delta s = some δ ∧ k = z + δ := by
  rw [ofPeaks_history_iff T, goal, ofPeaks_toPeaks, q.atRay_values]
  simp [Profile.shift, Option.map_eq_some_iff, eq_comm (a := k)]

@[simp] theorem SignedProfile.ofGoal_goal (T : Table p) (q : SignedProfile I v) (z : Nat)
    (ok : z + q.height T ≤ b) :
    ofGoal T (q.goal T z ok) = q := by
  cases q
  simp [ofGoal, goal, atRay]

theorem SignedProfile.goal_ofGoal (T : Table p) (g : Goal I b v) :
    (ofGoal T g).goal T (ofPeaks T g.peaks).offset (ofPeaks_bounded T g.peaks) = g := by
  cases g with
  | mk pos neg peaks =>
    have sameRay : (ofGoal T (⟨pos, neg, peaks⟩ : Goal I b v)).atRay
          (ofPeaks T peaks).offset = ofPeaks T peaks := by
      apply Ray.values_injective
      rw [atRay_values]
      rfl
    let q := ofGoal T (⟨pos, neg, peaks⟩ : Goal I b v)
    have restored : (q.goal T (ofPeaks T peaks).offset (ofPeaks_bounded T peaks)).peaks = peaks := by
      funext s
      apply Option.map_injective (f := @Fin.val (b + 1)) Fin.val_injective
      change (((q.atRay _).toPeaks T (q.atRay_legal T (ofPeaks_bounded T peaks))) s).map Fin.val = _
      rw [Ray.toPeaks_values, sameRay, ofPeaks_values]
    exact congrArg (Goal.mk pos neg) restored

/-- Offset removal preserves each individual fitting client and its depth. -/
theorem SignedProfile.fits_shift_iff (T : Table p) (q : SignedProfile I v) (z : Nat)
    (ok : z + q.height T ≤ b) (conv : I.Terminal → Bool) (c : Client I d v) :
    (q.goal T z ok).Fits p conv c ↔
      (q.goal (b := b - z) T 0 (by omega)).Fits p conv c := by
  change (_ ∧ Safe p c (q.goal T z ok).peaks.history b) ↔
    (_ ∧ Safe p c (q.goal (b := b - z) T 0 _).peaks.history (b - z))
  apply and_congr_right
  intro _
  constructor
  · intro safe s past hit e rest run
    obtain ⟨δ, hδ, eq⟩ := (q.goal_history T 0 _ s past).1 hit
    have bounded := safe s (z + δ) ((q.goal_history T z ok s _).2 ⟨δ, hδ, rfl⟩) e rest run
    omega
  · intro safe s past hit e rest run
    obtain ⟨δ, hδ, rfl⟩ := (q.goal_history T z ok s past).1 hit
    have bounded := safe s δ ((q.goal_history T 0 _ s δ).2 ⟨δ, hδ, by simp⟩) e rest run
    omega

/-- An action spends against every actual row, even when its signs permit a cheap witness. -/
theorem SignedProfile.affordable_iff (T : Table p) (q : SignedProfile I v) (z : Nat)
    (ok : z + q.height T ≤ b) (a : I.Command v) :
    affordable T (q.goal T z ok).peaks a = true ↔ z + requirement T q.profile a ≤ b := by
  rw [goal, affordable_toPeaks_iff T]
  simp only [atRay, Ray.translate_profile]
  by_cases empty : q.profile = .empty
  · simp [Ray.translate_offset_empty, empty, requirement_empty]
    omega
  · simp [Ray.translate_offset, empty]

variable {T : Table p} {conv : I.Terminal → Bool} {a : I.Command v}
  {q : SignedProfile I v} {z : Nat} {legal : z + q.height T ≤ b}

private theorem SignedProfile.legal_of_requirement {k : Nat} {y : Nat}
    (pay : y + requirement T q.profile a ≤ k) : y + q.height T ≤ k :=
  (Nat.add_le_add_left (height_le_requirement T q.profile a) y).trans pay

/-- Replay the same actual action and routing at another affordable offset. -/
def SignedProfile.actionAt (step : Action T conv (q.goal T z legal) a) {k y : Nat}
    (pay : y + requirement T q.profile a ≤ k) :
    Action T conv (q.goal T y (q.legal_of_requirement pay)) a where
  negative := step.negative
  pay := (q.affordable_iff T y _ a).2 pay
  terminal := step.terminal
  routing := step.routing

variable [∀ w, DecidableEq (I.State w)] [∀ w, Hashable (I.State w)]
  [∀ {w} (c : I.Command w), DecidableEq (I.Response c)]
  [∀ {w} (c : I.Command w), Hashable (I.Response c)]

private theorem child_ray (step : Action T conv (q.goal T z legal) a) (r : I.Response a) :
    ofPeaks T (step.child r).peaks = (reply T q.profile r).translate z := by
  change ofPeaks T (PairedRowBudget.preparePeaks T
    ((q.atRay z).toPeaks T (q.atRay_legal T legal)) a step.pay r) = _
  rw [ofPeaks_preparePeaks_toPeaks, SignedProfile.atRay, Ray.translate_profile]
  by_cases empty : q.profile = .empty
  · have noChild : (reply T q.profile r).profile = .empty := by
      apply (reply_profile_empty_iff ..).2
      simp [empty, Profile.delta]
    apply Ray.values_injective
    funext s
    have hs := (Ray.values_eq_none_iff _ s).2 ((Profile.eq_empty_iff _).1 noChild s)
    simp only [Ray.translate_values, hs, Option.map_none]
  · rw [Ray.translate_offset _ _ empty, Nat.add_zero]

/-- The child profile is independent of the parent's legal shift. -/
theorem SignedProfile.child_profile (step : Action T conv (q.goal T z legal) a)
    (r : I.Response a) :
    (ofGoal T (step.child r)).profile = (reply T q.profile r).profile := by
  change (ofPeaks T (step.child r).peaks).profile = _
  rw [child_ray step r, Ray.translate_profile]

theorem SignedProfile.actionAt_child (step : Action T conv (q.goal T z legal) a)
    {k y : Nat} (pay : y + requirement T q.profile a ≤ k) (r : I.Response a) :
    ofGoal T ((actionAt step pay).child r) = ofGoal T (step.child r) := by
  have positive : ((actionAt step pay).child r).positive = (step.child r).positive := by
    ext t
    rw [Action.mem_child_positive, Action.mem_child_positive]
    rfl
  have negative : ((actionAt step pay).child r).negative = (step.child r).negative := by
    ext t
    rw [Action.mem_child_negative, Action.mem_child_negative]
    rfl
  have profile := (child_profile (actionAt step pay) r).trans (child_profile step r).symm
  rw [ofGoal, ofGoal, SignedProfile.mk.injEq]
  exact ⟨positive, negative, profile⟩

theorem SignedProfile.child_legal (step : Action T conv (q.goal T z legal) a)
    (r : I.Response a) :
    (z + (reply T q.profile r).offset) + ((ofGoal T (step.child r)).height T) ≤ b := by
  have bound := reply_height_le_requirement T q.profile r
  have affordable := (q.affordable_iff T z legal a).1 step.pay
  unfold height
  rw [child_profile step r]
  omega

/-- The translated child is the actual typed child, including empty support. -/
theorem SignedProfile.child_goal (step : Action T conv (q.goal T z legal) a)
    (r : I.Response a) :
    (ofGoal T (step.child r)).goal T (z + (reply T q.profile r).offset)
      (child_legal step r) = step.child r := by
  let child := step.child r
  have peaks : ((ofGoal T child).goal T _ (child_legal step r)).peaks = child.peaks := by
    funext s
    apply Option.map_injective (f := @Fin.val (b + 1)) Fin.val_injective
    unfold goal
    rw [Ray.toPeaks_values, atRay_values, child_profile step r,
      ← congrFun (ofPeaks_values T child.peaks) s]
    change _ = (ofPeaks T (step.child r).peaks).values s
    rw [child_ray step r, Ray.translate_values]
    apply Eq.symm
    change (((reply T q.profile r).profile.shift (reply T q.profile r).offset s).map (z + ·)) = _
    cases hit : (reply T q.profile r).profile.delta s <;>
      simp [Profile.shift, hit, Nat.add_assoc]
  exact congrArg (Goal.mk child.positive child.negative) peaks

end Minerva.Transition.NormalizedRowPeaks

/-- info: 'Minerva.Transition.NormalizedRowPeaks.SignedProfile.actionAt_child' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.SignedProfile.actionAt_child

/-- info: 'Minerva.Transition.NormalizedRowPeaks.SignedProfile.affordable_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.SignedProfile.affordable_iff

/-- info: 'Minerva.Transition.NormalizedRowPeaks.SignedProfile.child_goal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.SignedProfile.child_goal

/-- info: 'Minerva.Transition.NormalizedRowPeaks.SignedProfile.child_legal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.SignedProfile.child_legal

/-- info: 'Minerva.Transition.NormalizedRowPeaks.SignedProfile.child_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.SignedProfile.child_profile

/-- info: 'Minerva.Transition.NormalizedRowPeaks.SignedProfile.fits_shift_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.SignedProfile.fits_shift_iff

/-- info: 'Minerva.Transition.NormalizedRowPeaks.SignedProfile.goal_history' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.SignedProfile.goal_history

/-- info: 'Minerva.Transition.NormalizedRowPeaks.SignedProfile.goal_ofGoal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.SignedProfile.goal_ofGoal

/-- info: 'Minerva.Transition.NormalizedRowPeaks.SignedProfile.ofGoal_goal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.NormalizedRowPeaks.SignedProfile.ofGoal_goal
