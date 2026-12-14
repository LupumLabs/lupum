import Mathlib.Data.Finset.Lattice.Fold
import Minerva.Transition.FixedCapHistory
import Minerva.Transition.PairedRowImmediateObservation

set_option autoImplicit false

/-! # Shared bases for common priced quotients

Opposing coordinates in one class generate exactly the pairs with equal
class maxima. Earlier exposure and reason observations have their own roots.
-/

namespace Minerva.Transition.ClasswiseAllCap

universe i u
variable {Left Right Class Weight : Type*}

section SharedBasis

variable [Fintype Left] [Fintype Right] [DecidableEq Class]
  [LinearOrder Weight] [OrderBot Weight]

def classPeak {State : Type*} [Fintype State] (key : State → Class)
    (value : State → Weight) (c : Class) : Weight :=
  (Finset.univ.filter (fun s => key s = c)).sup value

/-- Pair-coordinate bases use the same coefficient on both sides. -/
def coefficient (leftKey : Left → Class) (rightKey : Right → Class)
    (left : Left → Weight) (right : Right → Weight) (s : Left) (t : Right) : Weight :=
  if leftKey s = rightKey t then min (left s) (right t) else ⊥

omit [Fintype Left] [Fintype Right] in
private theorem coefficient_swap (leftKey : Left → Class) (rightKey : Right → Class)
    (left : Left → Weight) (right : Right → Weight) (s : Left) (t : Right) :
    coefficient rightKey leftKey right left t s = coefficient leftKey rightKey left right s t := by
  simp [coefficient, eq_comm, min_comm]

private theorem reconstruct_left (leftKey : Left → Class) (rightKey : Right → Class)
    (left : Left → Weight) (right : Right → Weight)
    (same : ∀ c, classPeak leftKey left c = classPeak rightKey right c) (s : Left) :
    Finset.univ.sup (coefficient leftKey rightKey left right s) = left s := by
  apply le_antisymm
  · refine Finset.sup_le fun t _ => ?_
    unfold coefficient
    split
    · exact min_le_left ..
    · exact bot_le
  · by_cases absent : left s = ⊥
    · simp [absent]
    have leftBound : left s ≤ classPeak leftKey left (leftKey s) :=
      Finset.le_sup (f := left) (by simp)
    have rightBound := leftBound.trans_eq (same (leftKey s))
    let peers : Finset Right := Finset.univ.filter (fun t => rightKey t = leftKey s)
    have nonempty : peers.Nonempty := by
      by_contra empty
      have none : peers = ∅ := Finset.not_nonempty_iff_eq_empty.1 empty
      change left s ≤ peers.sup right at rightBound
      rw [none, Finset.sup_empty] at rightBound
      exact absent (le_antisymm rightBound bot_le)
    obtain ⟨t, listed, peak⟩ := peers.exists_mem_eq_sup nonempty right
    have related : leftKey s = rightKey t := (Finset.mem_filter.1 listed).2.symm
    have bound : left s ≤ right t := rightBound.trans_eq peak
    have row : coefficient leftKey rightKey left right s t = left s := by
      simp [coefficient, related, min_eq_left bound]
    rw [← row]
    exact Finset.le_sup (Finset.mem_univ t)

theorem reconstruct (leftKey : Left → Class) (rightKey : Right → Class)
    (left : Left → Weight) (right : Right → Weight)
    (same : ∀ c, classPeak leftKey left c = classPeak rightKey right c) :
    (∀ s, Finset.univ.sup (coefficient leftKey rightKey left right s) = left s) ∧
      ∀ t, Finset.univ.sup (fun s => coefficient leftKey rightKey left right s t) = right t := by
  refine ⟨reconstruct_left leftKey rightKey left right same, fun t => ?_⟩
  rw [show (fun s => coefficient leftKey rightKey left right s t) =
      coefficient rightKey leftKey right left t from
    funext fun s => (coefficient_swap leftKey rightKey left right s t).symm]
  exact reconstruct_left rightKey leftKey right left (fun c => (same c).symm) t

private theorem classPeak_le (leftKey : Left → Class) (rightKey : Right → Class)
    (left : Left → Weight) (right : Right → Weight) (weight : Left → Right → Weight)
    (aligned : ∀ s t, leftKey s ≠ rightKey t → weight s t = ⊥)
    (rows : ∀ s, Finset.univ.sup (weight s) = left s)
    (columns : ∀ t, Finset.univ.sup (fun s => weight s t) = right t) (c : Class) :
    classPeak leftKey left c ≤ classPeak rightKey right c := by
  refine Finset.sup_le fun s listed => ?_
  rw [← rows s]
  refine Finset.sup_le fun t _ => ?_
  by_cases same : leftKey s = rightKey t
  · have hit : rightKey t = c := same.symm.trans (Finset.mem_filter.1 listed).2
    have low : weight s t ≤ right t :=
      (Finset.le_sup (f := fun s => weight s t) (Finset.mem_univ s)).trans_eq (columns t)
    exact low.trans (Finset.le_sup (by simp [hit]))
  · rw [aligned s t same]
    exact bot_le

/-- The pair basis is exact for the maximum order and the Boolean union order. -/
theorem equal_peaks_iff (leftKey : Left → Class) (rightKey : Right → Class)
    (left : Left → Weight) (right : Right → Weight) :
    (∀ c, classPeak leftKey left c = classPeak rightKey right c) ↔
      ∃ weight : Left → Right → Weight,
        (∀ s t, leftKey s ≠ rightKey t → weight s t = ⊥) ∧
        (∀ s, Finset.univ.sup (weight s) = left s) ∧
        (∀ t, Finset.univ.sup (fun s => weight s t) = right t) := by
  constructor
  · intro same
    refine ⟨coefficient leftKey rightKey left right, ?_, reconstruct leftKey rightKey left right same⟩
    intro s t unlike
    simp [coefficient, unlike]
  · rintro ⟨weight, aligned, rows, columns⟩ c
    refine le_antisymm (classPeak_le leftKey rightKey left right weight aligned rows columns c) ?_
    exact classPeak_le rightKey leftKey right left (fun t s => weight s t)
      (fun t s neq => aligned s t (Ne.symm neq)) columns rows c

end SharedBasis

open TypedExitTesting PairedRowSpend FixedCapHistory

variable {I : Interface.{i}} {v : I.View} {p : Pricing I} {d : Nat}
variable {Classes : I.View → Type u} (key : ∀ w, I.State w → Classes w)

private theorem related_prefix {H G : History I v} {peak : Classes v → Option Nat}
    (left : FiberMaxima (projectFiber (key v) H) peak)
    (right : FiberMaxima (projectFiber (key v) G) peak) {s : I.State v} {spent : Nat}
    (reached : H s spent) : ∃ t nextSpend, G t nextSpend ∧ key v s = key v t ∧ spent ≤ nextSpend := by
  obtain ⟨amount, hit, bound⟩ := left.2 (key v s) spent ⟨s, rfl, reached⟩
  obtain ⟨t, same, actual⟩ := right.1 _ _ hit
  exact ⟨t, amount, actual, same.symm, bound⟩

/-- Equal class maxima suffice from arbitrary rooted histories. The earlier
exposure and exact source observations are part of the admitted roots. -/
theorem client_agree
    (rows : PairedRowImmediateObservation.Match p (fun {w} s t => key w s = key w t))
    {H G : History I v} {peak : Classes v → Option Nat}
    (left : FiberMaxima (projectFiber (key v) H) peak)
    (right : FiberMaxima (projectFiber (key v) G) peak)
    {seenL seenR : I.Terminal → Prop} (seen : ∀ z, seenL z ↔ seenR z)
    (exposure b : Nat) (client : Client I d v) :
    ClientAgree p b ⟨H, seenL, exposure ≤ b⟩ ⟨G, seenR, exposure ≤ b⟩ client := by
  have possible {X Y : History I v}
      (hx : FiberMaxima (projectFiber (key v) X) peak)
      (hy : FiberMaxima (projectFiber (key v) Y) peak) (e : Ending I.Terminal) :
      Possible X client e → Possible Y client e := by
    rintro ⟨s, spent, reached, finished⟩
    obtain ⟨t, amount, actual, same, _⟩ := related_prefix key hx hy reached
    exact ⟨t, amount, actual, rows.ends client e same finished⟩
  have safe {X Y : History I v}
      (hx : FiberMaxima (projectFiber (key v) X) peak)
      (hy : FiberMaxima (projectFiber (key v) Y) peak) :
      Safe p client Y b → Safe p client X b := by
    intro budget s spent reached e cost run
    obtain ⟨t, amount, actual, same, bound⟩ := related_prefix key hx hy reached
    obtain ⟨ending, cost', run', within⟩ := rows.spend client e cost same run
    exact (Nat.add_le_add bound within).trans (budget t amount actual ending cost' run')
  have ending (e : Ending I.Terminal) : Possible H client e ↔ Possible G client e :=
    ⟨possible left right e, possible right left e⟩
  exact ⟨fun pass => ending (.verdict pass), fun z => or_congr (seen z) (ending (.source z)),
    and_congr Iff.rfl ⟨safe right left, safe left right⟩⟩

namespace Examples

-- A class can have different concrete multiplicity and signed coordinates.
private def leftAmounts : Bool → WithBot Int
  | false => (-3 : Int)
  | true => (5 : Int)

private def rightAmounts (_ : Unit) : WithBot Int := (5 : Int)

#guard coefficient (fun (_ : Bool) => ()) id leftAmounts rightAmounts false () = (-3 : Int)
#guard coefficient (fun (_ : Bool) => ()) id leftAmounts rightAmounts true () = (5 : Int)

private abbrev CutState := Bool × Bool

private abbrev cut : Interface where
  View := Unit
  State _ := CutState
  Command _ := Unit
  Response _ := Empty
  next r := nomatch r
  Terminal := Bool
  row s _ o := o = .inr s.1
  total s _ := ⟨.inr s.1, rfl⟩

private def price : Pricing cut where
  priced s _ o paid := o = .inr s.1 ∧ paid = s.2.toNat
  project _ _ _ := ⟨fun row => ⟨_, row, rfl⟩, fun ⟨_, row, _⟩ => row⟩

private def finish : Client cut 1 () := .act () fun r => nomatch r

private def cutRoot (s : CutState) : Residual cut () := root (initial (· = s))

private def singleClass (_ : CutState) : Unit := ()

private theorem cut_class (s : CutState) :
    FiberMaxima (projectFiber singleClass (cutRoot s).history) (fun _ => some 0) := by
  constructor
  · intro c k placed
    cases c
    obtain rfl : 0 = k := Option.some.inj placed
    exact ⟨s, rfl, rfl, rfl⟩
  · rintro _ _ ⟨_, _, _, rfl⟩
    exact ⟨0, rfl, Nat.le_refl _⟩

private theorem cut_budget (s : CutState) (b : Nat) :
    Fits price b (cutRoot s) finish ↔ s.2.toNat ≤ b := by
  constructor
  · intro fits
    have paid : 0 + s.2.toNat ≤ b :=
      fits.2 s 0 ⟨rfl, rfl⟩ (.source s.1) s.2.toNat (Or.inl ⟨s.1, ⟨rfl, rfl⟩, rfl⟩)
    simpa only [Nat.zero_add] using paid
  · intro bound
    refine ⟨trivial, ?_⟩
    rintro start _ ⟨same, rfl⟩ _ spent (⟨_, ⟨_, fee⟩, _⟩ | ⟨reply, _, _, _, _, _, _⟩)
    · subst start
      change spent = s.2.toNat at fee
      simpa only [Nat.zero_add, fee] using bound
    · exact nomatch reply

private theorem cut_source (s : CutState) (z : Bool) :
    Source (cutRoot s) finish z ↔ z = s.1 := by
  simp [Source, Possible, cutRoot, root, initial, finish, Client.Ends]

private theorem exactCutRows : PairedRowImmediateObservation.Match price (fun {_} s t => s = t) where
  continuing := by
    intro _ _ _ _ reply
    exact nomatch reply
  terminalReason := by
    rintro _ s _ _ _ fee rfl row
    exact ⟨fee, row⟩
  terminalSpend := by
    rintro _ s _ _ reason fee rfl row
    exact ⟨.inr reason, fee, row, Nat.le_refl _⟩

private def exampleHistory (amounts : List Nat) : History cut () :=
  fun state k => state = (false, true) ∧ k ∈ amounts

private def examplePeak (state : CutState) : Option Nat := if state = (false, true) then some 2 else none

private theorem example_peaks (amounts : List Nat) (attained : 2 ∈ amounts)
    (within : ∀ k ∈ amounts, k ≤ 2) :
    FiberMaxima (projectFiber id (exampleHistory amounts)) examplePeak := by
  constructor
  · intro state k hit
    by_cases key : state = (false, true)
    · have eq : 2 = k := Option.some.inj (by simpa only [examplePeak, if_pos key] using hit)
      subst k
      exact ⟨state, rfl, key, attained⟩
    · simp [examplePeak, key] at hit
  · rintro _ k ⟨state, rfl, key, member⟩
    exact ⟨2, by simp [examplePeak, key], within k member⟩

/-- Removing a spend below the peak preserves each observation here. -/
theorem class_peak_preserves_all_caps {depth : Nat} (client : Client cut depth ()) (b : Nat) :
    ClientAgree price b ⟨exampleHistory [1, 2], (· = true), 6 ≤ b⟩
      ⟨exampleHistory [2], (· = true), 6 ≤ b⟩ client :=
  client_agree (fun _ s => s) exactCutRows
    (example_peaks [1, 2] (by simp) (by intro k h; simp at h; omega))
    (example_peaks [2] (by simp) (by intro k h; simp at h; omega))
    (fun _ => Iff.rfl) 6 b client

/-- Empty returning matrices and equal start peaks can still expose different charges. -/
theorem returning_agreement_misses_final_fee :
    let peak : Unit → Option Nat := fun _ => some 0
    FiberMaxima (projectFiber singleClass (cutRoot (false, false)).history) peak ∧
    FiberMaxima (projectFiber singleClass (cutRoot (false, true)).history) peak ∧
    ¬ ClientAgree price 0 (cutRoot (false, false)) (cutRoot (false, true)) finish := by
  refine ⟨cut_class _, cut_class _, fun agreed => ?_⟩
  have left := (cut_budget (false, false) 0).2 (by decide)
  exact (by decide : ¬ true.toNat ≤ 0) ((cut_budget (false, true) 0).1 (agreed.2.2.1 left))

/-- Equal fees and class peaks do not make the exact source reasons agree. -/
theorem price_agreement_misses_reason :
    (∀ b, Fits price b (cutRoot (false, false)) finish ↔ Fits price b (cutRoot (true, false)) finish) ∧
    ¬ ClientAgree price 0 (cutRoot (false, false)) (cutRoot (true, false)) finish := by
  refine ⟨fun b => (cut_budget (false, false) b).trans (cut_budget (true, false) b).symm,
    fun agreed => ?_⟩
  have left := (cut_source (false, false) false).2 rfl
  exact Bool.noConfusion ((cut_source (true, false) false).1 ((agreed.2.1 false).1 left))

end Examples

end Minerva.Transition.ClasswiseAllCap

/-- info: 'Minerva.Transition.ClasswiseAllCap.reconstruct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ClasswiseAllCap.reconstruct

/-- info: 'Minerva.Transition.ClasswiseAllCap.equal_peaks_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ClasswiseAllCap.equal_peaks_iff

/-- info: 'Minerva.Transition.ClasswiseAllCap.client_agree' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.ClasswiseAllCap.client_agree

/-- info: 'Minerva.Transition.ClasswiseAllCap.Examples.class_peak_preserves_all_caps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ClasswiseAllCap.Examples.class_peak_preserves_all_caps

/-- info: 'Minerva.Transition.ClasswiseAllCap.Examples.returning_agreement_misses_final_fee' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.ClasswiseAllCap.Examples.returning_agreement_misses_final_fee

/-- info: 'Minerva.Transition.ClasswiseAllCap.Examples.price_agreement_misses_reason' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.ClasswiseAllCap.Examples.price_agreement_misses_reason
