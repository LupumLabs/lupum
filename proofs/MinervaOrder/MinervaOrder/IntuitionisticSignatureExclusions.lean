import MinervaOrder.IntuitionisticSignatureSupport
import Mathlib.Data.PNat.Basic

/-! Positive ranks justify exclusion only after every possible witness is excluded. -/

namespace MinervaOrder.Intuitionistic.Finite.Signature

variable {a k : ℕ} (code : Program (Fin a) k)

structure Exclusion where
  reason : code.Implications
  rank : ℕ+

abbrev Exclusions := LocalType code → Option (Exclusion code)

def ValidExclusions (records : Exclusions code) : Prop :=
  ∀ source, match records source with
  | none => True
  | some entry => source.val.2 entry.reason = false ∧
      ∀ target : LocalType code, Witness code source.val entry.reason target.val →
        match records target with
        | none => False
        | some predecessor => predecessor.rank.val < entry.rank.val

theorem exclusions_rank_sound (members : Set (LocalType code)) (supported : Supported code members)
    (records : Exclusions code) (valid : ValidExclusions code records) (rank : ℕ) :
    ∀ source entry, entry.rank.val = rank → records source = some entry →
      source ∉ members := by
  induction rank using Nat.strong_induction_on with
  | h rank ih =>
    intro source entry rankEq found member
    have checks : source.val.2 entry.reason = false ∧
        ∀ target : LocalType code, Witness code source.val entry.reason target.val →
          match records target with
          | none => False
          | some predecessor => predecessor.rank.val < entry.rank.val := by
      simpa only [ValidExclusions, found] using valid source
    obtain ⟨target, present, witness⟩ := supported source member entry.reason checks.1
    have dependency := checks.2 target witness
    cases prior : records target with
    | none => simp only [prior] at dependency
    | some predecessor =>
      have smaller : predecessor.rank.val < rank := by simpa only [prior, rankEq] using dependency
      exact ih predecessor.rank.val smaller target predecessor rfl prior present

theorem supported_survives (members : Set (LocalType code)) (supported : Supported code members)
    (records : Exclusions code) (valid : ValidExclusions code records) :
    members ⊆ {source | records source = none} := by
  intro source member
  cases found : records source with
  | none => exact found
  | some entry =>
    exact False.elim
      (exclusions_rank_sound code members supported records valid entry.rank.val source entry rfl found member)

theorem excluded_unrealizable {W : Type*} [Preorder W] (M : Intuitionistic.Model W (Fin a))
    (records : Exclusions code) (valid : ValidExclusions code records)
    (source : LocalType code) (entry : Exclusion code) (found : records source = some entry)
    (w : W) : actual code M w ≠ source.val := by
  intro same
  have member : source ∈ actualProfiles code M := ⟨w, Subtype.ext same⟩
  exact exclusions_rank_sound code _ (actual_supported code M) records valid entry.rank.val
    source entry rfl found member

theorem no_actual_excluded {W : Type*} [Preorder W] (M : Intuitionistic.Model W (Fin a))
    (records : Exclusions code) (valid : ValidExclusions code records) (w : W) :
    records (actualType code M w) = none :=
  supported_survives code _ (actual_supported code M) records valid ⟨w, rfl⟩

end MinervaOrder.Intuitionistic.Finite.Signature

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.exclusions_rank_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.exclusions_rank_sound

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.supported_survives' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.supported_survives

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.excluded_unrealizable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.excluded_unrealizable

/-- info: 'MinervaOrder.Intuitionistic.Finite.Signature.no_actual_excluded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Signature.no_actual_excluded
