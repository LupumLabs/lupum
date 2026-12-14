import Minerva.Experiments.RunKoszul.TwoJobCredit

/-!
# Verdicts from a checked two-job credit summary

The runner uses the stored peak and retained witnesses. Validity binds the
summary to the original helper. Both serial endpoints share the same peak
for exact reserve/return jobs.
-/

namespace Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs

structure Footprints where
  first : Load
  second : Load
  firstNonnegative : 0 ≤ first
  secondNonnegative : 0 ≤ second

inductive Verdict where
  | endpointInadmissible
  | disconnected
  | connected (witness : RetainedPrefix)
  deriving DecidableEq

def query {charges : List Load}
    (summary : {s : CreditSummary // s.ValidFor charges}) (jobs : Footprints) (cap : Load) :
    Verdict :=
  if (jobs.first ⊔ jobs.second) ⊔ summary.val.peak ≤ cap then
    match summary.val.findCredit? (cap - (jobs.first ⊔ jobs.second))
        (cap - jobs.first - jobs.second) with
    | some witness => .connected witness
    | none => .disconnected
  else .endpointInadmissible

def Verdict.Correct (charges : List Load) (jobs : Footprints) (cap : Load) : Verdict → Prop
  | .endpointInadmissible =>
    ¬ Legal charges jobs.first jobs.second cap (parked .aabb 0) ∧
      ¬ Legal charges jobs.first jobs.second cap (parked .bbaa 0)
  | .disconnected =>
    Legal charges jobs.first jobs.second cap (parked .aabb 0) ∧
      Legal charges jobs.first jobs.second cap (parked .bbaa 0) ∧
      ¬ Connected charges jobs.first jobs.second cap
  | .connected witness =>
    Legal charges jobs.first jobs.second cap (parked .aabb 0) ∧
      Legal charges jobs.first jobs.second cap (parked .bbaa 0) ∧
      Connected charges jobs.first jobs.second cap ∧
      witness.index ≤ charges.length ∧ witness.point = prefixPoint charges witness.index ∧
      witness.point.Within (cap - (jobs.first ⊔ jobs.second)) (cap - jobs.first - jobs.second)

theorem query_correct {charges : List Load}
    (summary : {s : CreditSummary // s.ValidFor charges}) (jobs : Footprints) (cap : Load) :
    (query summary jobs cap).Correct charges jobs cap := by
  have source := serial_legal_iff jobs.firstNonnegative
    (Or.inl rfl : Pattern.aabb = .aabb ∨ Pattern.aabb = .bbaa)
    (H := charges) (b := jobs.second) (cap := cap)
  have target := serial_legal_iff jobs.firstNonnegative
    (Or.inr rfl : Pattern.bbaa = .aabb ∨ Pattern.bbaa = .bbaa)
    (H := charges) (b := jobs.second) (cap := cap)
  unfold query
  split
  next admitted =>
    have fits : (jobs.first ⊔ jobs.second) ⊔ peak charges ≤ cap :=
      summary.property.peak_eq ▸ admitted
    have exactCredit := connected_iff_credit jobs.firstNonnegative jobs.secondNonnegative fits
    have exactFind := summary.property.findCredit_isSome_iff
      (cap - (jobs.first ⊔ jobs.second)) (cap - jobs.first - jobs.second)
    split
    next witness found =>
      have member := List.mem_of_find?_eq_some found
      have ⟨bound, named⟩ := summary.property.realizes witness member
      have checked := List.find?_some
        (p := fun (entry : RetainedPrefix) => decide (entry.point.Within (cap - (jobs.first ⊔ jobs.second))
          (cap - jobs.first - jobs.second))) found
      have credit : TwoJobCredit charges jobs.first jobs.second cap :=
        ⟨witness.index, bound, named ▸ of_decide_eq_true checked⟩
      exact ⟨source.mpr fits, target.mpr fits, exactCredit.mpr credit,
        bound, named, of_decide_eq_true checked⟩
    next absent =>
      refine ⟨source.mpr fits, target.mpr fits, ?_⟩
      intro path
      have somePrefix := exactFind.mpr (exactCredit.mp path)
      simp [absent] at somePrefix
  next denied =>
    have forbidden : ¬ (jobs.first ⊔ jobs.second) ⊔ peak charges ≤ cap :=
      summary.property.peak_eq ▸ denied
    exact ⟨fun h => forbidden (source.mp h), fun h => forbidden (target.mp h)⟩

/--
info: 'Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs.query_correct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms query_correct

end Minerva.Experiments.RunKoszul.ResourceCredit.TwoJobs
