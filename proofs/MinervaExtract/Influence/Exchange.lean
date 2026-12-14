/- The generated horizon over the generated merge (S826 intake).

`MinervaOrder.TemporalExchange` proves that every seed agrees after a sequence
of rounds, for every coverage order inside them, exactly when the one-hop
temporal product of the rounds' influence graphs is complete, and that the
exact worst-case time is the first complete prefix. `Influence.Proofs` proves
that the generated `horizon` returns that prefix for every join-semilattice
with a strict pair. This module names the join: canonical vectors under the
generated `merge`, the anti-entropy exchange in which each station replaces
its vector by the merge of what it reads. The two statements compose: the
shipped horizon is the exact agreement time of anti-entropy over the shipped
merge, for the declared topology.

Everything here is word-level. The claims remain relative to translation
adequacy; the vector side inherits the executable collection model of the
VersionVector slice, the influence side introduces no external model. -/
import Influence.Proofs
import Influence.Declared
import VersionVector.Exchange

open Aeneas Aeneas.Std Result
open minerva
open MinervaOrder.TemporalExchange MinervaOrder.DeclaredSet

namespace Influence.Exchange

open VersionVector.Exchange (Canon bottom unit bottom_lt_unit)

/-- The generated horizon is the exact worst-case agreement time of anti-entropy over the
generated merge for the declared sequence: `some r` means every seed of canonical vectors
agrees after the first `r` rounds under every covering schedule and some seed does not after
any fewer; `none` means no prefix of the declaration agrees. -/
theorem horizon_merge_agreement {n : ℕ} (hpos : 0 < n) (hle : n ≤ 64) (stations : Std.Usize)
    (hs : stations.val = n) (rounds : Slice Influence.Rel)
    (hwf : ∀ R ∈ rounds.val, Influence.WF n R) :
    haveI : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
    ∃ out : Option Std.Usize, minerva.metis.influence.Influence.horizon stations rounds = ok out ∧
      match out with
      | some h => h.val ≤ rounds.val.length ∧
          Influence.AgreesBy Canon (Influence.graphsOf rounds.val hwf) h.val ∧
          ∀ r', r' < h.val → ¬Influence.AgreesBy Canon (Influence.graphsOf rounds.val hwf) r'
      | none => ∀ r', r' ≤ rounds.val.length →
          ¬Influence.AgreesBy Canon (Influence.graphsOf rounds.val hwf) r' :=
  Influence.horizon_agreement hpos hle stations hs rounds hwf Canon ⟨bottom, unit, bottom_lt_unit⟩

/-- The generated product and completeness check decide agreement of anti-entropy over the
generated merge for the whole declaration. -/
theorem product_merge_agreement {n : ℕ} (hpos : 0 < n) (hle : n ≤ 64) (stations : Std.Usize)
    (hs : stations.val = n) (rounds : Slice Influence.Rel)
    (hwf : ∀ R ∈ rounds.val, Influence.WF n R) :
    haveI : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
    ∃ P : Influence.Rel, ∃ b : Bool,
      minerva.metis.influence.Influence.product stations rounds = ok (some P) ∧
      minerva.metis.influence.Influence.is_complete P = ok b ∧
      (b = true ↔ Influence.AgreesBy Canon (Influence.graphsOf rounds.val hwf) rounds.val.length) :=
  Influence.product_complete_iff hpos hle stations hs rounds hwf Canon ⟨bottom, unit, bottom_lt_unit⟩

/-- The shipped decision on the static union of a declared set is exactly whether some
schedule over the set agrees under the generated merge: the generated `union_all` then
`is_strongly_connected` answers `true` exactly when some word over the set of at most
`2 n - 2` rounds makes every seed of canonical vectors agree under every covering schedule,
and answers `false` exactly when no word of any length does. -/
theorem union_merge_agreement {n : ℕ} (hpos : 0 < n) (hle : n ≤ 64) (stations : Std.Usize)
    (hs : stations.val = n) (set : Slice Influence.Rel)
    (hwf : ∀ R ∈ set.val, Influence.WF n R) :
    haveI : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
    ∃ U : Influence.Rel, ∃ b : Bool,
      minerva.metis.influence.Influence.union_all stations set = ok (some U) ∧
      minerva.metis.influence.Influence.is_strongly_connected U = ok b ∧
      (b = true ↔ ∃ w : List (Fin set.val.length), w.length ≤ 2 * n - 2 ∧
        Influence.AgreesBy Canon (w.map (Influence.Declared.alphabet set.val hwf)) w.length) ∧
      (b = false ↔ ∀ w : List (Fin set.val.length),
        ¬Influence.AgreesBy Canon (w.map (Influence.Declared.alphabet set.val hwf)) w.length) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
  obtain ⟨U, b, hU, hb, hprim, hword⟩ :=
    Influence.Declared.union_all_primitive hpos hle stations hs set hwf
  have hagree : ∀ w : List (Fin set.val.length),
      Influence.AgreesBy Canon (w.map (Influence.Declared.alphabet set.val hwf)) w.length ↔
        Complete (wordProduct (Influence.Declared.alphabet set.val hwf) w) := by
    intro w
    rw [Influence.agreesBy_iff ⟨bottom, unit, bottom_lt_unit⟩,
      List.take_of_length_le (by simp)]
  refine ⟨U, b, hU, hb, ?_, ?_⟩
  · constructor
    · intro htrue
      obtain ⟨w, hlen, hw⟩ := hword htrue
      exact ⟨w, hlen, (hagree w).mpr hw⟩
    · rintro ⟨w, _, hw⟩
      exact hprim.mpr ⟨w, (hagree w).mp hw⟩
  · rw [Bool.eq_false_iff, Ne, hprim]
    simp only [Primitive, not_exists, hagree]

/-- The shipped decision on every member of a declared set is exactly the uniform-horizon
condition under the generated merge: the generated `is_strongly_connected` answers `true` on
every member exactly when every infinite word over the set has one uniform round bound
after which every seed of canonical vectors agrees under every covering schedule, and then
`n - 1` rounds suffice. -/
theorem members_merge_agreement {n : ℕ} (hpos : 0 < n) (set : Slice Influence.Rel)
    (hwf : ∀ R ∈ set.val, Influence.WF n R) :
    haveI : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
    ((∀ R ∈ set.val, minerva.metis.influence.Influence.is_strongly_connected R = ok true) ↔
      ∃ H, ∀ α : ℕ → Fin set.val.length,
        Influence.AgreesBy Canon (prefixList (Influence.Declared.alphabet set.val hwf ∘ α) H) H) ∧
    ((∀ R ∈ set.val, minerva.metis.influence.Influence.is_strongly_connected R = ok true) →
      ∀ α : ℕ → Fin set.val.length,
        Influence.AgreesBy Canon (prefixList (Influence.Declared.alphabet set.val hwf ∘ α) (n - 1))
          (n - 1)) := by
  haveI : Nonempty (Fin n) := ⟨⟨0, hpos⟩⟩
  have hagree : ∀ (α : ℕ → Fin set.val.length) (H : ℕ),
      Influence.AgreesBy Canon (prefixList (Influence.Declared.alphabet set.val hwf ∘ α) H) H ↔
        Complete (prefixProduct (Influence.Declared.alphabet set.val hwf ∘ α) H) := by
    intro α H
    rw [Influence.agreesBy_iff ⟨bottom, unit, bottom_lt_unit⟩,
      List.take_of_length_le (by simp)]
  refine ⟨?_, fun hall α => (hagree α (n - 1)).mpr
    (Influence.Declared.members_sc_complete set hwf hall α)⟩
  rw [Influence.Declared.members_sc_uniform set hwf, ← uniform_iff_all_sc]
  simp only [hagree]

/-! ## Axiom footprints -/

/-- info: 'Influence.Exchange.horizon_merge_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Exchange.horizon_merge_agreement

/-- info: 'Influence.Exchange.product_merge_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Exchange.product_merge_agreement

/-- info: 'Influence.Exchange.union_merge_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Exchange.union_merge_agreement

/-- info: 'Influence.Exchange.members_merge_agreement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Influence.Exchange.members_merge_agreement
end Influence.Exchange
