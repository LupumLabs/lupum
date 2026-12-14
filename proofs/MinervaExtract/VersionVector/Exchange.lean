/- Join exchange over the generated `merge` (S824 intake).

`MinervaOrder.FairClosure` proves the topology results of the finite fair
closure layer for uniform join exchange over any join-semilattice: the
common fixed points are the edge-nondecreasing vectors, the least one
above a seed is the ancestor join, that least fixed point is diagonal for
every seed exactly when the influence graph is strongly connected, and a
strongly connected exchange is diagonal after diameter many coverage
rounds. This module states those
results at the generated code. Canonical vectors under the denotational
order form a join-semilattice whose join is the value the generated
`merge` returns; the exchange is anti-entropy in which each station
replaces its vector by the merge of what it reads.

Everything here is a word-level statement: no fairness, no potential,
and no run enters. The fair-run stabilization over this carrier needs a
potential on canonical vectors and is owed. The claims remain relative
to the executable collection model and to translation adequacy; no new
extraction touchpoint is introduced. -/
import VersionVector.LatticeLaws
import MinervaOrder.FairClosure

open Aeneas Aeneas.Std Result WP
open minerva

namespace VersionVector.Exchange

open MinervaOrder.FairClosure

abbrev Vector := minerva.metis.version_vector.VersionVector

/-- A canonical vector: positive, ordered entries. -/
def Canon := {v : Vector // Wire.EncoderWellFormed v}

/-- Generated merge returns a canonical least upper bound. -/
theorem merge_ok (a b : Canon) :
    ∃ r, minerva.metis.version_vector.lattice.version_vector_merge_extraction_root a.1 b.1 =
        ok r ∧
      Wire.EncoderWellFormed r ∧ PointwiseLE a.1 r ∧ PointwiseLE b.1 r ∧
        ∀ u, PointwiseLE a.1 u → PointwiseLE b.1 u → PointwiseLE r u := by
  have h := LatticeLaws.merge_least_upper_bound a.1 b.1 a.2 b.2
  cases hm : minerva.metis.version_vector.lattice.version_vector_merge_extraction_root a.1 b.1 with
  | ok r =>
    rw [hm] at h
    exact ⟨r, rfl, by simpa using h⟩
  | fail e => rw [hm] at h; simp at h
  | div => rw [hm] at h; simp at h

/-- The join: the value the generated merge returns. -/
noncomputable def join (a b : Canon) : Canon :=
  ⟨Classical.choose (merge_ok a b), (Classical.choose_spec (merge_ok a b)).2.1⟩

theorem merge_eq_join (a b : Canon) :
    minerva.metis.version_vector.lattice.version_vector_merge_extraction_root a.1 b.1 =
      ok (join a b).1 :=
  (Classical.choose_spec (merge_ok a b)).1

instance : LE Canon := ⟨fun a b => PointwiseLE a.1 b.1⟩

theorem le_def (a b : Canon) : a ≤ b ↔ PointwiseLE a.1 b.1 := Iff.rfl

instance : PartialOrder Canon where
  le_refl a := LatticeLaws.pointwiseLE_refl a.1
  le_trans _ _ _ := LatticeLaws.pointwiseLE_trans
  le_antisymm a b h₁ h₂ := Subtype.ext (LatticeLaws.pointwiseLE_antisymm a.1 b.1 a.2 b.2 h₁ h₂)

/-- Canonical vectors are a join-semilattice under the generated merge. -/
noncomputable instance : SemilatticeSup Canon where
  sup := join
  le_sup_left a b := (Classical.choose_spec (merge_ok a b)).2.2.1
  le_sup_right a b := (Classical.choose_spec (merge_ok a b)).2.2.2.1
  sup_le _ _ c hac hbc := (Classical.choose_spec (merge_ok _ _)).2.2.2.2 c.1 hac hbc

theorem sup_eq_join (a b : Canon) : a ⊔ b = join a b := rfl

/-- The empty vector. -/
def bottom : Canon := ⟨⟨⟨[]⟩⟩, by
  unfold Wire.EncoderWellFormed MinervaExtract.OrderedEntries.Canonical
  exact ⟨trivial, MinervaExtract.OrderedEntries.ordered_nil⟩⟩

/-- One station observed once. -/
def unit : Canon := ⟨⟨⟨[(1#u32, 1#u64)]⟩⟩, by
  unfold Wire.EncoderWellFormed MinervaExtract.OrderedEntries.Canonical
    MinervaExtract.OrderedEntries.Positive MinervaExtract.OrderedEntries.Ordered
  simp⟩

/-- Canonical vectors have a strict pair. -/
theorem bottom_lt_unit : bottom < unit := by
  refine lt_of_le_of_ne (fun _ => Nat.zero_le _) fun h => ?_
  have := congrArg (fun v : Canon => denoteNat v.1.counters.entries 1#u32) h
  simp [bottom, unit, denoteNat] at this

section Topology

variable {ι : Type*} [DecidableEq ι] [Fintype ι] (N : ι → Finset ι) (hself : ∀ i, i ∈ N i)

/-- Anti-entropy over the generated merge: station `i` replaces its vector by the join of
the vectors it reads. -/
noncomputable abbrev exchange : ι → (ι → Canon) → ι → Canon := joinUpdate (S := Canon) N hself

omit [Fintype ι] in
/-- A table is fixed by every station exactly when it is nondecreasing along every
influence edge. -/
theorem commonFixed_exchange_iff {y : ι → Canon} :
    CommonFixed (exchange N hself) y ↔ ∀ j i, j ∈ N i → y j ≤ y i :=
  commonFixed_joinUpdate_iff N hself

/-- The merge of the seeds that reach `i` is the least common fixed point above the
seed. -/
theorem exchange_leastCommonFixed (a : ι → Canon) :
    LeastCommonFixed (exchange N hself) a (ancJoin N a) :=
  ancJoin_leastCommonFixed N hself a

/-- A strongly connected exchange is diagonal at the global merge after diameter many
coverage rounds, in any interleaving and with any tail. -/
theorem exchange_diagonal_of_diameter [Nonempty ι] {D : ℕ} (hD : Diameter N D) (a : ι → Canon)
    {w : List ι} (hw : Factorization D w) :
    stepWord (exchange N hself) w a = fun _ => Finset.univ.sup' Finset.univ_nonempty a :=
  joinExchange_diagonal_of_diameter N hself hD a hw

/-- The least common fixed table above the seed is diagonal for every seed exactly
when the influence graph is strongly connected. No run enters: which schedules reach
that table is a separate statement. -/
theorem exchange_agree_iff [Nonempty ι] :
    (∀ a : ι → Canon, Diagonal (ancJoin N a)) ↔ StronglyConnected N :=
  agree_iff_stronglyConnected N ⟨bottom, unit, bottom_lt_unit⟩

end Topology



/-! ## Axiom footprints -/

/-- info: 'VersionVector.Exchange.merge_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.Exchange.merge_ok

/-- info: 'VersionVector.Exchange.merge_eq_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.Exchange.merge_eq_join

/-- info: 'VersionVector.Exchange.le_def' does not depend on any axioms -/
#guard_msgs in
#print axioms VersionVector.Exchange.le_def

/-- info: 'VersionVector.Exchange.sup_eq_join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.Exchange.sup_eq_join

/-- info: 'VersionVector.Exchange.bottom_lt_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.Exchange.bottom_lt_unit

/-- info: 'VersionVector.Exchange.commonFixed_exchange_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.Exchange.commonFixed_exchange_iff

/-- info: 'VersionVector.Exchange.exchange_leastCommonFixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.Exchange.exchange_leastCommonFixed

/-- info: 'VersionVector.Exchange.exchange_diagonal_of_diameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.Exchange.exchange_diagonal_of_diameter

/-- info: 'VersionVector.Exchange.exchange_agree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms VersionVector.Exchange.exchange_agree_iff

end VersionVector.Exchange
