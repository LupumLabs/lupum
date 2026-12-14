import Minerva.Process.Deadlock.Pattern

/-!
# A checker for potential cycles by enumeration

THEOREM. For `Fin n` threads, a potential cycle exists exactly when a bounded search
finds a witness (`potentialCycle_iff_searched`). So `PotentialCycle` is decidable
(`instDecidablePotentialCycle`), and stuck reachability of `Nested`, `NoReacquire`
and `Balanced` programs is decided by it (`stuck_reachable_iff_decide`).

## Setting

`Pattern.Cycle` and PATTERN. A witness gives positions `k j`, read with `take` and the
operation at `k j`, for `r + 2` distinct threads `τ j`.

## What the module owns

* `WaitsInto`: the next operation is an acquire of a lock in a given set.
* `Witness` and `Searched`: the search ranges over r < n, thread maps
  `Fin (r + 2) → Fin n`, and positions below the total script length. Both are
  decidable.
* `potentialCycle_iff_searched`, the decidable instances (also for `Balanced`), and
  `stuck_reachable_iff_decide`.

## Non-claims

The search is an exponential enumeration with no cost bound. It is not the
fixed-parameter algorithm of the report: colour coding in n + d, the separating family,
and matching in m stay paper (`R:149-197`). A found witness certifies some deadlock; it
is not a schedule to its positions. These are model theorems; they make no claim about
a Rust source program or the shipped explorer.

## Placement

The `Process.lean` root does not import this module. The `Minerva.Process.*` glob
builds it, and `module-guard-counts.tsv` enrols it.

## Citations

The report, the two interfaces ExactEndpointCheck and PotentialCycleCheck
(`R:147`). The checker is a deduction over our semantics, not a quotation.
-/

namespace Minerva.Process.Deadlock.Pattern

open MinervaOrder.Spine
open Minerva.Process.Deadlock.Locks
open Minerva.Process.Deadlock.Reduction
open Minerva.Process.Deadlock.History

variable {L Θ : Type*}

section Checker

variable [DecidableEq L] {n : ℕ}

/-- `Balanced` is decidable for finitely many threads. -/
instance instDecidableBalanced [Fintype Θ] (P : Θ → List (Op L)) : Decidable (Balanced P) :=
  inferInstanceAs (Decidable (∀ i, held (P i) = ∅))

/-- The next operation is an acquire of a lock in `H`. -/
def WaitsInto (o : Option (Op L)) (H : Finset L) : Prop :=
  match o with
  | some (.acquire l) => l ∈ H
  | _ => False

instance (o : Option (Op L)) (H : Finset L) : Decidable (WaitsInto o H) := by
  unfold WaitsInto
  split <;> infer_instance

omit [DecidableEq L] in
theorem waitsInto_iff {o : Option (Op L)} {H : Finset L} :
    WaitsInto o H ↔ ∃ l, o = some (.acquire l) ∧ l ∈ H := by
  unfold WaitsInto
  split <;> simp_all

/-- A potential cycle at positions: `r + 2` distinct threads `τ`, each at position
`k j`. -/
def Witness (P : Fin n → List (Op L)) (r : ℕ) (τ : Fin (r + 2) → Fin n) (k : Fin (r + 2) → ℕ) :
    Prop :=
  Function.Injective τ ∧
    (∀ j j', j ≠ j' → Disjoint (held ((P (τ j)).take (k j))) (held ((P (τ j')).take (k j')))) ∧
    ∀ j, WaitsInto (P (τ j))[k j]? (held ((P (τ (j + 1))).take (k (j + 1))))

instance (P : Fin n → List (Op L)) (r : ℕ) (τ : Fin (r + 2) → Fin n) (k : Fin (r + 2) → ℕ) :
    Decidable (Witness P r τ k) := by
  unfold Witness
  infer_instance

/-- The search space: at most `n` cycle lengths, thread maps, and positions below the
total script length. -/
def Searched (P : Fin n → List (Op L)) : Prop :=
  ∃ r, r < n ∧ ∃ τ : Fin (r + 2) → Fin n, ∃ k : Fin (r + 2) → Fin (∑ i, (P i).length),
    Witness P r τ fun j => k j

instance (P : Fin n → List (Op L)) : Decidable (Searched P) := by
  unfold Searched
  infer_instance

/-- A potential cycle exactly when the bounded search finds a witness. -/
theorem potentialCycle_iff_searched (P : Fin n → List (Op L)) :
    PotentialCycle P ↔ Searched P := by
  constructor
  · rintro ⟨c⟩
    have hr : c.len < n := by
      have := Fintype.card_le_of_injective _ c.inj
      simp at this
      omega
    have hk : ∀ j, (c.pre j).length < ∑ i, (P i).length := by
      intro j
      obtain ⟨z, hz⟩ := c.wait j
      have h1 : (c.pre j).length < (P (c.thread j)).length := by rw [hz]; simp
      exact lt_of_lt_of_le h1
        (Finset.single_le_sum (f := fun i => (P i).length) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ _))
    have htake : ∀ j, (P (c.thread j)).take (c.pre j).length = c.pre j := by
      intro j
      obtain ⟨z, hz⟩ := c.wait j
      rw [hz, List.take_left]
    refine ⟨c.len, hr, c.thread, fun j => ⟨_, hk j⟩, c.inj, fun j j' hjj' => ?_, fun j => ?_⟩
    · simp only [htake]
      exact c.disjoint j j' hjj'
    · simp only [htake]
      obtain ⟨z, hz⟩ := c.wait j
      refine waitsInto_iff.mpr ⟨c.req j, ?_, c.next j⟩
      rw [hz]
      simp
  · rintro ⟨r, -, τ, k, hinj, hdisj, hwait⟩
    have hw : ∀ j, ∃ l, (P (τ j))[(k j : ℕ)]? = some (.acquire l) ∧
        l ∈ held ((P (τ (j + 1))).take (k (j + 1))) := fun j => waitsInto_iff.mp (hwait j)
    choose req hreq using hw
    refine ⟨⟨r, τ, fun j => (P (τ j)).take (k j), req, hinj, fun j => ?_, hdisj,
      fun j => (hreq j).2⟩⟩
    have hlt : (k j : ℕ) < (P (τ j)).length := by
      by_contra h
      have h1 := (hreq j).1
      rw [List.getElem?_eq_none (by omega)] at h1
      cases h1
    refine ⟨(P (τ j)).drop (k j + 1), ?_⟩
    have hget : (P (τ j))[(k j : ℕ)] = .acquire (req j) := by
      have := (hreq j).1
      rw [List.getElem?_eq_getElem hlt] at this
      exact Option.some.inj this
    rw [← hget, ← List.drop_eq_getElem_cons hlt, List.take_append_drop]

/-- `PotentialCycle` is decidable for finitely many threads, by enumeration. -/
instance instDecidablePotentialCycle (P : Fin n → List (Op L)) : Decidable (PotentialCycle P) :=
  decidable_of_iff _ (potentialCycle_iff_searched P).symm

/-- Stuck reachability of admitted programs, decided by the enumeration. -/
theorem stuck_reachable_iff_decide {P : Fin n → List (Op L)} (hn : Nested P)
    (hr : NoReacquire P) (bal : Balanced P) :
    system.closure (Stuck system Final) (root P) ↔ decide (PotentialCycle P) = true := by
  rw [decide_eq_true_iff]
  exact stuck_reachable_iff_potentialCycle hn hr bal

end Checker

end Minerva.Process.Deadlock.Pattern

/-- info: 'Minerva.Process.Deadlock.Pattern.waitsInto_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.waitsInto_iff

/-- info: 'Minerva.Process.Deadlock.Pattern.potentialCycle_iff_searched' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.potentialCycle_iff_searched

/-- info: 'Minerva.Process.Deadlock.Pattern.stuck_reachable_iff_decide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Deadlock.Pattern.stuck_reachable_iff_decide
