import Minerva.Transition.PairedRowSpend

set_option autoImplicit false

/-!
# Single-slot replay on priced rows

A slot relates two states at the same public view. Until a row credits that
slot, the twin can deliver the same response and retain the relation, or
terminate with the same reason. The matching row may have a different price.
-/

namespace Minerva.Transition.SingleSlotReplay

open Minerva.Transition.TypedExitTesting (Client Ending Interface)
open Minerva.Transition.PairedRowSpend (Pricing Runs ends_iff_exists_runs)

universe i j
variable {I : Interface.{i}} {Slot : Type j} {p : Pricing I}

structure Rules (p : Pricing I) (Slot : Type j) where
  related : Slot → {v : I.View} → I.State v → I.State v → Prop
  credit : {v : I.View} → I.State v → (a : I.Command v) →
    ((Σ r : I.Response a, I.State (I.next r)) ⊕ I.Terminal) → Nat → Option Slot
  paid : ∀ {v} {s : I.State v} {a : I.Command v} {o k slot},
    p.priced s a o k → credit s a o k = some slot → 1 ≤ k
  continuing : ∀ {v slot} {s twin : I.State v} {a : I.Command v}
    {r : I.Response a} {t : I.State (I.next r)} {k},
    related slot s twin → p.priced s a (.inl ⟨r, t⟩) k →
    credit s a (.inl ⟨r, t⟩) k ≠ some slot →
    ∃ u l, p.priced twin a (.inl ⟨r, u⟩) l ∧ related slot t u
  terminal : ∀ {v slot} {s twin : I.State v} {a : I.Command v} {reason k},
    related slot s twin → p.priced s a (.inr reason) k →
    credit s a (.inr reason) k ≠ some slot → ∃ l, p.priced twin a (.inr reason) l

private theorem credit_length_le (rules : Rules p Slot) {v : I.View} {s : I.State v}
    {a : I.Command v} {o k} (row : p.priced s a o k) :
    (rules.credit s a o k).toList.length ≤ k := by
  cases credited : rules.credit s a o k with
  | none => simp
  | some slot => exact rules.paid row credited

/-- The list of credits along one run has length at most its spend.
A twin for a slot absent from that list can replay the same ending. -/
theorem replay_of_runs (rules : Rules p Slot) {d : Nat} {v : I.View} (c : Client I d v)
    {s : I.State v} {e : Ending I.Terminal} {k : Nat} (run : Runs p c s e k) :
    ∃ seen : List Slot, seen.length ≤ k ∧
      ∀ slot twin, rules.related slot s twin → slot ∉ seen → ∃ l, Runs p c twin e l := by
  induction c generalizing k with
  | halt pass =>
    obtain ⟨rfl, rfl⟩ := run
    exact ⟨[], Nat.le_refl _, fun _ _ _ _ => ⟨0, rfl, rfl⟩⟩
  | act a branch ih =>
    rcases run with ⟨reason, row, rfl⟩ | ⟨r, t, inc, rest, row, tail, rfl⟩
    · refine ⟨(rules.credit s a (.inr reason) k).toList, credit_length_le rules row, ?_⟩
      intro slot twin related unseen
      obtain ⟨l, matched⟩ := rules.terminal related row (fun h => unseen (Option.mem_toList.2 h))
      exact ⟨l, Or.inl ⟨reason, matched, rfl⟩⟩
    · obtain ⟨seen, len, replay⟩ := ih r tail
      refine ⟨(rules.credit s a (.inl ⟨r, t⟩) inc).toList ++ seen, ?_, ?_⟩
      · rw [List.length_append]
        exact Nat.add_le_add (credit_length_le rules row) len
      · intro slot twin related unseen
        obtain ⟨u, l, matched, next⟩ := rules.continuing related row
          (fun h => unseen (List.mem_append_left _ (Option.mem_toList.2 h)))
        obtain ⟨j, replayed⟩ := replay slot u next (fun h => unseen (List.mem_append_right _ h))
        exact ⟨l + j, Or.inr ⟨r, u, l, j, matched, replayed, rfl⟩⟩

/-- If each single-slot twin has no passing ending, every passing run from
the original state pays at least the number of slots. -/
theorem card_le_of_passing_run [Fintype Slot] [DecidableEq Slot] (rules : Rules p Slot)
    {d : Nat} {v : I.View} {c : Client I d v} (conv : I.Terminal → Bool)
    {s : I.State v} {e : Ending I.Terminal} {k : Nat} (run : Runs p c s e k)
    (accepted : e.Accepted conv) (twin : Slot → I.State v)
    (related : ∀ slot, rules.related slot s (twin slot))
    (blocked : ∀ slot, ¬ c.MayPass conv (twin slot)) :
    Fintype.card Slot ≤ k := by
  obtain ⟨seen, len, replay⟩ := replay_of_runs rules c run
  have all : seen.toFinset = Finset.univ := Finset.eq_univ_of_forall fun slot => by
    by_contra unseen
    obtain ⟨l, matched⟩ := replay slot (twin slot) (related slot) (fun h => unseen (List.mem_toFinset.2 h))
    exact blocked slot ⟨e, (ends_iff_exists_runs ..).2 ⟨l, matched⟩, accepted⟩
  rw [← Finset.card_univ, ← all]
  exact (List.toFinset_card_le seen).trans len

end Minerva.Transition.SingleSlotReplay

/-- info: 'Minerva.Transition.SingleSlotReplay.replay_of_runs' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.SingleSlotReplay.replay_of_runs

/-- info: 'Minerva.Transition.SingleSlotReplay.card_le_of_passing_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.SingleSlotReplay.card_le_of_passing_run
