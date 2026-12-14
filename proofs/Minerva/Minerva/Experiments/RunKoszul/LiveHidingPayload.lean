import Minerva.Experiments.RunKoszul.LiveCutWorlds

/-!
# Payload indexed by the retained occurrence count

Visible appends preserve existing positions and pad new positions. A concrete
cut uses the size of the projected cut, including before and after a hidden move.
-/

namespace Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload

open CategoryTheory CutWorlds

universe u s

variable {State : Type s} {Event α : Type u} [DecidableEq Event]
  {automaton : Automaton State Event} {source : State}
  {total residual : RunClass automaton source} {hidden : Event}

/-- A tuple with one position for each retained occurrence. Existing positions
keep their values along visible appends, and new positions receive `padding`. -/
def retainedPayload (run : RunClass automaton source) (padding : α) : Worlds run ⥤ Type u where
  obj X := Fin X.val.card → α
  map {X Y} _ := ↾fun vector i =>
    if h : i.val < X.val.card then vector ⟨i.val, h⟩ else padding
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro vector
    funext i
    change (if h : i.val < X.val.card then vector ⟨i.val, h⟩ else padding) = vector i
    rw [dif_pos i.isLt]
  map_comp {X Y Z} f _ := by
    apply ConcreteCategory.hom_ext
    intro vector
    funext i
    change (if h : i.val < X.val.card then vector ⟨i.val, h⟩ else padding) =
      if h : i.val < Y.val.card then
        (if hx : i.val < X.val.card then vector ⟨i.val, hx⟩ else padding) else padding
    by_cases hx : i.val < X.val.card
    · have hy := hx.trans_le (Finset.card_le_card f.le)
      simp only [dif_pos hx, dif_pos hy]
    · simp only [dif_neg hx]
      split <;> rfl

theorem retainedPayload_map_existing (run : RunClass automaton source) (padding : α)
    {X Y : Worlds run} (f : X ⟶ Y) (v : (retainedPayload run padding).obj X)
    (i : Fin X.val.card) :
    (retainedPayload run padding).map f v
      (Fin.castLE (Finset.card_le_card f.le) i) = v i := by
  change (if h : i.val < X.val.card then v ⟨i.val, h⟩ else padding) = v i
  rw [dif_pos i.isLt]

variable [∀ state a b, Decidable (automaton.declared state a b)]
  (inverse : InverseCube automaton source) (distinct : Distinct total)
  (ending : Snoc residual hidden total)

theorem concrete_fiber (padding : α) (X : Worlds total) :
    (erasure inverse distinct ending ⋙ retainedPayload residual padding).obj X =
      (Fin (X.val.erase hidden).card → α) := rfl

/-- A hidden append preserves every entry of the retained tuple. -/
theorem hidden_payload_transport (padding : α) {X Y : Worlds total}
    (f : X ⟶ Y) (step : Append total hidden X.val Y.val)
    (v : (erasure inverse distinct ending ⋙ retainedPayload residual padding).obj X) :
    (erasure inverse distinct ending ⋙ retainedPayload residual padding).map f v =
      fun i => v (Fin.cast (congrArg (fun Z : Worlds residual => Z.val.card)
        (erasure_hidden_append inverse distinct ending step)).symm i) := by
  change (Fin ((erasure inverse distinct ending).obj X).val.card → α) at v
  funext i
  have inside : i.val < ((erasure inverse distinct ending).obj X).val.card :=
    (Fin.cast (congrArg (fun Z : Worlds residual => Z.val.card)
      (erasure_hidden_append inverse distinct ending step)).symm i).isLt
  change (if h : i.val < ((erasure inverse distinct ending).obj X).val.card then
    v ⟨i.val, h⟩ else padding) = _
  exact (dif_pos inside).trans (congrArg v (Fin.ext rfl))

end Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload.retainedPayload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload.retainedPayload

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload.retainedPayload_map_existing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload.retainedPayload_map_existing

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload.concrete_fiber' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload.concrete_fiber

/--
info: 'Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload.hidden_payload_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.RunKoszul.EndingCells.LiveHiding.Payload.hidden_payload_transport
