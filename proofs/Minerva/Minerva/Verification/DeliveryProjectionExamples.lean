import Minerva.Verification.DeliveryProjection
import Minerva.Verification.DotFunCausalMergeExamples

open Aeneas Aeneas.Std Result minerva

noncomputable section

namespace Minerva.Verification.DeliveryProjection.Controls

open DotFunCausalMerge DotFunCausalMergeExamples EffectTransport

local instance : LinearOrder Dot := dotOrder

private def old : Frame Std.U8 := (first, removed)
private def later : Frame Std.U8 :=
  (first, ⟨⟨[(1#u32, ⟨2#u64, ⟨[]⟩⟩)]⟩⟩)

private theorem old_valid : Valid old := by
  refine ⟨first_canonical, ?_, ?_⟩
  · simp [old, removed, Station.WholeCanonical, Station.RowsOrdered,
      Station.Canonical, Station.Ordered]
    exact ⟨1, (Station.counter_mem_denote 1#u64 _ (by decide)).mpr (Or.inl (by decide))⟩
  · intro d live
    by_cases h : d = one
    · subst d; rfl
    · simp [old, first, DotFunCausalMergeEntries.read, h] at live

private theorem later_valid : Valid later := by
  refine ⟨first_canonical, ?_, ?_⟩
  · simp [later, Station.WholeCanonical, Station.RowsOrdered,
      Station.Canonical, Station.Ordered]
    exact ⟨1, (Station.counter_mem_denote 1#u64 _ (by decide)).mpr (Or.inl (by decide))⟩
  · intro d live
    by_cases h : d = one
    · subst d; rfl
    · simp [later, first, DotFunCausalMergeEntries.read, h] at live

/-- One unrelated tombstone changes the flag of every surviving value. -/
private def contextual : Migration := fun s => project (fun _ _ => contextRead s.2 two) s

private theorem shape : PreservesShape contextual := by
  intro s valid
  refine ⟨project_valid _ valid, rfl, fun d => ?_⟩
  simp only [lookup, contextual, project_read, Option.isSome_map]

/-- The two frames have identical live entries. Either order of byte
delivery has the same result. At least one order violates the projection law. -/
theorem hidden_tombstone_breaks_transport :
    PreservesShape contextual ∧ old.1 = later.1 ∧
    lookup (contextual old) one = some false ∧ lookup (contextual later) one = some true ∧
    ¬ (PreservesMerge contextual old later ∧ PreservesMerge contextual later old) := by
  refine ⟨shape, rfl, rfl, rfl, ?_⟩
  rintro ⟨forward, reverse⟩
  have same := shared_value shape old_valid later_valid forward reverse
    (fun _ _ _ l r => Option.some.inj (l.symm.trans r)) one rfl rfl
  exact Bool.false_ne_true (Option.some.inj same)

theorem singleton_tests_detect_hidden_tombstone : ¬ SingletonTests contextual := by
  intro tests
  have all := (complete_tests _ shape).mpr tests
  exact hidden_tombstone_breaks_transport.2.2.2.2
    ⟨all _ _ old_valid later_valid, all _ _ later_valid old_valid⟩

end Minerva.Verification.DeliveryProjection.Controls

/-- info: 'Minerva.Verification.DeliveryProjection.Controls.hidden_tombstone_breaks_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DeliveryProjection.Controls.hidden_tombstone_breaks_transport

/-- info: 'Minerva.Verification.DeliveryProjection.Controls.singleton_tests_detect_hidden_tombstone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DeliveryProjection.Controls.singleton_tests_detect_hidden_tombstone
