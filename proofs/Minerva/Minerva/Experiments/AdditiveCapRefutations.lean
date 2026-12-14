import Minerva.Experiments.AdditiveCapCertificates

/-!
# Two-color refutations by marginal trades

A split considers both colors for a previously unassigned refusal. A leaf
checks its trade against the original table and requires that every refused
entry already carries the declared color. Every total coloring therefore
selects a leaf whose verified trade it makes monochromatic. An optional
refused anchor fixes its color to false, using interchange of the two colors.
-/

namespace Minerva.Experiments.AdditiveCapCertificates

/-- A binary certificate with the checked marginal trade stored at its leaf. -/
inductive Refutation (nx ny nz : Nat) where
  | split (cell : Cell nx ny nz) (whenFalse whenTrue : Refutation nx ny nz)
  | close (trade : Trade nx ny nz) (color : Bool)

namespace Refutation

variable {nx ny nz : Nat}

private def checkFrom (table : Table nx ny nz) :
    Refutation nx ny nz → (Cell nx ny nz → Option Bool) → Bool
  | .split cell whenFalse whenTrue, assigned =>
    !table cell && (assigned cell).isNone &&
      checkFrom table whenFalse (Function.update assigned cell (some false)) &&
      checkFrom table whenTrue (Function.update assigned cell (some true))
  | .close trade color, assigned =>
    trade.check table && trade.refused.all (fun entry => assigned entry.cell == some color)

/-- Replay a refutation with no initial assignments. -/
def check (certificate : Refutation nx ny nz) (table : Table nx ny nz) : Bool :=
  checkFrom table certificate (fun _ => none)

/-- Replay from a refused anchor assigned false. The two color names are interchangeable. -/
def checkAnchored (certificate : Refutation nx ny nz) (table : Table nx ny nz)
    (anchor : Cell nx ny nz) : Bool :=
  !table anchor &&
    checkFrom table certificate (Function.update (fun _ => none) anchor (some false))

/-- Follow a total coloring through the submitted tree and return its cited leaf. -/
def leafAt (certificate : Refutation nx ny nz) (paint : Cell nx ny nz → Bool) :
    Trade nx ny nz × Bool :=
  match certificate with
  | .split cell whenFalse whenTrue =>
    if paint cell then whenTrue.leafAt paint else whenFalse.leafAt paint
  | .close trade color => (trade, color)

private def Respects (paint : Cell nx ny nz → Bool) (assigned : Cell nx ny nz → Option Bool) :
    Prop := ∀ p b, assigned p = some b → paint p = b

private theorem respects_update {paint : Cell nx ny nz → Bool}
    {assigned : Cell nx ny nz → Option Bool} (respects : Respects paint assigned)
    {cell : Cell nx ny nz} {color : Bool} (atCell : paint cell = color) :
    Respects paint (Function.update assigned cell (some color)) := by
  intro p b bound
  by_cases h : p = cell
  · subst p
    exact atCell.trans (Option.some.inj (by simpa only [Function.update_self] using bound))
  · exact respects p b (by simpa only [Function.update_of_ne h] using bound)

private theorem checkFrom_sound (certificate : Refutation nx ny nz) {table : Table nx ny nz}
    (paint : Cell nx ny nz → Bool) (assigned : Cell nx ny nz → Option Bool)
    (checked : checkFrom table certificate assigned = true)
    (respects : Respects paint assigned) :
    (certificate.leafAt paint).1.Valid table ∧
      ∀ entry ∈ (certificate.leafAt paint).1.refused, paint entry.cell = (certificate.leafAt paint).2 := by
  induction certificate generalizing assigned with
  | close trade color =>
    simp only [checkFrom, Bool.and_eq_true, List.all_eq_true, beq_iff_eq] at checked
    exact ⟨(Trade.check_iff trade table).mp checked.1,
      fun entry member => respects entry.cell color (checked.2 entry member)⟩
  | split cell whenFalse whenTrue ihFalse ihTrue =>
    simp only [checkFrom, Bool.and_eq_true, and_assoc] at checked
    obtain ⟨_, _, checkedFalse, checkedTrue⟩ := checked
    cases h : paint cell with
    | false => simpa [leafAt, h] using ihFalse _ checkedFalse (respects_update respects h)
    | true => simpa [leafAt, h] using ihTrue _ checkedTrue (respects_update respects h)

/-- Every coloring of a checked tree selects a valid trade and colors its whole refused side
as declared at that leaf. -/
theorem check_sound (certificate : Refutation nx ny nz) {table : Table nx ny nz}
    (checked : certificate.check table = true) (paint : Cell nx ny nz → Bool) :
    (certificate.leafAt paint).1.Valid table ∧
      ∀ entry ∈ (certificate.leafAt paint).1.refused, paint entry.cell = (certificate.leafAt paint).2 :=
  checkFrom_sound certificate paint _ checked (by intro p b h; cases h)

/-- Normalize the coloring so the anchor is false. The selected trade is monochromatic in the
original coloring, including when the anchor was true. -/
theorem checkAnchored_sound (certificate : Refutation nx ny nz) {table : Table nx ny nz}
    {anchor : Cell nx ny nz} (checked : certificate.checkAnchored table anchor = true)
    (paint : Cell nx ny nz → Bool) :
    let leaf := certificate.leafAt fun p => paint p != paint anchor
    leaf.1.Valid table ∧ ∀ entry ∈ leaf.1.refused, paint entry.cell = (leaf.2 != paint anchor) := by
  let normalized := fun p => paint p != paint anchor
  have atAnchor : normalized anchor = false := by simp [normalized]
  have respects : Respects normalized (Function.update (fun _ => none) anchor (some false)) :=
    respects_update (by intro p b h; cases h) atAnchor
  obtain ⟨valid, same⟩ := checkFrom_sound certificate normalized _
    ((Bool.and_eq_true ..).mp checked).2 respects
  refine ⟨valid, fun entry member => ?_⟩
  have h := same entry member
  change (paint entry.cell != paint anchor) = (certificate.leafAt normalized).2 at h
  change paint entry.cell = ((certificate.leafAt normalized).2 != paint anchor)
  rw [← h]
  cases paint entry.cell <;> cases paint anchor <;> rfl

private theorem three_le_of_hits {table : Table nx ny nz} {caps : List (Cap nx ny nz)}
    (hits : ∀ paint : Cell nx ny nz → Bool, ∃ (trade : Trade nx ny nz) (color : Bool),
      trade.Valid table ∧ ∀ entry ∈ trade.refused, paint entry.cell = color)
    (cover : Realizes table caps) : 3 ≤ caps.length := by
  by_contra small
  let paint := fun p => if h : table p = false then
    decide ((cover.refusalIndex ⟨p, h⟩).val = 0) else false
  obtain ⟨trade, _, valid, same⟩ := hits paint
  obtain ⟨first, member⟩ := List.exists_mem_of_ne_nil _ valid.refused.1
  let index := fun e (h : e ∈ trade.refused) =>
    cover.refusalIndex ⟨e.cell, valid.refusedLabel e h⟩
  apply cover.not_monochromatic valid (index first member)
  intro entry he
  have equalColors := (same entry he).trans (same first member).symm
  simp only [paint, valid.refusedLabel entry he, valid.refusedLabel first member, dif_pos,
    decide_eq_decide] at equalColors
  change ((index entry he).val = 0 ↔ (index first member).val = 0) at equalColors
  apply Fin.ext
  change (index entry he).val = (index first member).val
  have leftBound := (index entry he).isLt
  have rightBound := (index first member).isLt
  omega

/-- A checked two-color refutation forces every exact cap cover to contain at least three caps. -/
theorem three_le_cover_length_of_check (certificate : Refutation nx ny nz) {table : Table nx ny nz}
    {caps : List (Cap nx ny nz)} (checked : certificate.check table = true)
    (cover : Realizes table caps) : 3 ≤ caps.length := by
  apply three_le_of_hits _ cover
  intro paint
  exact ⟨(certificate.leafAt paint).1, (certificate.leafAt paint).2,
    certificate.check_sound checked paint⟩

/-- The anchored checker gives the same lower bound after covering both choices of anchor color. -/
theorem three_le_cover_length_of_checkAnchored (certificate : Refutation nx ny nz)
    {table : Table nx ny nz} {anchor : Cell nx ny nz} {caps : List (Cap nx ny nz)}
    (checked : certificate.checkAnchored table anchor = true) (cover : Realizes table caps) :
    3 ≤ caps.length := by
  apply three_le_of_hits _ cover
  intro paint
  let leaf := certificate.leafAt fun p => paint p != paint anchor
  exact ⟨leaf.1, leaf.2 != paint anchor, certificate.checkAnchored_sound checked paint⟩

/-- info: 'Minerva.Experiments.AdditiveCapCertificates.Refutation' does not depend on any axioms -/
#guard_msgs in
#print axioms Refutation

/-- info: 'Minerva.Experiments.AdditiveCapCertificates.Refutation.check' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms check

/-- info: 'Minerva.Experiments.AdditiveCapCertificates.Refutation.checkAnchored' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms checkAnchored

/-- info: 'Minerva.Experiments.AdditiveCapCertificates.Refutation.leafAt' does not depend on any axioms -/
#guard_msgs in
#print axioms leafAt

/-- info: 'Minerva.Experiments.AdditiveCapCertificates.Refutation.check_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms check_sound

/-- info: 'Minerva.Experiments.AdditiveCapCertificates.Refutation.checkAnchored_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms checkAnchored_sound

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Refutation.three_le_cover_length_of_check' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms three_le_cover_length_of_check

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.Refutation.three_le_cover_length_of_checkAnchored' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms three_le_cover_length_of_checkAnchored

end Refutation

end Minerva.Experiments.AdditiveCapCertificates
