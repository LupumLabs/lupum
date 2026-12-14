import Intuit.Model
import Intuit.Reachability.Construction

/-!
# Generated interpretation of recorded rows

The returned valuation and exact accessibility share one immutable presentation.
Row exhaustion still requires separate external provenance.
-/

namespace Intuit.Presentation

open Aeneas Aeneas.Std Result
open intuit

abbrev rawModel (P : presentation.Presentation) : model.Model :=
  ⟨P.reachability.frame, P.atoms, P.values⟩

structure Valid (P : presentation.Presentation) : Prop where
  rows : Intuit.Rows.Valid P.reachability.rows
  built : Reachability.Construction.Built P.reachability.rows rows
    P.reachability.frame.access P.reachability
  model : Intuit.Model.Valid (rawModel P)

def semantic {P : presentation.Presentation} (valid : Valid P) :
    MinervaOrder.Intuitionistic.Finite.Presentation
      (Intuit.Frame.semantic P.reachability.frame valid.model.1) :=
  valid.built.presentation

theorem semantic_mem_iff {P : presentation.Presentation} (valid : Valid P)
    (world target : Fin P.reachability.frame.worlds.val) :
    some target ∈ ((semantic valid).rows world).slots ↔
      ∃ (slot : ℕ) (raw : Std.Usize),
        (Intuit.Rows.boundary P.reachability.rows world.val).val ≤ slot ∧
        slot < (Intuit.Rows.header P.reachability.rows world.val).«end».val ∧
        P.reachability.rows.entries.val.getD slot none = some raw ∧ raw.val = target.val := by
  rcases P with ⟨⟨R, ⟨worlds, access⟩⟩, atoms, values⟩
  have same := valid.built.worlds
  change worlds = Slice.len R.prefixes at same
  subst worlds
  exact Intuit.Rows.semantic_mem_iff R valid.rows world target

theorem semantic_closed {P : presentation.Presentation} (valid : Valid P)
    (world : Fin P.reachability.frame.worlds.val) :
    ((semantic valid).rows world).closed =
      (Intuit.Rows.header P.reachability.rows world.val).exhausted := by
  rcases P with ⟨⟨R, ⟨worlds, access⟩⟩, atoms, values⟩
  have same := valid.built.worlds
  change worlds = Slice.len R.prefixes at same
  subst worlds
  rfl

theorem built_self {R : rows.Rows} {valid : Intuit.Rows.Valid R} {storage : Slice Bool}
    {closure : reachability.Reachability}
    (built : Reachability.Construction.Built R valid storage closure) :
    ∃ rows : Intuit.Rows.Valid closure.rows,
      Reachability.Construction.Built closure.rows rows closure.frame.access closure := by
  rcases closure with ⟨recorded, frame⟩
  have same := built.rows
  change recorded = R at same
  subst recorded
  refine ⟨valid, ⟨rfl, built.worlds, built.shape, ?_, built.content⟩⟩
  simp [built.shape]

theorem construct (closure : reachability.Reachability)
    (rows : Intuit.Rows.Valid closure.rows)
    (built : Reachability.Construction.Built closure.rows rows closure.frame.access closure)
    (atoms : Std.Usize) (values : Slice Bool) (limits : error.Limits) :
    ∃ result, presentation.Reachability.with_valuation closure atoms values limits = ok result ∧
      match result with
      | .Err _ => ¬Intuit.Model.Ready closure.frame atoms values limits
      | .Ok P => P = ⟨closure, atoms, values⟩ ∧ Valid P ∧
          Intuit.Model.Ready closure.frame atoms values limits := by
  obtain ⟨result, run, outcome⟩ := Intuit.Model.construct closure.frame built.frame_valid atoms values limits
  rw [presentation.Reachability.with_valuation, reachability.Reachability.impl.frame]
  simp only [bind_tc_ok, run]
  cases result with
  | Err e =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
      core.convert.FromSame.from]
    exact ⟨_, rfl, outcome⟩
  | Ok M =>
    obtain ⟨rfl, ready⟩ := outcome
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok,
      model.Model.impl.atoms, model.Model.valuation]
    exact ⟨_, rfl, rfl, ⟨rows, built, ready.2.2.2.2.1⟩, ready⟩

theorem accepts_iff (closure : reachability.Reachability)
    (rows : Intuit.Rows.Valid closure.rows)
    (built : Reachability.Construction.Built closure.rows rows closure.frame.access closure)
    (atoms : Std.Usize) (values : Slice Bool) (limits : error.Limits) (P : presentation.Presentation) :
    presentation.Reachability.with_valuation closure atoms values limits = ok (.Ok P) ↔
      P = ⟨closure, atoms, values⟩ ∧ Intuit.Model.Ready closure.frame atoms values limits := by
  obtain ⟨result, run, outcome⟩ := construct closure rows built atoms values limits
  rw [run]
  cases result with
  | Err e =>
    constructor
    · intro impossible; cases impossible
    · intro accepted; exact False.elim (outcome accepted.2)
  | Ok current =>
    constructor
    · intro equal
      have same := core.result.Result.Ok.inj (Result.ok.inj equal)
      subst current
      exact ⟨outcome.1, outcome.2.2⟩
    · rintro ⟨rfl, _⟩
      rw [outcome.1]

end Intuit.Presentation

/-- info: 'Intuit.Presentation.built_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Presentation.built_self
/-- info: 'Intuit.Presentation.construct' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Presentation.construct
/-- info: 'Intuit.Presentation.accepts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Presentation.accepts_iff

/-- info: 'Intuit.Presentation.rawModel' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Intuit.Presentation.rawModel

/-- info: 'Intuit.Presentation.Valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Presentation.Valid

/-- info: 'Intuit.Presentation.semantic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Presentation.semantic

/-- info: 'Intuit.Presentation.semantic_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Presentation.semantic_mem_iff

/-- info: 'Intuit.Presentation.semantic_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Intuit.Presentation.semantic_closed
