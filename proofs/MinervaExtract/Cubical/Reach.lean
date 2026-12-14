import Cubical.ReachDead
import Cubical.ReachWitness

/-! # Reachability, deadlock and witness runs in the extracted kernel

The reach group: one `@[step]` triple per generated function of `table.reach`
(`Cubical.ReachBack`, `Cubical.ReachTable`, `Cubical.ReachDead`, `Cubical.ReachWitness`; pure
lemmas in `Cubical.ReachWitnessPure`), the statements against the denoted system, and
`reach_never_panics`. Import this file. Names are in namespace `cubical`.

* The reach table marks exactly the reached vectors of the box (`reach_table_sound`); admitted
  inputs with a buffer of `size` cells are answered (`reach_table_ok`), and a refusal leaves the
  buffer as it was (`reach_table_err`).
* `dead` decides `Dead` (`dead_spec`). `deadlock` answers `none` only if every reached dead
  vector is the top (`deadlock_none`), and otherwise the least reached dead vertex other than the
  top (`deadlock_some`); its scratch buffer holds the reach table (`deadlock_scratch`).
* Whatever the guide, a run returned by `witness` is a run of the denoted system to the vertex of
  the given index (`witness_sound`); with the reach table as guide, a run is returned exactly for
  reached vertices (`witness_complete`).
* `reach_never_panics`: `reach_table`, `dead`, `deadlock` and `witness` return `ok` on every
  input, from `reach_table_total`, `dead_total`, `deadlock_total` and `witness_total`. -/

open Aeneas Aeneas.Std Result

namespace cubical

/-- The four public functions of the reach module neither fail nor diverge, on any input. -/
theorem reach_never_panics :
    (∀ (K : Usize) (extent : Array Usize K) (marks : Slice Bool) (out : Slice Bool),
      ∃ r, table.reach.reach_table extent marks out = ok r) ∧
    (∀ (K : Usize) (extent : Array Usize K) (marks : Slice Bool) (v : Array Usize K),
      ∃ r, table.reach.dead extent marks v = ok r) ∧
    (∀ (K : Usize) (extent : Array Usize K) (marks scratch : Slice Bool),
      ∃ r, table.reach.deadlock extent marks scratch = ok r) ∧
    (∀ (K : Usize) (extent : Array Usize K) (marks guide : Slice Bool) (c : Usize)
      (run : Slice U8), ∃ r, table.reach.witness extent marks guide c run = ok r) :=
  ⟨fun _ => reach_table_total, fun _ => dead_total, fun _ => deadlock_total,
    fun _ => witness_total⟩

end cubical

/-- info: 'cubical.reach_never_panics' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms cubical.reach_never_panics
