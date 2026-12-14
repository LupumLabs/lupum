import Minerva.Process.Cubes.ChordalStep
import Minerva.Process.Cubes.ChordalCount
import Minerva.Process.Cubes.Transpose

/-! # Vector systems: with chordal pair graphs the top-filling axiom gives the count

`I2_of_chordal`: under the top-filling axiom (`CubeAxiom`) with every pair graph chordal
(`Chordal`), for any finite type of threads, the classes of runs to a target are counted by the
alternating sum over the legal cubes below it (`I2`). `J2_of_chordal`: the same at the source
(`J2`).

The proof assembles `ChordalStep` (a first step cancels, two first steps start a square, at every
shift), `ChordalCount` (these give `J2`) and `Transpose` (`J2` at every shift gives `I2`). -/

namespace Minerva.Process.Cubes

variable {Θ : Type*} [DecidableEq Θ]

/-- Top-filling axiom and chordal pair graphs: the recursion at the source. -/
theorem J2_of_chordal (S : VSys Θ) [Fintype Θ] (cube : CubeAxiom S) (ch : Chordal S) :
    J2 S :=
  J2_of_start_chordal S cube ch
    (fun x => leftCancel_of_chordal _ (cubeAxiom_shift S cube x) (chordal_shift S ch x))
    (fun x => startsSquare_of_chordal _ (cubeAxiom_shift S cube x) (chordal_shift S ch x))

/-- Top-filling axiom and chordal pair graphs: the recursion at the target. -/
theorem I2_of_chordal (S : VSys Θ) [Fintype Θ] (cube : CubeAxiom S) (ch : Chordal S) :
    I2 S :=
  I2_of_J2 S fun x => J2_of_chordal _ (cubeAxiom_shift S cube x) (chordal_shift S ch x)

end Minerva.Process.Cubes

/-- info: 'Minerva.Process.Cubes.J2_of_chordal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.J2_of_chordal

/-- info: 'Minerva.Process.Cubes.I2_of_chordal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.I2_of_chordal
