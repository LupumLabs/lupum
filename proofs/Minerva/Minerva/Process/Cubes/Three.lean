import Minerva.Process.Cubes.Transpose

/-! # Vector systems: with three threads the top-filling axiom gives the count

`I2_of_cubeAxiom_three` (register Q513 (b)): with three threads and the top-filling axiom
(`CubeAxiom`), the classes of runs to a target are counted by the alternating sum over the legal
cubes below it (`I2`). `J2_of_cubeAxiom_three`: the same at the source (`J2`).

The proof assembles `FirstStep` (a first step cancels, two first steps start a square, at every
shift), `StartCount` (these give `J2`) and `Transpose` (`J2` at every shift gives `I2`).

Right cancellation fails here (by finite search, not proved here: fibers reach 4), so the proof
of `Count` does not apply. The class by class form of the count at the target (`I2Local`) is
`I2Local_of_cubeAxiom_three` in `Fine`, by inversion over classes. -/

namespace Minerva.Process.Cubes

/-- Three threads and the top-filling axiom: the recursion at the source. -/
theorem J2_of_cubeAxiom_three (S : VSys (Fin 3)) (h : CubeAxiom S) : J2 S :=
  J2_of_start_three S h
    (fun x => leftCancel_of_cubeAxiom_three _ (cubeAxiom_shift S h x))
    (fun x => startsSquare_of_cubeAxiom_three _ (cubeAxiom_shift S h x))

/-- Three threads and the top-filling axiom: the recursion at the target. -/
theorem I2_of_cubeAxiom_three (S : VSys (Fin 3)) (h : CubeAxiom S) : I2 S :=
  I2_of_J2 S fun x => J2_of_cubeAxiom_three _ (cubeAxiom_shift S h x)

end Minerva.Process.Cubes

/-- info: 'Minerva.Process.Cubes.J2_of_cubeAxiom_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.J2_of_cubeAxiom_three

/-- info: 'Minerva.Process.Cubes.I2_of_cubeAxiom_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.I2_of_cubeAxiom_three
