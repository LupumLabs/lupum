import Minerva.Experiments.AdditiveCapCertificateExamples
import Minerva.Experiments.AdditiveCapMarkedBox

/-! The same checked cover separates native and packet-order marks. -/

namespace Minerva.Experiments.AdditiveCapCertificates.MarkedBox

open Examples (table27 caps27)

/-- Enumerate the independently labelled control in native order. -/
private def nativeMarks27 : Vector Bool (3 * 3 * 3) := Vector.ofFn fun i =>
  table27 (Fin.ofNat 3 i.val, Fin.ofNat 3 (i.val / 3), Fin.ofNat 3 (i.val / 9))

/-- The packet lists z fastest, so interpreting its fields as native marks swaps x and z. -/
private def packetMarks27 : Vector Bool (3 * 3 * 3) := Vector.ofFn fun i =>
  table27 (Fin.ofNat 3 (i.val / 9), Fin.ofNat 3 (i.val / 3), Fin.ofNat 3 i.val)

theorem native27_checked :
    checkCover (table (nx := 3) (ny := 3) (nz := 3) nativeMarks27) caps27 = true := by decide

theorem packet27_rejected :
    checkCover (table (nx := 3) (ny := 3) (nz := 3) packetMarks27) caps27 = false := by decide

theorem transpose27_counterexample :
    let p : Cell 3 3 3 := (0, 1, 2)
    let q : Cell 3 3 3 := (2, 1, 0)
    nativeOffset p = 21 ∧ nativeOffset q = 5 ∧
      table nativeMarks27 p = true ∧ table nativeMarks27 q = false ∧
      table packetMarks27 p = false ∧ table packetMarks27 q = true := by decide

/-- info: 'Minerva.Experiments.AdditiveCapCertificates.MarkedBox.native27_checked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms native27_checked

/-- info: 'Minerva.Experiments.AdditiveCapCertificates.MarkedBox.packet27_rejected' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms packet27_rejected

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.MarkedBox.transpose27_counterexample' depends on axioms: [propext,
 Quot.sound]
-/
#guard_msgs in
#print axioms transpose27_counterexample

end Minerva.Experiments.AdditiveCapCertificates.MarkedBox
