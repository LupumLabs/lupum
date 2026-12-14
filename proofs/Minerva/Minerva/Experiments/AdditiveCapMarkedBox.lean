import Minerva.Experiments.AdditiveCapCertificates
import Minerva.Process.Cubes.Defs

/-!
# Checked cap covers for three-axis marked boxes

Side lengths count positions, including zero. The exact-size mark vector is in native order,
with axis 0 least significant. A checked cover denotes the same vector system as these marks,
including the refusal of every out-of-box position.
-/

namespace Minerva.Experiments.AdditiveCapCertificates.MarkedBox

open Minerva.Process.Cubes (VSys Reached)

variable {nx ny nz : Nat}

/-- Mixed-radix offset for native marks, with x as axis 0. -/
def nativeOffset (p : Cell nx ny nz) : Nat := p.1.val + nx * (p.2.1.val + ny * p.2.2.val)

theorem nativeOffset_eq_strides (p : Cell nx ny nz) :
    nativeOffset p = p.1.val + p.2.1.val * nx + p.2.2.val * (nx * ny) := by
  simp only [nativeOffset, Nat.mul_add, Nat.add_assoc]
  ac_rfl

private theorem offsetStep {digit width place : Nat} (bound : digit < width) :
    digit + width * place < width * (place + 1) := by
  rw [Nat.mul_succ]
  omega

theorem nativeOffset_lt (p : Cell nx ny nz) : nativeOffset p < nx * ny * nz := by
  have hyz : p.2.1.val + ny * p.2.2.val < ny * nz :=
    (offsetStep p.2.1.isLt).trans_le (Nat.mul_le_mul_left ny p.2.2.isLt)
  simpa only [nativeOffset, Nat.mul_assoc] using
    (offsetStep p.1.isLt).trans_le (Nat.mul_le_mul_left nx hyz)

/-- Read the exact-size mark vector at the native offset for each cell. -/
def table (marks : Vector Bool (nx * ny * nz)) : Table nx ny nz :=
  fun p => marks[nativeOffset p]'(nativeOffset_lt p)

/-- Side lengths are one greater than the corresponding inclusive extents. -/
def InBox (nx ny nz : Nat) (x : Fin 3 → Nat) : Prop :=
  x 0 < nx ∧ x 1 < ny ∧ x 2 < nz

/-- An in-box vector is a cell in the original axis order. -/
def cell (x : Fin 3 → Nat) (h : InBox nx ny nz x) : Cell nx ny nz :=
  (⟨x 0, h.1⟩, ⟨x 1, h.2.1⟩, ⟨x 2, h.2.2⟩)

/-- Vector-system semantics of native marks, with outside positions refused. -/
def denote (marks : Vector Bool (nx * ny * nz)) : VSys (Fin 3) :=
  ⟨fun x => ∃ h : InBox nx ny nz x, table marks (cell x h) = true⟩

/-- Cap semantics with the same box guard as the dense marks. -/
def denoteCaps (caps : List (Cap nx ny nz)) : VSys (Fin 3) :=
  ⟨fun x => ∃ h : InBox nx ny nz x, ∀ cap ∈ caps, cap.Accepts (cell x h)⟩

theorem denote_legal_iff {marks : Vector Bool (nx * ny * nz)} {caps : List (Cap nx ny nz)}
    (checked : checkCover (table marks) caps = true) (x : Fin 3 → Nat) :
    (denote (nx := nx) (ny := ny) (nz := nz) marks).legal x ↔ (denoteCaps caps).legal x := by
  exact exists_congr fun h => ((checkCover_iff _ _).mp checked).2 (cell x h)

theorem denote_eq_caps_of_checkCover {marks : Vector Bool (nx * ny * nz)}
    {caps : List (Cap nx ny nz)} (checked : checkCover (table marks) caps = true) :
    denote (nx := nx) (ny := ny) (nz := nz) marks = denoteCaps caps := by
  apply congrArg VSys.mk
  exact funext fun x => propext (denote_legal_iff checked x)

theorem reached_iff_of_checkCover {marks : Vector Bool (nx * ny * nz)}
    {caps : List (Cap nx ny nz)} (checked : checkCover (table marks) caps = true)
    (x : Fin 3 → Nat) :
    Reached (denote (nx := nx) (ny := ny) (nz := nz) marks) x ↔ Reached (denoteCaps caps) x := by
  rw [denote_eq_caps_of_checkCover checked]

/-- info: 'Minerva.Experiments.AdditiveCapCertificates.MarkedBox.nativeOffset_eq_strides' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nativeOffset_eq_strides

/-- info: 'Minerva.Experiments.AdditiveCapCertificates.MarkedBox.nativeOffset_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms nativeOffset_lt

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.MarkedBox.denote_legal_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms denote_legal_iff

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.MarkedBox.denote_eq_caps_of_checkCover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms denote_eq_caps_of_checkCover

/--
info: 'Minerva.Experiments.AdditiveCapCertificates.MarkedBox.reached_iff_of_checkCover' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reached_iff_of_checkCover

end Minerva.Experiments.AdditiveCapCertificates.MarkedBox
