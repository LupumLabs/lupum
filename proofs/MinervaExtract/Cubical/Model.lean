import Cubical.Funs
import Minerva.Process.Cubes.Euler
import Minerva.Process.Cubes.Joins

/-! # The extracted cube kernel: what its inputs mean

A box with marks denotes a vector system: a vector is legal when it lies in the box and its
cell, in mixed radix order with axis 0 least significant, is marked. A mask denotes the set of
axes whose bit is set. The specifications of the kernel are stated with these definitions and
the vector systems of `Minerva.Process.Cubes`, which these modules import directly. -/

open Aeneas Aeneas.Std Result
open Minerva.Process.Cubes

namespace cubical

/-- The position vector held in an array. -/
def vert {K : Usize} (v : Array Usize K) : Fin K.val → ℕ := fun i => (v.val[i.val]!).val

/-- The number of vertices of the box. -/
def size {K : Usize} (extent : Array Usize K) : ℕ := ∏ i : Fin K.val, (vert extent i + 1)

/-- The cell of a vector: mixed radix, axis 0 least significant. -/
def pos {K : Usize} (extent : Array Usize K) (x : Fin K.val → ℕ) : ℕ :=
  ∑ i : Fin K.val, x i * ∏ j ∈ Finset.univ.filter (fun j : Fin K.val => j < i), (vert extent j + 1)

/-- The vector lies in the box. -/
def InBox {K : Usize} (extent : Array Usize K) (x : Fin K.val → ℕ) : Prop :=
  ∀ i, x i ≤ vert extent i

/-- The vector system of a marked box. -/
def denote {K : Usize} (extent : Array Usize K) (marks : Slice Bool) : VSys (Fin K.val) :=
  ⟨fun x => InBox extent x ∧ marks.val[pos extent x]! = true⟩

/-- The axes of a mask. -/
def axes (K : Usize) (a : U32) : Finset (Fin K.val) :=
  Finset.univ.filter fun i => a.val.testBit i.val

/-- Inputs the kernel accepts: at most sixteen axes, the box fits `usize`, one mark per vertex. -/
def Admitted {K : Usize} (extent : Array Usize K) (marks : Slice Bool) : Prop :=
  K.val ≤ 16 ∧ size extent ≤ Usize.max ∧ marks.val.length = size extent

end cubical
