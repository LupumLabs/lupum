import Minerva.Process.Cubes.Start

/-! # Vector systems: with three threads a first step cancels and starts a square

Under the top-filling axiom (`CubeAxiom`) with three threads: `leftCancel_of_cubeAxiom_three`, a
first step cancels (`LeftCancel`); `startsSquare_of_cubeAxiom_three`, two first steps of a class
over a legal `e a + e b` start a square of it (`StartsSquare`). Any number of threads:
`cubeAxiom_shift`, the axiom is seen from every vector.

A flip of `d :: x` either exchanges the first two steps or is a flip of `x` seen from `e d`
(`flip_cons_cases`). A flip path from the run `a :: u` is read by its first letters, in phases.
`Phases S a u d x` is the normal form of a path from `a :: u` to `d :: x`:

* one phase: `d = a` and `u`, `x` are joined seen from `e a`;
* two phases over a square: `u` is joined to `d :: y` seen from `e a`, and `x` to `a :: y` seen
  from `e d`;
* three phases `a, b, d`, all different, with `e a + e d` illegal.

Each further flip keeps the normal form (`phases_of_flips`), by induction on the length: a path
`a, b, a` shortens to `a` by cancellation seen from `e b`, and a path `a, b, c` with `e a + e c`
legal shortens to `a, c` by a square seen from `e b`, once the axiom at the origin makes
`e a + e b + e c` legal. With three letters, a third phase after `a, b, d` returns to `b` (a
shortening) or to `a` (over the illegal `e a + e d`, impossible). At a target with first letter
`a` only one phase is left (cancellation); at a target with first letter `b` over a legal
`e a + e b` two phases are left (the square). -/

namespace Minerva.Process.Cubes

open Relation

variable {Θ : Type*} [DecidableEq Θ]

/-! ## The top-filling axiom seen from a vector -/

/-- The top-filling axiom is seen from every vector. -/
theorem cubeAxiom_shift (S : VSys Θ) (h : CubeAxiom S) (x : Θ → ℕ) :
    CubeAxiom (S.shift x) := by
  intro y i j k hij hjk hik h1 h2 h3
  show S.legal (x + up y {i, j, k})
  rw [← up_add]
  exact h _ i j k hij hjk hik (by rw [up_add]; exact h1) (by rw [up_add]; exact h2)
    (by rw [up_add]; exact h3)

variable {S : VSys Θ}

/-- `1_A` is the vector of a duplicate-free word over `A`. -/
theorem up_zero_eq_vec {l : List Θ} {A : Finset Θ} (hl : l.Nodup) (hA : l.toFinset = A) :
    up 0 A = vec l := by
  have := up_eq_vec (u := ([] : List Θ)) hl hA
  rwa [vec_nil, List.nil_append] at this

/-- The axiom at the origin: three legal squares give the legal cube. -/
theorem legal_triple (h : CubeAxiom S) {a b c : Θ} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h1 : S.legal (vec [a, b])) (h2 : S.legal (vec [a, c])) (h3 : S.legal (vec [b, c])) :
    S.legal (vec [a, b, c]) := by
  rw [← up_zero_eq_vec (A := {a, b, c}) (by simp [hab, hbc, hac]) (by simp)]
  refine h 0 a b c hab hbc hac ?_ ?_ ?_
  · rwa [up_zero_eq_vec (l := [a, b]) (by simp [hab]) (by simp)]
  · rwa [up_zero_eq_vec (l := [a, c]) (by simp [hac]) (by simp)]
  · rwa [up_zero_eq_vec (l := [b, c]) (by simp [hbc]) (by simp)]

/-! ## Words seen from a first step -/

/-- Seen from `e a` then `e b` is seen from `e b` then `e a`. -/
theorem shift_comm (a b : Θ) :
    (S.shift (vec [a])).shift (vec [b]) = (S.shift (vec [b])).shift (vec [a]) := by
  rw [shift_shift, shift_shift, add_comm]

/-- A second step seen from the first. -/
theorem shift_legal_pair {a b : Θ} :
    (S.shift (vec [a])).legal (vec [b]) ↔ S.legal (vec [a, b]) := by
  rw [vec_cons a [b]]
  rfl

/-- The vector of a run of two steps after a first one, seen from it. -/
theorem shift_legal_triple {a b c : Θ} :
    (S.shift (vec [a])).legal (vec [b, c]) ↔ S.legal (vec [a, b, c]) := by
  rw [vec_cons a [b, c]]
  rfl

/-- A flip of `a :: x` exchanges the first two steps, or is a flip of `x` seen from `e a`. -/
theorem flip_cons_cases {a : Θ} {x w : List Θ} (hf : Flip S (a :: x) w) :
    (∃ b y, x = b :: y ∧ w = b :: a :: y ∧ a ≠ b ∧ IsRun S (a :: b :: y) ∧
      IsRun S (b :: a :: y)) ∨
    ∃ x', w = a :: x' ∧ Flip (S.shift (vec [a])) x x' := by
  generalize hr : a :: x = r at hf
  cases hf with
  | mk p t i j hij h1 h2 =>
    cases p with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      exact Or.inl ⟨j, t, rfl, rfl, hij, h1, h2⟩
    | cons c p =>
      simp only [List.cons_append, List.cons.injEq] at hr
      obtain ⟨rfl, rfl⟩ := hr
      refine Or.inr ⟨p ++ j :: i :: t, rfl, Flip.mk p t i j hij ?_ ?_⟩
      · exact isRun_shift_of_cons (by simpa using h1)
      · exact isRun_shift_of_cons (by simpa using h2)

/-- A path of flips either stays put or starts from a run. -/
theorem flips_eq_or_isRun {r w : List Θ} (h : Flips S r w) : r = w ∨ IsRun S r := by
  rcases ReflTransGen.cases_head h with e | ⟨c, hc, -⟩
  · exact Or.inl e
  · exact Or.inr (flip_isRun_left hc)

/-! ## Three threads: the normal form of a path by first letters -/

/-- The phases of a flip path from `a :: u` to `d :: x`, in normal form: one phase; two phases
over a square; three phases `a, b, d` over an illegal `e a + e d`. -/
def Phases (S : VSys (Fin 3)) (a : Fin 3) (u : List (Fin 3)) (d : Fin 3) (x : List (Fin 3)) :
    Prop :=
  (d = a ∧ Flips (S.shift (vec [a])) u x) ∨
  (d ≠ a ∧ ∃ y, Flips (S.shift (vec [a])) u (d :: y) ∧ Flips (S.shift (vec [d])) x (a :: y)) ∨
  (d ≠ a ∧ ¬ S.legal (vec [a, d]) ∧ ∃ b y₁ y₂, b ≠ a ∧ b ≠ d ∧
    Flips (S.shift (vec [a])) u (b :: y₁) ∧ Flips (S.shift (vec [b])) (a :: y₁) (d :: y₂) ∧
    Flips (S.shift (vec [d])) x (b :: y₂))

/-- With three letters, a letter other than `d` is `a` or `b`. -/
theorem fin3_third : ∀ a b d e : Fin 3, b ≠ a → b ≠ d → d ≠ a → e ≠ d → e = a ∨ e = b := by
  decide

/-- At a target with first letter `a`, one phase: the first step cancels. -/
theorem cancel_of_phases {S : VSys (Fin 3)} {a : Fin 3} {u v : List (Fin 3)}
    (H : IsRun S (a :: u) → ∀ w, Flips S (a :: u) w → ∃ d x, w = d :: x ∧ Phases S a u d x)
    (hf : Flips S (a :: u) (a :: v)) : Flips (S.shift (vec [a])) u v := by
  rcases flips_eq_or_isRun hf with e | hr
  · obtain rfl := (List.cons.inj e).2
    exact ReflTransGen.refl
  · obtain ⟨d, x, e, hP⟩ := H hr _ hf
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    rcases hP with ⟨-, h⟩ | ⟨hne, -⟩ | ⟨hne, -⟩
    · exact h
    · exact absurd rfl hne
    · exact absurd rfl hne

/-- At a target with first letter `b` over a legal `e a + e b`, two phases: a square. -/
theorem square_of_phases {S : VSys (Fin 3)} {a b : Fin 3} {u v : List (Fin 3)}
    (H : IsRun S (a :: u) → ∀ w, Flips S (a :: u) w → ∃ d x, w = d :: x ∧ Phases S a u d x)
    (hab : a ≠ b) (hf : Flips S (a :: u) (b :: v)) (hl : S.legal (vec [a, b])) :
    ∃ y, Flips (S.shift (vec [a])) u (b :: y) ∧ Flips (S.shift (vec [b])) v (a :: y) := by
  rcases flips_eq_or_isRun hf with e | hr
  · exact absurd (List.cons.inj e).1 hab
  · obtain ⟨d, x, e, hP⟩ := H hr _ hf
    obtain ⟨rfl, rfl⟩ := List.cons.inj e
    rcases hP with ⟨e', -⟩ | ⟨-, h⟩ | ⟨-, hl', -⟩
    · exact absurd e'.symm hab
    · exact h
    · exact absurd hl hl'

/-- Three threads, the axiom: every run of the class of the run `a :: u` is some `d :: x`, and the
phases of the path are in normal form. -/
theorem phases_of_flips (n : ℕ) : ∀ (S : VSys (Fin 3)), CubeAxiom S → ∀ (a : Fin 3)
    (u : List (Fin 3)), u.length = n → IsRun S (a :: u) → ∀ w, Flips S (a :: u) w →
      ∃ d x, w = d :: x ∧ Phases S a u d x := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro S hS a u hn hu w hw
  -- the two consequences at shorter lengths, in every system with the axiom
  have IHc : ∀ (T : VSys (Fin 3)), CubeAxiom T → ∀ (c : Fin 3) (z y : List (Fin 3)),
      z.length < n → Flips T (c :: z) (c :: y) → Flips (T.shift (vec [c])) z y :=
    fun T hT c z y hz hf => cancel_of_phases (ih z.length hz T hT c z rfl) hf
  have IHs : ∀ (T : VSys (Fin 3)), CubeAxiom T → ∀ (c e : Fin 3) (z y : List (Fin 3)),
      z.length < n → c ≠ e → Flips T (c :: z) (e :: y) → T.legal (vec [c, e]) →
        ∃ y', Flips (T.shift (vec [c])) z (e :: y') ∧ Flips (T.shift (vec [e])) y (c :: y') :=
    fun T hT c e z y hz hce hf hl => square_of_phases (ih z.length hz T hT c z rfl) hce hf hl
  induction hw with
  | refl => exact ⟨a, u, rfl, Or.inl ⟨rfl, ReflTransGen.refl⟩⟩
  | @tail w w' hpath hflip ihp =>
    obtain ⟨d, x, rfl, hP⟩ := ihp
    rcases flip_cons_cases hflip with ⟨e, z, rfl, rfl, hde, h1, h2⟩ | ⟨x', rfl, hfx⟩
    · -- the first two steps are exchanged: `d :: e :: z` to `e :: d :: z`
      have hz : z.length < n := by
        have := (perm_of_vec (flips_vec hpath)).length_eq
        simp only [List.length_cons] at this
        omega
      have hSd := cubeAxiom_shift S hS (vec [d])
      have hde' : S.legal (vec [d, e]) := isRun_legal (isRun_of_prefix h1 (by simp))
      have hed' : S.legal (vec [e, d]) := isRun_legal (isRun_of_prefix h2 (by simp))
      have hez : IsRun (S.shift (vec [d])) (e :: z) := isRun_shift_of_cons h1
      have hdz : IsRun (S.shift (vec [e])) (d :: z) := isRun_shift_of_cons h2
      refine ⟨e, d :: z, rfl, ?_⟩
      rcases hP with ⟨rfl, hux⟩ | ⟨hda, y, hy1, hy2⟩ |
        ⟨hda, hadl, b, y₁, y₂, hba, hbd, hy1, hy2, hy3⟩
      · -- one phase becomes two
        exact Or.inr (Or.inl ⟨Ne.symm hde, z, hux, ReflTransGen.refl⟩)
      · have hdy : IsRun (S.shift (vec [a])) (d :: y) :=
          flips_isRun (isRun_shift_of_cons hu) hy1
        have hda1 : IsRun (S.shift (vec [a])) [d] := isRun_of_prefix hdy (by simp)
        by_cases hea : e = a
        · -- phases `a, d, a` shorten to `a`
          subst hea
          refine Or.inl ⟨rfl, ?_⟩
          have hc := IHc _ hSd e z y hz hy2
          rw [shift_comm] at hc
          exact hy1.trans (flips_symm (flips_append_left (z := [d]) hda1 hc))
        · by_cases hae : S.legal (vec [a, e])
          · -- phases `a, d, e` shorten to `a, e` over the cube at the origin
            have hea' : S.legal (vec [e, a]) :=
              legal_of_vec_eq hae (vec_perm (List.Perm.swap e a []))
            have hda' : S.legal (vec [d, a]) := by
              have hay : IsRun (S.shift (vec [d])) (a :: y) := flips_isRun hez hy2
              exact shift_legal_pair.mp (isRun_legal (isRun_of_prefix hay (by simp)))
            have hdea : S.legal (vec [d, e, a]) := legal_triple hS hde hea hda hde' hda' hea'
            obtain ⟨y', hz1, hz2⟩ := IHs _ hSd e a z y hz hea hy2 (shift_legal_triple.mpr hdea)
            refine Or.inr (Or.inl ⟨hea, d :: y', ?_, ?_⟩)
            · rw [shift_comm] at hz2
              have l1 := flips_append_left (z := [d]) hda1 hz2
              have r1 : IsRun (S.shift (vec [a])) (d :: e :: y') := flips_isRun hdy l1
              have r2 : IsRun (S.shift (vec [a])) (e :: d :: y') :=
                isRun_swap (u := []) r1 (shift_legal_pair.mpr hae)
              exact hy1.trans (l1.tail (Flip.mk [] y' d e hde r1 r2))
            · rw [shift_comm] at hz1
              have hed1 : IsRun (S.shift (vec [e])) [d] := isRun_of_prefix hdz (by simp)
              have l1 := flips_append_left (z := [d]) hed1 hz1
              have r1 : IsRun (S.shift (vec [e])) (d :: a :: y') := flips_isRun hdz l1
              have r2 : IsRun (S.shift (vec [e])) (a :: d :: y') :=
                isRun_swap (u := []) r1 (shift_legal_pair.mpr hea')
              exact l1.tail (Flip.mk [] y' d a hda r1 r2)
          · -- phases `a, d, e` over an illegal `vec [a, e]`
            exact Or.inr (Or.inr ⟨hea, hae, d, y, z, hda, hde, hy1, flips_symm hy2,
              ReflTransGen.refl⟩)
      · rcases fin3_third a b d e hba hbd hda (Ne.symm hde) with rfl | rfl
        · -- back to `a` over the illegal `e a + e d`: impossible
          exact absurd (isRun_legal (isRun_of_prefix h2 (by simp))) hadl
        · -- phases `a, b, d, b` shorten to `a, b`
          have hc := IHc _ hSd e z y₂ hz hy3
          rw [shift_comm] at hc
          have hed1 : IsRun (S.shift (vec [e])) [d] := isRun_of_prefix hdz (by simp)
          exact Or.inr (Or.inl ⟨hba, y₁, hy1,
            (flips_append_left (z := [d]) hed1 hc).trans (flips_symm hy2)⟩)
    · -- a flip seen from the first step
      refine ⟨d, x', rfl, ?_⟩
      rcases hP with ⟨rfl, hux⟩ | ⟨hda, y, hy1, hy2⟩ |
        ⟨hda, hadl, b, y₁, y₂, hba, hbd, hy1, hy2, hy3⟩
      · exact Or.inl ⟨rfl, hux.tail hfx⟩
      · exact Or.inr (Or.inl ⟨hda, y, hy1, ReflTransGen.head (flip_symm hfx) hy2⟩)
      · exact Or.inr (Or.inr ⟨hda, hadl, b, y₁, y₂, hba, hbd, hy1, hy2,
          ReflTransGen.head (flip_symm hfx) hy3⟩)

/-! ## The two first-step statements -/

/-- Three threads and the top-filling axiom: a first step cancels. -/
theorem leftCancel_of_cubeAxiom_three (S : VSys (Fin 3)) (h : CubeAxiom S) :
    LeftCancel S :=
  fun a u _ hf => cancel_of_phases (phases_of_flips u.length S h a u rfl) hf

/-- Three threads and the top-filling axiom: two first steps over a legal vertex start a square. -/
theorem startsSquare_of_cubeAxiom_three (S : VSys (Fin 3)) (h : CubeAxiom S) :
    StartsSquare S :=
  fun a _ u _ hab hf hl => square_of_phases (phases_of_flips u.length S h a u rfl) hab hf hl

end Minerva.Process.Cubes

/-- info: 'Minerva.Process.Cubes.cubeAxiom_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.cubeAxiom_shift

/-- info: 'Minerva.Process.Cubes.up_zero_eq_vec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.up_zero_eq_vec

/-- info: 'Minerva.Process.Cubes.legal_triple' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.legal_triple

/-- info: 'Minerva.Process.Cubes.shift_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.shift_comm

/-- info: 'Minerva.Process.Cubes.shift_legal_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.shift_legal_pair

/-- info: 'Minerva.Process.Cubes.shift_legal_triple' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.shift_legal_triple

/-- info: 'Minerva.Process.Cubes.flip_cons_cases' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.flip_cons_cases

/-- info: 'Minerva.Process.Cubes.flips_eq_or_isRun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.flips_eq_or_isRun

/-- info: 'Minerva.Process.Cubes.fin3_third' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.fin3_third

/-- info: 'Minerva.Process.Cubes.cancel_of_phases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.cancel_of_phases

/-- info: 'Minerva.Process.Cubes.square_of_phases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.square_of_phases

/-- info: 'Minerva.Process.Cubes.phases_of_flips' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.phases_of_flips

/-- info: 'Minerva.Process.Cubes.leftCancel_of_cubeAxiom_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.leftCancel_of_cubeAxiom_three

/-- info: 'Minerva.Process.Cubes.startsSquare_of_cubeAxiom_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Cubes.startsSquare_of_cubeAxiom_three
