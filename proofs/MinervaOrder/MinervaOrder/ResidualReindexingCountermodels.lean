/-
Countermodel atlas for residual-preserving reindexing.

Each countermodel is size-minimal for its separation and pins a
failed implication as a regression witness. The carriers are stock:
`Unit`, `Bool` as the two-chain, `Fin 3` as the three-chain,
`Unit ⊕ Unit` as the two-antichain, and `WithBot`/`WithTop` of the
antichain as the two vees. The separations: essential surjectivity
is not a residual condition; an embedding buys direct subtraction
and nothing else; the two inverse residuals are independent; the
boundary is strictly weaker than inverse subtraction; a full direct
co-Heyting homomorphism still loses Heyting implication; and
opposite co-Heyting defects overlap without Boolean structure.
-/
import Mathlib.AlgebraicTopology.SimplexCategory.Basic
import Mathlib.Data.Sum.Order
import Mathlib.Order.CompletePartialOrder
import MinervaOrder.ResidualReindexing

namespace MinervaOrder

namespace ResidualReindexing

namespace Countermodels

open WorldReindexing

/-! ## Countermodel A: the constant collapse of the two-chain

Surjective with a left adjoint, so the counit is equality and direct
image preserves all finite meets. Direct subtraction still fails. -/

/-- The constant collapse `Bool → Unit`. -/
def collapseHom : Bool →o Unit :=
  ⟨fun _ => (), fun _ _ _ => le_rfl⟩

theorem collapseHom_surjective : Function.Surjective collapseHom :=
  fun _ => ⟨false, rfl⟩

theorem collapseHom_galoisConnection :
    GaloisConnection (fun _ => false) collapseHom := by
  intro q p
  exact iff_of_true (Bool.false_le p) (le_of_eq (Subsingleton.elim _ _))

theorem collapseHom_not_orderReflecting :
    ¬ OrderReflecting collapseHom := fun h =>
  absurd (h (x := true) (y := false) (le_of_eq (Subsingleton.elim _ _)))
    (by decide)

/-- Essential surjectivity with a left adjoint still loses direct
subtraction. -/
theorem surjective_leftAdjoint_not_lowerMap_sdiff :
    Function.Surjective collapseHom ∧
      (∀ A B : LowerSet Bool,
        lowerMap collapseHom (A ⊓ B) =
          lowerMap collapseHom A ⊓ lowerMap collapseHom B) ∧
      ¬ (∀ A B : LowerSet Bool,
        lowerMap collapseHom (A \ B) =
          lowerMap collapseHom A \ lowerMap collapseHom B) :=
  ⟨collapseHom_surjective,
    fun A B =>
      lowerMap_inf_of_galoisConnection collapseHom_galoisConnection A B,
    fun h => collapseHom_not_orderReflecting
      ((lowerMap_sdiff_iff_orderReflecting collapseHom).mp h)⟩

/-! ## Countermodel D: the antichain embedded above the vee bottom

An order embedding preserves direct subtraction and loses direct
binary meets. -/

/-- The two-antichain embedded as the maxima of the vee. -/
def veeHom : Unit ⊕ Unit →o WithBot (Unit ⊕ Unit) :=
  ⟨fun x => (x : WithBot (Unit ⊕ Unit)),
    fun _ _ h => WithBot.coe_le_coe.mpr h⟩

theorem veeHom_orderReflecting : OrderReflecting veeHom :=
  fun _ _ h => WithBot.coe_le_coe.mp h

theorem veeHom_not_commonLowerLift : ¬ CommonLowerLift veeHom := by
  intro h
  obtain ⟨c, hcl, hcr, -⟩ :=
    h (a := Sum.inl ()) (b := Sum.inr ()) (q := ⊥) bot_le bot_le
  rcases c with u | u
  · exact Sum.not_inl_le_inr hcr
  · exact Sum.not_inr_le_inl hcl

/-- An order embedding preserves direct subtraction but not direct
binary meets. -/
theorem orderReflecting_not_lowerMap_inf :
    (∀ A B : LowerSet (Unit ⊕ Unit),
      lowerMap veeHom (A \ B) = lowerMap veeHom A \ lowerMap veeHom B) ∧
      ¬ (∀ A B : LowerSet (Unit ⊕ Unit),
        lowerMap veeHom (A ⊓ B) = lowerMap veeHom A ⊓ lowerMap veeHom B) :=
  ⟨fun A B => lowerMap_sdiff_of_orderReflecting veeHom_orderReflecting A B,
    fun h => veeHom_not_commonLowerLift
      ((lowerMap_inf_iff_commonLowerLift veeHom).mp h)⟩

/-! ## Countermodels E–H: the two inverse residuals separate

A singleton at the bottom of the two-chain pulls implication back and
loses subtraction; at the top the separation reverses. Changing
"predecessor" to "successor" changes which residual survives. -/

/-- The singleton at the bottom of the two-chain. -/
def bottomHom : Unit →o Bool :=
  ⟨fun _ => false, fun _ _ _ => le_rfl⟩

/-- The singleton at the top of the two-chain. -/
def topHom : Unit →o Bool :=
  ⟨fun _ => true, fun _ _ _ => le_rfl⟩

theorem bottomHom_downLift : DownLift bottomHom := by
  intro p q hq
  cases p
  cases q
  · exact ⟨(), le_rfl, rfl⟩
  · exact absurd hq (by decide)

theorem bottomHom_not_upLift : ¬ UpLift bottomHom := by
  intro h
  obtain ⟨p', -, hfp'⟩ := h (p := ()) (q := true) (by decide)
  exact Bool.noConfusion hfp'

theorem topHom_upLift : UpLift topHom := by
  intro p q hq
  cases p
  cases q
  · exact absurd hq (by decide)
  · exact ⟨(), le_rfl, rfl⟩

theorem topHom_not_downLift : ¬ DownLift topHom := by
  intro h
  obtain ⟨p', -, hfp'⟩ := h (p := ()) (q := false) (by decide)
  exact Bool.noConfusion hfp'

/-- Inverse implication survives while inverse subtraction fails. -/
theorem lowerComap_himp_not_sdiff :
    (∀ C D : LowerSet Bool,
      lowerComap bottomHom (C ⇨ D) =
        lowerComap bottomHom C ⇨ lowerComap bottomHom D) ∧
      ¬ (∀ C D : LowerSet Bool,
        lowerComap bottomHom (C \ D) =
          lowerComap bottomHom C \ lowerComap bottomHom D) :=
  ⟨fun C D => lowerComap_himp_of_downLift bottomHom_downLift C D,
    fun h => bottomHom_not_upLift
      ((lowerComap_sdiff_iff_upLift bottomHom).mp h)⟩

/-- Inverse subtraction survives while inverse implication fails. -/
theorem lowerComap_sdiff_not_himp :
    (∀ C D : LowerSet Bool,
      lowerComap topHom (C \ D) =
        lowerComap topHom C \ lowerComap topHom D) ∧
      ¬ (∀ C D : LowerSet Bool,
        lowerComap topHom (C ⇨ D) =
          lowerComap topHom C ⇨ lowerComap topHom D) :=
  ⟨fun C D => lowerComap_sdiff_of_upLift topHom_upLift C D,
    fun h => topHom_not_downLift
      ((lowerComap_himp_iff_downLift topHom).mp h)⟩

/-! ## Countermodel I: the skipped middle

The two-chain into the three-chain, skipping the middle point. The
boundary commutes by cofinality; exact subtraction fails at the
skipped point. -/

/-- The two-chain onto the ends of the three-chain. -/
def skipHom : Bool →o Fin 3 :=
  ⟨fun b => cond b 2 0, by
    intro a b h
    cases a <;> cases b
    · exact le_rfl
    · exact (by decide : (0 : Fin 3) ≤ 2)
    · exact absurd h (by decide)
    · exact le_rfl⟩

theorem skipHom_upCofinal : UpCofinal skipHom := by
  intro p q _
  refine ⟨true, le_top, ?_⟩
  exact Fin.le_last q

theorem skipHom_not_upLift : ¬ UpLift skipHom := by
  intro h
  obtain ⟨p', -, hfp'⟩ := h (p := false) (q := 1) (by decide)
  cases p'
  · exact absurd hfp' (by decide)
  · exact absurd hfp' (by decide)

/-- The boundary commutes while inverse subtraction fails: boundary
transport is strictly weaker than residual transport. -/
theorem lowerComap_boundary_not_sdiff :
    (∀ C : LowerSet (Fin 3),
      lowerComap skipHom (Coheyting.boundary C) =
        Coheyting.boundary (lowerComap skipHom C)) ∧
      ¬ (∀ C D : LowerSet (Fin 3),
        lowerComap skipHom (C \ D) =
          lowerComap skipHom C \ lowerComap skipHom D) :=
  ⟨fun C =>
      ((lowerComap_boundary_iff_upCofinal skipHom).mpr
        skipHom_upCofinal) C,
    fun h => skipHom_not_upLift
      ((lowerComap_sdiff_iff_upLift skipHom).mp h)⟩

/-! ## Countermodel J: direct subtraction without the boundary

Order reflection alone does not carry the boundary: the boundary
term uses top and meet, and the embedding at the bottom of the
two-chain preserves neither. -/

theorem bottomHom_orderReflecting : OrderReflecting bottomHom :=
  fun _ _ _ => le_rfl

theorem bottomHom_not_lowerMap_boundary :
    lowerMap bottomHom (Coheyting.boundary (⊤ : LowerSet Unit)) ≠
      Coheyting.boundary (lowerMap bottomHom ⊤) := by
  intro h
  have hfalse :
      false ∈ Coheyting.boundary (lowerMap bottomHom ⊤) :=
    (mem_boundary _ _).mpr
      ⟨(mem_lowerMap _ _ _).mpr ⟨(), trivial, le_rfl⟩, true,
        Bool.false_le true,
        fun hc => by
          obtain ⟨p, -, hle⟩ := (mem_lowerMap _ _ _).mp hc
          cases p
          exact absurd hle (by decide)⟩
  rw [← h] at hfalse
  obtain ⟨p, hp, -⟩ := (mem_lowerMap _ _ _).mp hfalse
  obtain ⟨-, q, -, hq⟩ := (mem_boundary _ _).mp hp
  exact hq trivial

/-! ## Countermodel M: full direct co-Heyting without Heyting

The two-chain into the inverted vee. Order reflection plus a left
adjoint make `lowerMap` a full co-Heyting homomorphism; Heyting
implication still fails, at the untouched maximum. -/

/-- The two-chain into the inverted vee: bottom to one minimum, top
to the top. -/
def wideHom : Bool →o WithTop (Unit ⊕ Unit) :=
  ⟨fun b => cond b ⊤ (Sum.inl () : Unit ⊕ Unit), by
    intro a b h
    cases a <;> cases b
    · exact le_rfl
    · exact le_top
    · exact absurd h (by decide)
    · exact le_rfl⟩

theorem wideHom_orderReflecting : OrderReflecting wideHom := by
  intro x y h
  cases x <;> cases y
  · exact le_rfl
  · exact by decide
  · exact absurd h (WithTop.not_top_le_coe (Sum.inl ()))
  · exact le_rfl

theorem wideHom_galoisConnection :
    GaloisConnection
      (fun q : WithTop (Unit ⊕ Unit) =>
        match q with
        | some (Sum.inl _) => false
        | _ => true)
      wideHom := by
  intro q p
  cases p
  · rcases q with _ | (u | u)
    · exact iff_of_false (by decide)
        (WithTop.not_top_le_coe (Sum.inl () : Unit ⊕ Unit))
    · cases u
      exact iff_of_true (by decide)
        (WithTop.coe_le_coe.mpr (Sum.inl_le_inl_iff.mpr le_rfl))
    · cases u
      exact iff_of_false (by decide)
        (fun h => Sum.not_inr_le_inl (WithTop.coe_le_coe.mp h))
  · rcases q with _ | (u | u)
    · exact iff_of_true le_rfl le_rfl
    · cases u
      exact iff_of_true (by decide) le_top
    · cases u
      exact iff_of_true (by decide) le_top

theorem wideHom_not_downLift : ¬ DownLift wideHom := by
  intro h
  obtain ⟨p', -, hfp'⟩ :=
    h (p := true) (q := (Sum.inr () : Unit ⊕ Unit)) le_top
  cases p' <;> exact absurd hfp' (by decide)

/-- A full direct co-Heyting homomorphism that fails Heyting
implication: subtraction, meets, and top all transport, and the
implication residual still breaks at the untouched maximum. -/
theorem lowerMap_coheyting_not_himp :
    (∀ A B : LowerSet Bool,
      lowerMap wideHom (A \ B) =
        lowerMap wideHom A \ lowerMap wideHom B) ∧
      (∀ A B : LowerSet Bool,
        lowerMap wideHom (A ⊓ B) =
          lowerMap wideHom A ⊓ lowerMap wideHom B) ∧
      lowerMap wideHom (LowerSet.Iic false ⇨ ⊥) ≠
        lowerMap wideHom (LowerSet.Iic false) ⇨ lowerMap wideHom ⊥ := by
  refine ⟨fun A B =>
      lowerMap_sdiff_of_orderReflecting wideHom_orderReflecting A B,
    fun A B =>
      lowerMap_inf_of_galoisConnection wideHom_galoisConnection A B, ?_⟩
  intro h
  have hmem : ((Sum.inr () : Unit ⊕ Unit) : WithTop (Unit ⊕ Unit)) ∈
      lowerMap wideHom (LowerSet.Iic false) ⇨ lowerMap wideHom ⊥ := by
    refine (mem_himp _ _ _).mpr fun q hq hqC => ?_
    obtain ⟨p, hp, hqp⟩ := (mem_lowerMap _ _ _).mp hqC
    have hple : p ≤ false := LowerSet.mem_Iic_iff.mp hp
    have hpfalse : p = false := by
      cases p
      · rfl
      · exact absurd hple (by decide)
    subst hpfalse
    rcases q with _ | (u | u)
    · exact absurd hq (WithTop.not_top_le_coe _)
    · exact absurd hq
        (fun hc => Sum.not_inl_le_inr (WithTop.coe_le_coe.mp hc))
    · exact absurd hqp
        (fun hc => Sum.not_inr_le_inl (WithTop.coe_le_coe.mp hc))
  rw [← h] at hmem
  obtain ⟨p, hp, -⟩ := (mem_lowerMap _ _ _).mp hmem
  have hbot := (mem_himp _ _ _).mp hp false (Bool.false_le p)
    (LowerSet.mem_Iic_iff.mpr le_rfl)
  simp at hbot

/-! ## Countermodel K: opposite defects overlap

In the vee, the two directed defects share the bottom. Disjointness
of opposite co-Heyting defects is Boolean and must not be assumed. -/

theorem opposite_defects_overlap :
    (LowerSet.Iic ((Sum.inl () : Unit ⊕ Unit) : WithBot (Unit ⊕ Unit)) \
        LowerSet.Iic ((Sum.inr () : Unit ⊕ Unit) : WithBot (Unit ⊕ Unit))) ⊓
      (LowerSet.Iic ((Sum.inr () : Unit ⊕ Unit) : WithBot (Unit ⊕ Unit)) \
        LowerSet.Iic ((Sum.inl () : Unit ⊕ Unit) : WithBot (Unit ⊕ Unit))) ≠
      ⊥ := by
  intro h
  have hbot : (⊥ : WithBot (Unit ⊕ Unit)) ∈
      (LowerSet.Iic ((Sum.inl () : Unit ⊕ Unit) : WithBot (Unit ⊕ Unit)) \
        LowerSet.Iic ((Sum.inr () : Unit ⊕ Unit) : WithBot (Unit ⊕ Unit))) ⊓
      (LowerSet.Iic ((Sum.inr () : Unit ⊕ Unit) : WithBot (Unit ⊕ Unit)) \
        LowerSet.Iic ((Sum.inl () : Unit ⊕ Unit) : WithBot (Unit ⊕ Unit))) := by
    refine LowerSet.mem_inf_iff.mpr ⟨?_, ?_⟩
    · exact (mem_sdiff _ _ _).mpr
        ⟨_, LowerSet.mem_Iic_iff.mpr le_rfl,
          fun hc => Sum.not_inl_le_inr
            (WithBot.coe_le_coe.mp (LowerSet.mem_Iic_iff.mp hc)),
          bot_le⟩
    · exact (mem_sdiff _ _ _).mpr
        ⟨_, LowerSet.mem_Iic_iff.mpr le_rfl,
          fun hc => Sum.not_inr_le_inl
            (WithBot.coe_le_coe.mp (LowerSet.mem_Iic_iff.mp hc)),
          bot_le⟩
  rw [h] at hbot
  simp at hbot

/-! ## Axiom footprint -/

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.collapseHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.collapseHom

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.collapseHom_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.collapseHom_surjective

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.collapseHom_galoisConnection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.collapseHom_galoisConnection

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.collapseHom_not_orderReflecting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.collapseHom_not_orderReflecting

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.surjective_leftAdjoint_not_lowerMap_sdiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.surjective_leftAdjoint_not_lowerMap_sdiff

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.veeHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.veeHom

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.veeHom_orderReflecting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.veeHom_orderReflecting

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.veeHom_not_commonLowerLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.veeHom_not_commonLowerLift

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.orderReflecting_not_lowerMap_inf' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.orderReflecting_not_lowerMap_inf

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.bottomHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.bottomHom

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.topHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.topHom

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.bottomHom_downLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.bottomHom_downLift

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.bottomHom_not_upLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.bottomHom_not_upLift

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.topHom_upLift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.topHom_upLift

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.topHom_not_downLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.topHom_not_downLift

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.lowerComap_himp_not_sdiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.lowerComap_himp_not_sdiff

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.lowerComap_sdiff_not_himp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.lowerComap_sdiff_not_himp

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.skipHom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.skipHom

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.skipHom_upCofinal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.skipHom_upCofinal

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.skipHom_not_upLift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.skipHom_not_upLift

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.lowerComap_boundary_not_sdiff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.lowerComap_boundary_not_sdiff

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.bottomHom_orderReflecting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.bottomHom_orderReflecting

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.bottomHom_not_lowerMap_boundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.bottomHom_not_lowerMap_boundary

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.wideHom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.wideHom

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.wideHom_orderReflecting' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.wideHom_orderReflecting

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.wideHom_galoisConnection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.wideHom_galoisConnection

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.wideHom_not_downLift' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.wideHom_not_downLift

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.lowerMap_coheyting_not_himp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.lowerMap_coheyting_not_himp

/-- info: 'MinervaOrder.ResidualReindexing.Countermodels.opposite_defects_overlap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.ResidualReindexing.Countermodels.opposite_defects_overlap

end Countermodels

end ResidualReindexing

end MinervaOrder
