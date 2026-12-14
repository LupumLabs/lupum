import MinervaOrder.Intuitionistic
import Mathlib.Data.List.FinRange

/-!
# Finite information models

The complete accessibility relation supports future implication and past
co-Heyting subtraction. Cycles retain their world identities. Finite scans
agree with recursive forcing without an acyclicity premise on the frame.
-/

namespace MinervaOrder.Intuitionistic.Finite

universe u

structure Frame (n : ℕ) where
  access : Fin n → Fin n → Bool
  refl : ∀ w, access w w = true
  trans : ∀ {w v z}, access w v = true → access v z = true → access w z = true

structure World {n : ℕ} (F : Frame n) where
  index : Fin n

instance {n : ℕ} (F : Frame n) : Preorder (World F) where
  le w v := F.access w.index v.index = true
  le_refl w := F.refl w.index
  le_trans _ _ _ := F.trans

structure Model {n : ℕ} (F : Frame n) (Atom : Type u) where
  value : Atom → Fin n → Bool
  persistent : ∀ a {w v}, F.access w v = true → value a w = true → value a v = true

variable {n : ℕ} {F : Frame n} {Atom : Type u}

def futureImp (F : Frame n) (a b : Fin n → Bool) (w : Fin n) : Bool :=
  (List.finRange n).all fun v => !F.access w v || !a v || b v

def pastDiff (F : Frame n) (a b : Fin n → Bool) (w : Fin n) : Bool :=
  (List.finRange n).any fun v => F.access v w && a v && !b v

theorem futureImp_iff (a b : Fin n → Bool) (w : Fin n) :
    futureImp F a b w = true ↔ ∀ v, F.access w v = true → a v = true → b v = true := by
  simp only [futureImp, List.all_eq_true, List.mem_finRange, forall_const]
  constructor
  · intro h v hv ha
    simpa [hv, ha] using h v
  · intro h v
    cases hv : F.access w v <;> cases ha : a v <;> simp_all

theorem pastDiff_iff (a b : Fin n → Bool) (w : Fin n) :
    pastDiff F a b w = true ↔ ∃ v, F.access v w = true ∧ a v = true ∧ b v = false := by
  simp [pastDiff, Bool.and_assoc]

theorem futureImp_mono (a b : Fin n → Bool) {w v : Fin n}
    (h : F.access w v = true) : futureImp F a b w = true → futureImp F a b v = true := by
  rw [futureImp_iff, futureImp_iff]
  exact fun hw z hz => hw z (F.trans h hz)

theorem pastDiff_mono (a b : Fin n → Bool) {w v : Fin n}
    (h : F.access w v = true) : pastDiff F a b w = true → pastDiff F a b v = true := by
  rw [pastDiff_iff, pastDiff_iff]
  rintro ⟨z, hz, ha, hb⟩
  exact ⟨z, F.trans hz h, ha, hb⟩

namespace Model

def semantic (M : Model F Atom) : Intuitionistic.Model (World F) Atom where
  valuation a := ⟨{w | M.value a (OrderDual.ofDual w).index = true},
    fun _ _ h ha => M.persistent a h ha⟩

def evaluate (M : Model F Atom) : Formula Atom → Fin n → Bool
  | .atom a, w => M.value a w
  | .bot, _ => false
  | .and φ ψ, w => M.evaluate φ w && M.evaluate ψ w
  | .or φ ψ, w => M.evaluate φ w || M.evaluate ψ w
  | .imp φ ψ, w => futureImp F (M.evaluate φ) (M.evaluate ψ) w

theorem evaluate_iff_forces (M : Model F Atom) (φ : Formula Atom) (w : Fin n) :
    M.evaluate φ w = true ↔ M.semantic.Forces ⟨w⟩ φ := by
  induction φ generalizing w with
  | atom a => exact Iff.rfl
  | bot => simp [evaluate, Intuitionistic.Model.Forces]
  | and φ ψ ihφ ihψ =>
    simp only [evaluate, Bool.and_eq_true, Intuitionistic.Model.Forces]
    exact and_congr (ihφ w) (ihψ w)
  | or φ ψ ihφ ihψ =>
    simp only [evaluate, Bool.or_eq_true, Intuitionistic.Model.Forces]
    exact or_congr (ihφ w) (ihψ w)
  | imp φ ψ ihφ ihψ =>
    rw [evaluate, futureImp_iff]
    constructor
    · intro h ⟨v⟩ hv ha
      exact (ihψ v).mp (h v hv ((ihφ v).mpr ha))
    · intro h v hv ha
      exact (ihψ v).mpr (h ⟨v⟩ hv ((ihφ v).mp ha))

theorem evaluate_false_iff (M : Model F Atom) (φ : Formula Atom) (w : Fin n) :
    M.evaluate φ w = false ↔ ¬M.semantic.Forces ⟨w⟩ φ := by
  rw [← evaluate_iff_forces]
  exact Bool.eq_false_iff

theorem evaluate_mono (M : Model F Atom) (φ : Formula Atom) {w v : Fin n}
    (h : F.access w v = true) : M.evaluate φ w = true → M.evaluate φ v = true := by
  rw [evaluate_iff_forces, evaluate_iff_forces]
  exact M.semantic.forces_mono φ h

end Model

theorem futureImp_iff_himp (A B : LowerSet (OrderDual (World F)))
    (a b : Fin n → Bool)
    (ha : ∀ w, a w = true ↔ OrderDual.toDual (World.mk w) ∈ A)
    (hb : ∀ w, b w = true ↔ OrderDual.toDual (World.mk w) ∈ B) (w : Fin n) :
    futureImp F a b w = true ↔ OrderDual.toDual (World.mk w) ∈ A ⇨ B := by
  rw [futureImp_iff, ResidualReindexing.mem_himp]
  constructor
  · intro h ⟨v⟩ hv hav
    exact (hb v).mp (h v hv ((ha v).mpr hav))
  · intro h v hv hav
    exact (hb v).mpr (h (OrderDual.toDual ⟨v⟩) hv ((ha v).mp hav))

theorem pastDiff_iff_sdiff (A B : LowerSet (OrderDual (World F)))
    (a b : Fin n → Bool)
    (ha : ∀ w, a w = true ↔ OrderDual.toDual (World.mk w) ∈ A)
    (hb : ∀ w, b w = true ↔ OrderDual.toDual (World.mk w) ∈ B) (w : Fin n) :
    pastDiff F a b w = true ↔ OrderDual.toDual (World.mk w) ∈ A \ B := by
  rw [pastDiff_iff, ResidualReindexing.mem_sdiff]
  constructor
  · rintro ⟨v, hv, hav, hbv⟩
    exact ⟨OrderDual.toDual ⟨v⟩, (ha v).mp hav,
      fun h => Bool.false_ne_true (hbv.symm.trans ((hb v).mpr h)), hv⟩
  · rintro ⟨⟨v⟩, hav, hbv, hv⟩
    exact ⟨v, hv, (ha v).mpr hav, Bool.eq_false_iff.mpr (fun h => hbv ((hb v).mp h))⟩

end MinervaOrder.Intuitionistic.Finite

/-- info: 'MinervaOrder.Intuitionistic.Finite.futureImp_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.futureImp_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.pastDiff_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.pastDiff_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.futureImp_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.futureImp_mono

/-- info: 'MinervaOrder.Intuitionistic.Finite.pastDiff_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.pastDiff_mono

/-- info: 'MinervaOrder.Intuitionistic.Finite.Model.evaluate_iff_forces' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Model.evaluate_iff_forces

/-- info: 'MinervaOrder.Intuitionistic.Finite.Model.evaluate_false_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Model.evaluate_false_iff

/-- info: 'MinervaOrder.Intuitionistic.Finite.Model.evaluate_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.Model.evaluate_mono

/-- info: 'MinervaOrder.Intuitionistic.Finite.futureImp_iff_himp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.futureImp_iff_himp

/-- info: 'MinervaOrder.Intuitionistic.Finite.pastDiff_iff_sdiff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.Intuitionistic.Finite.pastDiff_iff_sdiff
