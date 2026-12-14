import Minerva.Affect.DependentCode.FiniteNormalizers

/-! Typed bijection words over finite codes, and their structural ledger.

Atoms are `Radix`, `Split`, `SwapProduct` and `SwapSum`. `StrEq` is the least typed
congruence that contains the groupoid laws and the functor laws of `pair` and `either`
(ledger `E_str`). It has no relation on atoms except exact inverse cancellation.
`Map.denote` is the intended reading through the landed finite normalizers.
-/

namespace Minerva.Affect.DependentCode.FiniteNormalizerMaps

open Minerva.Affect.DependentCode.FiniteNormalizers

/-- An atom key: the constructor and its parameters. A sign is not part of the key.
The key is unindexed, so keys have decidable equality. -/
inductive AtomKey where
  | radix (n m : Nat)
  | split (n m : Nat)
  | swapProduct (x y : Code)
  | swapSum (x y : Code)
  deriving DecidableEq, Repr

/-- The source code of an atom key. -/
def AtomKey.src : AtomKey → Code
  | .radix n m => .fin (n * m)
  | .split n m => .fin (n + m)
  | .swapProduct x y => .product x y
  | .swapSum x y => .sum x y

/-- The target code of an atom key. -/
def AtomKey.tgt : AtomKey → Code
  | .radix n m => .product (.fin n) (.fin m)
  | .split n m => .sum (.fin n) (.fin m)
  | .swapProduct x y => .product y x
  | .swapSum x y => .sum y x

/-- Typed bijection words. `comp e h` runs `e` first. An ill-typed word has no term. -/
inductive Map : Code → Code → Type where
  | id (x : Code) : Map x x
  | atom (k : AtomKey) : Map k.src k.tgt
  | inv {x y : Code} : Map x y → Map y x
  | comp {x y z : Code} : Map x y → Map y z → Map x z
  | pair {x y u v : Code} : Map x y → Map u v → Map (.product x u) (.product y v)
  | either {x y u v : Code} : Map x y → Map u v → Map (.sum x u) (.sum y v)

/-- The visit measure `T` of admission. One evaluation makes at most `visits` atom calls;
`either` counts only its larger branch. -/
def Map.visits : {x y : Code} → Map x y → Nat
  | _, _, .id _ => 1
  | _, _, .atom _ => 1
  | _, _, .inv e => 1 + e.visits
  | _, _, .comp e h => 1 + e.visits + h.visits
  | _, _, .pair a b => 1 + a.visits + b.visits
  | _, _, .either a b => 1 + max a.visits b.visits

/-- The structural ledger `E_str`: schemas (A), (U), (G), (IT), (IP), (IE), (FP), (FE),
(XP), (XE), closed under equivalence and under `inv`, `comp`, `pair`, `either`. -/
inductive StrEq : {x y : Code} → Map x y → Map x y → Prop where
  | refl {x y : Code} (e : Map x y) : StrEq e e
  | symm {x y : Code} {e f : Map x y} : StrEq e f → StrEq f e
  | trans {x y : Code} {e f g : Map x y} : StrEq e f → StrEq f g → StrEq e g
  | inv {x y : Code} {e e' : Map x y} : StrEq e e' → StrEq (.inv e) (.inv e')
  | comp {x y z : Code} {e e' : Map x y} {h h' : Map y z} :
      StrEq e e' → StrEq h h' → StrEq (.comp e h) (.comp e' h')
  | pair {x y u v : Code} {a a' : Map x y} {b b' : Map u v} :
      StrEq a a' → StrEq b b' → StrEq (.pair a b) (.pair a' b')
  | either {x y u v : Code} {a a' : Map x y} {b b' : Map u v} :
      StrEq a a' → StrEq b b' → StrEq (.either a b) (.either a' b')
  /-- (A) -/
  | assoc {x y z w : Code} (e : Map x y) (h : Map y z) (k : Map z w) :
      StrEq (.comp (.comp e h) k) (.comp e (.comp h k))
  /-- (U), left -/
  | idl {x y : Code} (e : Map x y) : StrEq (.comp (.id x) e) e
  /-- (U), right -/
  | idr {x y : Code} (e : Map x y) : StrEq (.comp e (.id y)) e
  /-- (G) -/
  | invr {x y : Code} (e : Map x y) : StrEq (.comp e (.inv e)) (.id x)
  /-- (G) -/
  | invl {x y : Code} (e : Map x y) : StrEq (.comp (.inv e) e) (.id y)
  /-- (G) -/
  | invinv {x y : Code} (e : Map x y) : StrEq (.inv (.inv e)) e
  /-- (IT) -/
  | invcomp {x y z : Code} (e : Map x y) (h : Map y z) :
      StrEq (.inv (.comp e h)) (.comp (.inv h) (.inv e))
  /-- (IT) -/
  | invid (x : Code) : StrEq (.inv (.id x)) (.id x)
  /-- (IP) -/
  | invpair {x y u v : Code} (a : Map x y) (b : Map u v) :
      StrEq (.inv (.pair a b)) (.pair (.inv a) (.inv b))
  /-- (IE) -/
  | inveither {x y u v : Code} (a : Map x y) (b : Map u v) :
      StrEq (.inv (.either a b)) (.either (.inv a) (.inv b))
  /-- (FP) -/
  | pairid (x u : Code) : StrEq (.pair (.id x) (.id u)) (.id (.product x u))
  /-- (FE) -/
  | eitherid (x u : Code) : StrEq (.either (.id x) (.id u)) (.id (.sum x u))
  /-- (XP) -/
  | paircomp {x y z u v w : Code} (a : Map x y) (b : Map u v) (c : Map y z) (d : Map v w) :
      StrEq (.comp (.pair a b) (.pair c d)) (.pair (.comp a c) (.comp b d))
  /-- (XE) -/
  | eithercomp {x y z u v w : Code} (a : Map x y) (b : Map u v) (c : Map y z) (d : Map v w) :
      StrEq (.comp (.either a b) (.either c d)) (.either (.comp a c) (.comp b d))

/-- `StrEq` is an equivalence relation at every pair of endpoints. -/
theorem StrEq.equivalence (x y : Code) : Equivalence (@StrEq x y) :=
  ⟨StrEq.refl, StrEq.symm, StrEq.trans⟩

/-- Chains of `StrEq` steps compose in `calc`. -/
instance StrEq.instTrans {x y : Code} : Trans (@StrEq x y) (@StrEq x y) (@StrEq x y) :=
  ⟨StrEq.trans⟩

/-- The intended bijection of an atom key. `radix` and `split` invert the Mathlib
ordinal equivalences that `FiniteNormalizers.equivalence` uses. -/
def AtomKey.denote : (k : AtomKey) → El k.src ≃ El k.tgt
  | .radix _ _ => finProdFinEquiv.symm
  | .split _ _ => finSumFinEquiv.symm
  | .swapProduct x y => Equiv.prodComm (El x) (El y)
  | .swapSum x y => Equiv.sumComm (El x) (El y)

/-- The intended interpretation of a word. -/
def Map.denote : {x y : Code} → Map x y → El x ≃ El y
  | _, _, .id _ => Equiv.refl _
  | _, _, .atom k => k.denote
  | _, _, .inv e => e.denote.symm
  | _, _, .comp e h => e.denote.trans h.denote
  | _, _, .pair a b => Equiv.prodCongr a.denote b.denote
  | _, _, .either a b => Equiv.sumCongr a.denote b.denote

/-- `Radix` denotes the landed change of representation. -/
theorem denote_radix_change (n m : Nat) (value : Fin (n * m)) :
    (Map.atom (.radix n m)).denote value =
      change (source := .fin (n * m)) (target := .product (.fin n) (.fin m)) rfl value := rfl

/-- `Split` denotes the landed change of representation. -/
theorem denote_split_change (n m : Nat) (value : Fin (n + m)) :
    (Map.atom (.split n m)).denote value =
      change (source := .fin (n + m)) (target := .sum (.fin n) (.fin m)) rfl value := by
  show finSumFinEquiv.symm value =
    (Equiv.sumCongr (Equiv.refl (Fin n)) (Equiv.refl (Fin m))).symm (finSumFinEquiv.symm value)
  generalize finSumFinEquiv.symm value = z
  cases z <;> rfl

/-- Structurally equal words denote equal equivalences. -/
theorem strEq_denote {x y : Code} {e f : Map x y} (h : StrEq e f) : e.denote = f.denote := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | inv _ ih => simp only [Map.denote, ih]
  | comp _ _ ih1 ih2 => simp only [Map.denote, ih1, ih2]
  | pair _ _ ih1 ih2 => simp only [Map.denote, ih1, ih2]
  | either _ _ ih1 ih2 => simp only [Map.denote, ih1, ih2]
  | assoc => rfl
  | idl => ext; rfl
  | idr => ext; rfl
  | invr => ext; simp [Map.denote]
  | invl => ext; simp [Map.denote]
  | invinv => ext; simp [Map.denote]
  | invcomp => ext; simp [Map.denote]
  | invid => ext; simp [Map.denote]
  | invpair => exact Equiv.ext fun _ => rfl
  | inveither => exact Equiv.ext fun z => by cases z <;> rfl
  | pairid => exact Equiv.ext fun _ => rfl
  | eitherid => exact Equiv.ext fun z => by cases z <;> rfl
  | paircomp => exact Equiv.ext fun _ => rfl
  | eithercomp => exact Equiv.ext fun z => by cases z <;> rfl

end Minerva.Affect.DependentCode.FiniteNormalizerMaps

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizerMaps.AtomKey' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizerMaps.AtomKey

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizerMaps.AtomKey.src' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizerMaps.AtomKey.src

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizerMaps.AtomKey.tgt' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizerMaps.AtomKey.tgt

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizerMaps.Map' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizerMaps.Map

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizerMaps.Map.visits' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizerMaps.Map.visits

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizerMaps.StrEq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizerMaps.StrEq

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizerMaps.StrEq.equivalence' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizerMaps.StrEq.equivalence

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizerMaps.StrEq.instTrans' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizerMaps.StrEq.instTrans

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizerMaps.AtomKey.denote' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizerMaps.AtomKey.denote

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizerMaps.Map.denote' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizerMaps.Map.denote

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizerMaps.denote_radix_change' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizerMaps.denote_radix_change

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizerMaps.denote_split_change' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizerMaps.denote_split_change

/-- info: 'Minerva.Affect.DependentCode.FiniteNormalizerMaps.strEq_denote' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.FiniteNormalizerMaps.strEq_denote
