import Minerva.Affect.DependentCode.TypedWitness

/-! Equation ledgers over typed bijection words, and the binding rule of certificates.

A ledger names the equations that a verdict assumes. `structural` is the kernel ledger
`StrEq`. `invsw` adds the involutive swap schemas SP and SE at exact keys. `LedgerEq L` is
the least typed congruence that contains `StrEq` and the schemas of `L`; the kernel keeps
no ledger parameter. A refutation from a model that respects `L` is valid for every smaller
ledger and for no larger one. An equality witness is valid for every larger ledger.
-/

namespace Minerva.Affect.DependentCode.MapLedger

open Minerva.Affect.DependentCode.FiniteNormalizers
open Minerva.Affect.DependentCode.FiniteNormalizerMaps
open Minerva.Affect.DependentCode.TypedWitness

/-! ## Ledgers -/

/-- An optional schema. `sp` is (SP) and `se` is (SE). -/
inductive Schema where
  | sp
  | se
  deriving DecidableEq, Repr

/-- An equation ledger. A variant is added only with its model theorem. -/
inductive Ledger where
  | structural
  | invsw
  deriving DecidableEq, Repr

/-- The optional schemas of a ledger. `structural` has none; `invsw` is {SP, SE}. -/
def Ledger.schemas : Ledger → List Schema
  | .structural => []
  | .invsw => [.sp, .se]

/-- The ledger contains the schema. -/
abbrev Ledger.Has (L : Ledger) (s : Schema) : Prop := s ∈ L.schemas

/-- Ledger order: inclusion of schema sets. -/
abbrev Ledger.le (L L' : Ledger) : Prop := ∀ s ∈ L.schemas, s ∈ L'.schemas

instance Ledger.instLE : LE Ledger := ⟨Ledger.le⟩

instance Ledger.decLe (L L' : Ledger) : Decidable (L ≤ L') :=
  inferInstanceAs (Decidable (Ledger.le L L'))

/-- The validator form of the order: `L.contains other` iff `other ≤ L`. -/
def Ledger.contains (L other : Ledger) : Bool := decide (other ≤ L)

theorem Ledger.contains_iff (L other : Ledger) : L.contains other = true ↔ other ≤ L := by
  simp [Ledger.contains]

theorem Ledger.le_refl (L : Ledger) : L ≤ L := fun _ h => h

theorem Ledger.le_trans {L L' L'' : Ledger} (h : L ≤ L') (h' : L' ≤ L'') : L ≤ L'' :=
  fun s hs => h' s (h s hs)

theorem Ledger.le_antisymm {L L' : Ledger} (h : L ≤ L') (h' : L' ≤ L) : L = L' := by
  cases L <;> cases L' <;> first | rfl | (revert h; decide) | (revert h'; decide)

theorem Ledger.structural_le (L : Ledger) : Ledger.structural ≤ L := by
  cases L <;> decide

theorem Ledger.le_invsw (L : Ledger) : L ≤ Ledger.invsw := by
  cases L <;> decide

theorem Ledger.not_invsw_le_structural : ¬ Ledger.invsw ≤ Ledger.structural := by decide

/-- The order is the two-point chain. -/
theorem Ledger.le_iff (L L' : Ledger) : L ≤ L' ↔ L = .structural ∨ L' = .invsw := by
  cases L <;> cases L' <;> decide

/-! ## Ledger equality -/

/-- The least typed congruence that contains `StrEq` and the schemas of `L`. -/
inductive LedgerEq (L : Ledger) : {x y : Code} → Map x y → Map x y → Prop where
  | str {x y : Code} {e f : Map x y} : StrEq e f → LedgerEq L e f
  | symm {x y : Code} {e f : Map x y} : LedgerEq L e f → LedgerEq L f e
  | trans {x y : Code} {e f g : Map x y} : LedgerEq L e f → LedgerEq L f g → LedgerEq L e g
  | inv {x y : Code} {e e' : Map x y} : LedgerEq L e e' → LedgerEq L (.inv e) (.inv e')
  | comp {x y z : Code} {e e' : Map x y} {h h' : Map y z} :
      LedgerEq L e e' → LedgerEq L h h' → LedgerEq L (.comp e h) (.comp e' h')
  | pair {x y u v : Code} {a a' : Map x y} {b b' : Map u v} :
      LedgerEq L a a' → LedgerEq L b b' → LedgerEq L (.pair a b) (.pair a' b')
  | either {x y u v : Code} {a a' : Map x y} {b b' : Map u v} :
      LedgerEq L a a' → LedgerEq L b b' → LedgerEq L (.either a b) (.either a' b')
  /-- (SP) `SwapProduct[X,U]; SwapProduct[U,X] = Id_Prod(X,U)`. At `X = U` it is the
  involution of a self swap. -/
  | sp (has : L.Has .sp) (x u : Code) :
      LedgerEq L (.comp (.atom (.swapProduct x u)) (.atom (.swapProduct u x)))
        (.id (.product x u))
  /-- (SE) `SwapSum[X,U]; SwapSum[U,X] = Id_Sum(X,U)`. At `X = U` it is the involution
  of a self swap. -/
  | se (has : L.Has .se) (x u : Code) :
      LedgerEq L (.comp (.atom (.swapSum x u)) (.atom (.swapSum u x))) (.id (.sum x u))

theorem LedgerEq.of_strEq {L : Ledger} {x y : Code} {e f : Map x y} (h : StrEq e f) :
    LedgerEq L e f := .str h

theorem LedgerEq.refl {L : Ledger} {x y : Code} (e : Map x y) : LedgerEq L e e :=
  .str (.refl e)

/-- `LedgerEq L` is an equivalence relation at every pair of endpoints. -/
theorem LedgerEq.equivalence (L : Ledger) (x y : Code) : Equivalence (@LedgerEq L x y) :=
  ⟨LedgerEq.refl, LedgerEq.symm, LedgerEq.trans⟩

/-- Chains of `LedgerEq` steps compose in `calc`. -/
instance LedgerEq.instTrans {L : Ledger} {x y : Code} :
    Trans (@LedgerEq L x y) (@LedgerEq L x y) (@LedgerEq L x y) :=
  ⟨LedgerEq.trans⟩

/-- The structural ledger adds nothing to the kernel. -/
theorem ledgerEq_structural_iff {x y : Code} {e f : Map x y} :
    LedgerEq .structural e f ↔ StrEq e f := by
  constructor
  · intro h
    induction h with
    | str h => exact h
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | inv _ ih => exact ih.inv
    | comp _ _ ih1 ih2 => exact ih1.comp ih2
    | pair _ _ ih1 ih2 => exact ih1.pair ih2
    | either _ _ ih1 ih2 => exact ih1.either ih2
    | sp has => exact absurd has (by decide)
    | se has => exact absurd has (by decide)
  · exact LedgerEq.str

/-- An equality of a smaller ledger is an equality of every larger ledger. -/
theorem LedgerEq.mono {L L' : Ledger} (hle : L ≤ L') {x y : Code} {e f : Map x y}
    (h : LedgerEq L e f) : LedgerEq L' e f := by
  induction h with
  | str h => exact .str h
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | inv _ ih => exact ih.inv
  | comp _ _ ih1 ih2 => exact ih1.comp ih2
  | pair _ _ ih1 ih2 => exact ih1.pair ih2
  | either _ _ ih1 ih2 => exact ih1.either ih2
  | sp has x u => exact .sp (hle _ has) x u
  | se has x u => exact .se (hle _ has) x u

/-- Under (SP), `SwapProduct[U,X]` is the inverse of `SwapProduct[X,U]`. -/
theorem LedgerEq.swapProduct_reverse {L : Ledger} (has : L.Has .sp) (x u : Code) :
    LedgerEq L (.atom (.swapProduct u x)) (.inv (.atom (.swapProduct x u))) := by
  let a : Map (.product x u) (.product u x) := .atom (.swapProduct x u)
  let b : Map (.product u x) (.product x u) := .atom (.swapProduct u x)
  show LedgerEq L b (.inv a)
  exact .trans (.str (.symm (.idl b))) (.trans (.comp (.str (.symm (.invl a))) (.refl b))
    (.trans (.str (.assoc _ _ _)) (.trans (.comp (.refl _) (.sp has x u)) (.str (.idr _)))))

/-- Under (SE), `SwapSum[U,X]` is the inverse of `SwapSum[X,U]`. -/
theorem LedgerEq.swapSum_reverse {L : Ledger} (has : L.Has .se) (x u : Code) :
    LedgerEq L (.atom (.swapSum u x)) (.inv (.atom (.swapSum x u))) := by
  let a : Map (.sum x u) (.sum u x) := .atom (.swapSum x u)
  let b : Map (.sum u x) (.sum x u) := .atom (.swapSum u x)
  show LedgerEq L b (.inv a)
  exact .trans (.str (.symm (.idl b))) (.trans (.comp (.str (.symm (.invl a))) (.refl b))
    (.trans (.str (.assoc _ _ _)) (.trans (.comp (.refl _) (.se has x u)) (.str (.idr _)))))

/-- `invsw`-equal words denote equal equivalences. This extends `strEq_denote`. -/
theorem ledgerEq_denote {L : Ledger} {x y : Code} {e f : Map x y} (h : LedgerEq L e f) :
    e.denote = f.denote := by
  induction h with
  | str h => exact strEq_denote h
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | inv _ ih => simp only [Map.denote, ih]
  | comp _ _ ih1 ih2 => simp only [Map.denote, ih1, ih2]
  | pair _ _ ih1 ih2 => simp only [Map.denote, ih1, ih2]
  | either _ _ ih1 ih2 => simp only [Map.denote, ih1, ih2]
  | sp => exact Equiv.ext fun _ => rfl
  | se => exact Equiv.ext fun z => by cases z <;> rfl

/-! ## Interpretations and the binding rule -/

/-- An interpretation of words: a carrier per code and one equivalence per word. A typed
model is one; a context-indexed cut model is another. -/
structure Interp where
  carrier : Code → Type
  eval : {x y : Code} → Map x y → carrier x ≃ carrier y

/-- An interpretation respects a ledger when every `LedgerEq L` pair evaluates equally. -/
def Interp.Respects (I : Interp) (L : Ledger) : Prop :=
  ∀ {x y : Code} {e f : Map x y}, LedgerEq L e f → I.eval e = I.eval f

/-- An interpretation that respects a ledger respects every smaller ledger. -/
theorem Interp.Respects.anti {I : Interp} {L L' : Ledger} (hle : L' ≤ L)
    (h : I.Respects L) : I.Respects L' :=
  fun hef => h (hef.mono hle)

/-- A point where `w` and `Id` differ, in an interpretation that respects `L`, refutes
`LedgerEq L' w Id` for every `L' ≤ L`. -/
theorem Interp.refutation_descends {I : Interp} {L L' : Ledger} (hI : I.Respects L)
    (hle : L' ≤ L) {x : Code} (w : Map x x) (p : I.carrier x)
    (moved : I.eval w p ≠ I.eval (.id x) p) : ¬ LedgerEq L' w (.id x) := fun h => moved (by
  rw [hI (h.mono hle)])

/-- The interpretation of a typed model. -/
def toInterp (M : Model) : Interp := ⟨Val M.carrier, M.eval⟩

/-- A typed model respects a ledger when every `LedgerEq L` pair evaluates equally. -/
def RespectsLedger (M : Model) (L : Ledger) : Prop :=
  ∀ {x y : Code} {e f : Map x y}, LedgerEq L e f → M.eval e = M.eval f

theorem respectsLedger_iff_toInterp (M : Model) (L : Ledger) :
    RespectsLedger M L ↔ (toInterp M).Respects L := Iff.rfl

/-- Every typed model respects the structural ledger. -/
theorem respectsLedger_structural (M : Model) : RespectsLedger M .structural :=
  fun h => M.respects (ledgerEq_structural_iff.mp h)

/-- A model that respects a ledger respects every smaller ledger. -/
theorem RespectsLedger.anti {M : Model} {L L' : Ledger} (hle : L' ≤ L)
    (h : RespectsLedger M L) : RespectsLedger M L' :=
  fun hef => h (hef.mono hle)

/-- A moved point in a model that respects `L` refutes `LedgerEq L' w Id` for every
`L' ≤ L`. -/
theorem refutation_descends {M : Model} {L L' : Ledger} (hM : RespectsLedger M L)
    (hle : L' ≤ L) {x : Code} (w : Map x x) (p : Val M.carrier x) (moved : M.eval w p ≠ p) :
    ¬ LedgerEq L' w (.id x) :=
  Interp.refutation_descends (I := toInterp M) hM hle w p moved

/-- Validator contract for refutations: accept when the format ledger contains the query. -/
theorem refutation_valid_of_contains {M : Model} {format query : Ledger}
    (accepts : format.contains query = true) (hM : RespectsLedger M format) {x : Code}
    (w : Map x x) (p : Val M.carrier x) (moved : M.eval w p ≠ p) :
    ¬ LedgerEq query w (.id x) :=
  refutation_descends hM ((Ledger.contains_iff _ _).mp accepts) w p moved

/-- An equality witness of a smaller ledger is valid for every larger ledger. -/
theorem equality_ascends {L L' : Ledger} (hle : L ≤ L') {x y : Code} {e f : Map x y}
    (h : LedgerEq L e f) : LedgerEq L' e f :=
  h.mono hle

/-- Validator contract for equality witnesses: accept when the query ledger contains the
witness ledger. -/
theorem equality_valid_of_contains {witness query : Ledger}
    (accepts : query.contains witness = true) {x y : Code} {e f : Map x y}
    (h : LedgerEq witness e f) : LedgerEq query e f :=
  equality_ascends ((Ledger.contains_iff _ _).mp accepts) h

/-! ## The reversal constraint -/

/-- Reversal: the row of `SwapProduct[U,X]` is the inverse of the row of
`SwapProduct[X,U]`, and the same for `SwapSum`. At `X = U` a self swap is an involution. -/
def Reversal (M : Model) : Prop :=
  (∀ x u : Code, M.atom (.swapProduct u x) = (M.atom (.swapProduct x u)).symm) ∧
    ∀ x u : Code, M.atom (.swapSum u x) = (M.atom (.swapSum x u)).symm

/-- A reversal model respects `invsw`. -/
theorem respectsLedger_invsw_of_reversal {M : Model} (hR : Reversal M) :
    RespectsLedger M .invsw := by
  intro x y e f h
  induction h with
  | str h => exact M.respects h
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | inv _ ih => simp only [Model.eval, ih]
  | comp _ _ ih1 ih2 => simp only [Model.eval, ih1, ih2]
  | pair _ _ ih1 ih2 => simp only [Model.eval, ih1, ih2]
  | either _ _ ih1 ih2 => simp only [Model.eval, ih1, ih2]
  | sp _ x u =>
    show (M.atom (.swapProduct x u)).trans (M.atom (.swapProduct u x)) = Equiv.refl _
    rw [hR.1 x u]; exact Equiv.self_trans_symm _
  | se _ x u =>
    show (M.atom (.swapSum x u)).trans (M.atom (.swapSum u x)) = Equiv.refl _
    rw [hR.2 x u]; exact Equiv.self_trans_symm _

/-- A model that respects `invsw` satisfies the reversal constraint. -/
theorem reversal_of_respectsLedger_invsw {M : Model} (h : RespectsLedger M .invsw) :
    Reversal M := by
  constructor
  · intro x u
    have e := h (LedgerEq.sp (by decide) x u)
    ext p
    have := congrArg (fun g => g ((M.atom (.swapProduct x u)).symm p)) e
    simp only [Model.eval, Equiv.trans_apply, Equiv.apply_symm_apply] at this
    exact this
  · intro x u
    have e := h (LedgerEq.se (by decide) x u)
    ext p
    have := congrArg (fun g => g ((M.atom (.swapSum x u)).symm p)) e
    simp only [Model.eval, Equiv.trans_apply, Equiv.apply_symm_apply] at this
    exact this

/-- The reversal constraint is exactly what `invsw` asks of a typed model. -/
theorem respectsLedger_invsw_iff_reversal (M : Model) :
    RespectsLedger M .invsw ↔ Reversal M :=
  ⟨reversal_of_respectsLedger_invsw, respectsLedger_invsw_of_reversal⟩

/-! ## The intended model -/

/-- Values over `Fin` carriers are the intended elements. -/
def valEl : (x : Code) → Val (fun n => Fin n) x ≃ El x
  | .fin _ => Equiv.refl _
  | .sum l r => Equiv.sumCongr (valEl l) (valEl r)
  | .product l r => Equiv.prodCongr (valEl l) (valEl r)

/-- The intended interpretation as a typed model over `Fin` carriers. -/
def intended : Model where
  carrier n := Fin n
  atom k := (valEl k.src).trans (k.denote.trans (valEl k.tgt).symm)

/-- The intended model commutes with the intended interpretation through `valEl`. -/
theorem intended_eval {x y : Code} (e : Map x y) (p : Val intended.carrier x) :
    valEl y (intended.eval e p) = e.denote (valEl x p) := by
  induction e with
  | id x => rfl
  | atom k => exact Equiv.apply_symm_apply (valEl k.tgt) _
  | inv e ih =>
    show valEl _ ((intended.eval e).symm p) = e.denote.symm (valEl _ p)
    rw [Equiv.eq_symm_apply, ← ih, Equiv.apply_symm_apply]
  | comp e h ih1 ih2 =>
    show valEl _ (intended.eval h (intended.eval e p)) = h.denote (e.denote (valEl _ p))
    rw [ih2, ih1]
  | pair a b ih1 ih2 =>
    show (valEl _ (intended.eval a p.1), valEl _ (intended.eval b p.2)) =
      (a.denote (valEl _ p.1), b.denote (valEl _ p.2))
    rw [ih1, ih2]
  | either a b ih1 ih2 =>
    cases p with
    | inl p => exact congrArg Sum.inl (ih1 p)
    | inr p => exact congrArg Sum.inr (ih2 p)

/-- The intended model satisfies the reversal constraint. -/
theorem intended_reversal : Reversal intended :=
  ⟨fun _ _ => Equiv.ext fun _ => rfl, fun _ _ => Equiv.ext fun z => by cases z <;> rfl⟩

/-- The intended model respects `invsw`. -/
theorem intended_respects_invsw : RespectsLedger intended .invsw :=
  respectsLedger_invsw_of_reversal intended_reversal

/-! ## Refutations do not ascend -/

/-- The model `M` with the row of key `k` replaced by `g`. -/
def override (M : Model) (k : AtomKey)
    (g : Val M.carrier k.src ≃ Val M.carrier k.tgt) : Model where
  carrier := M.carrier
  atom k' := if h : k' = k then h ▸ g else M.atom k'

theorem override_atom_self (M : Model) (k : AtomKey)
    (g : Val M.carrier k.src ≃ Val M.carrier k.tgt) : (override M k g).atom k = g := by
  simp [override]

theorem override_atom_ne (M : Model) {k k' : AtomKey}
    (g : Val M.carrier k.src ≃ Val M.carrier k.tgt) (h : k' ≠ k) :
    (override M k g).atom k' = M.atom k' := by
  simp [override, h]

/-- Control 1, SP: `SwapProduct[Fin 2,Fin 3]; SwapProduct[Fin 3,Fin 2]`. -/
abbrev spPair : Map (.product (.fin 2) (.fin 3)) (.product (.fin 2) (.fin 3)) :=
  .comp (.atom (.swapProduct (.fin 2) (.fin 3))) (.atom (.swapProduct (.fin 3) (.fin 2)))

/-- The SP pair is an `invsw` identity. -/
theorem spPair_invsw : LedgerEq .invsw spPair (.id _) := .sp (by decide) _ _

/-- The transposition of the first coordinate of `Fin 2 × Fin 3`. -/
def twistFirst : Fin 2 × Fin 3 ≃ Fin 2 × Fin 3 :=
  Equiv.prodCongr (Equiv.swap 0 1) (Equiv.refl _)

/-- The intended model with the row of `SwapProduct[Fin 3,Fin 2]` followed by
`twistFirst`. -/
def spTwist : Model :=
  override intended (.swapProduct (.fin 3) (.fin 2))
    ((intended.atom (.swapProduct (.fin 3) (.fin 2))).trans twistFirst)

/-- The start point `(0, 0)` of the SP pair. -/
def spStart : Val spTwist.carrier (.product (.fin 2) (.fin 3)) := ((0, 0) : Fin 2 × Fin 3)

/-- The twisted model moves `(0, 0)` along the SP pair. -/
theorem spTwist_moves : spTwist.eval spPair spStart ≠ spStart := by
  intro h
  have h1 := congrArg (fun q : Fin 2 × Fin 3 => q.1) h
  revert h1
  decide

/-- Refutations do not ascend: a model that respects `structural` moves a point of a word
that is an `invsw` identity. -/
theorem refutation_does_not_ascend :
    ∃ (M : Model) (w : Map (.product (.fin 2) (.fin 3)) (.product (.fin 2) (.fin 3)))
      (p : Val M.carrier (.product (.fin 2) (.fin 3))),
      RespectsLedger M .structural ∧ M.eval w p ≠ p ∧ LedgerEq .invsw w (.id _) :=
  ⟨spTwist, spPair, spStart, (respectsLedger_structural spTwist),
    spTwist_moves, spPair_invsw⟩

/-- The SP pair is a structural nonidentity. -/
theorem spPair_not_structural : ¬ LedgerEq .structural spPair (.id _) :=
  refutation_descends (respectsLedger_structural spTwist) (Ledger.le_refl _) spPair spStart
    spTwist_moves

end Minerva.Affect.DependentCode.MapLedger

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Schema' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Schema

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Ledger' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Ledger

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Ledger.schemas' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Ledger.schemas

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Ledger.Has' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Ledger.Has

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Ledger.le' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Ledger.le

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Ledger.instLE' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Ledger.instLE

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Ledger.decLe' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Ledger.decLe

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Ledger.contains' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Ledger.contains

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Ledger.contains_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Ledger.contains_iff

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Ledger.le_refl' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Ledger.le_refl

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Ledger.le_trans' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Ledger.le_trans

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Ledger.le_antisymm' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Ledger.le_antisymm

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Ledger.structural_le' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Ledger.structural_le

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Ledger.le_invsw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Ledger.le_invsw

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Ledger.not_invsw_le_structural' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Ledger.not_invsw_le_structural

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Ledger.le_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Ledger.le_iff

/-- info: 'Minerva.Affect.DependentCode.MapLedger.LedgerEq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.LedgerEq

/-- info: 'Minerva.Affect.DependentCode.MapLedger.LedgerEq.of_strEq' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.LedgerEq.of_strEq

/-- info: 'Minerva.Affect.DependentCode.MapLedger.LedgerEq.refl' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.LedgerEq.refl

/-- info: 'Minerva.Affect.DependentCode.MapLedger.LedgerEq.equivalence' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.LedgerEq.equivalence

/-- info: 'Minerva.Affect.DependentCode.MapLedger.LedgerEq.instTrans' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.LedgerEq.instTrans

/-- info: 'Minerva.Affect.DependentCode.MapLedger.ledgerEq_structural_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.ledgerEq_structural_iff

/-- info: 'Minerva.Affect.DependentCode.MapLedger.LedgerEq.mono' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.LedgerEq.mono

/-- info: 'Minerva.Affect.DependentCode.MapLedger.LedgerEq.swapProduct_reverse' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.LedgerEq.swapProduct_reverse

/-- info: 'Minerva.Affect.DependentCode.MapLedger.LedgerEq.swapSum_reverse' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.LedgerEq.swapSum_reverse

/-- info: 'Minerva.Affect.DependentCode.MapLedger.ledgerEq_denote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.ledgerEq_denote

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Interp' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Interp

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Interp.Respects' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Interp.Respects

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Interp.Respects.anti' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Interp.Respects.anti

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Interp.refutation_descends' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Interp.refutation_descends

/-- info: 'Minerva.Affect.DependentCode.MapLedger.toInterp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.toInterp

/-- info: 'Minerva.Affect.DependentCode.MapLedger.RespectsLedger' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.RespectsLedger

/-- info: 'Minerva.Affect.DependentCode.MapLedger.respectsLedger_iff_toInterp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.respectsLedger_iff_toInterp

/-- info: 'Minerva.Affect.DependentCode.MapLedger.respectsLedger_structural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.respectsLedger_structural

/-- info: 'Minerva.Affect.DependentCode.MapLedger.RespectsLedger.anti' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.RespectsLedger.anti

/-- info: 'Minerva.Affect.DependentCode.MapLedger.refutation_descends' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.refutation_descends

/-- info: 'Minerva.Affect.DependentCode.MapLedger.refutation_valid_of_contains' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.refutation_valid_of_contains

/-- info: 'Minerva.Affect.DependentCode.MapLedger.equality_ascends' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.equality_ascends

/-- info: 'Minerva.Affect.DependentCode.MapLedger.equality_valid_of_contains' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.equality_valid_of_contains

/-- info: 'Minerva.Affect.DependentCode.MapLedger.Reversal' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.Reversal

/-- info: 'Minerva.Affect.DependentCode.MapLedger.respectsLedger_invsw_of_reversal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.respectsLedger_invsw_of_reversal

/-- info: 'Minerva.Affect.DependentCode.MapLedger.reversal_of_respectsLedger_invsw' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.reversal_of_respectsLedger_invsw

/-- info: 'Minerva.Affect.DependentCode.MapLedger.respectsLedger_invsw_iff_reversal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.respectsLedger_invsw_iff_reversal

/-- info: 'Minerva.Affect.DependentCode.MapLedger.valEl' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.valEl

/-- info: 'Minerva.Affect.DependentCode.MapLedger.intended' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.intended

/-- info: 'Minerva.Affect.DependentCode.MapLedger.intended_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.intended_eval

/-- info: 'Minerva.Affect.DependentCode.MapLedger.intended_reversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.intended_reversal

/-- info: 'Minerva.Affect.DependentCode.MapLedger.intended_respects_invsw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.intended_respects_invsw

/-- info: 'Minerva.Affect.DependentCode.MapLedger.override' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.override

/-- info: 'Minerva.Affect.DependentCode.MapLedger.override_atom_self' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.override_atom_self

/-- info: 'Minerva.Affect.DependentCode.MapLedger.override_atom_ne' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.override_atom_ne

/-- info: 'Minerva.Affect.DependentCode.MapLedger.spPair' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.spPair

/-- info: 'Minerva.Affect.DependentCode.MapLedger.spPair_invsw' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.spPair_invsw

/-- info: 'Minerva.Affect.DependentCode.MapLedger.twistFirst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.twistFirst

/-- info: 'Minerva.Affect.DependentCode.MapLedger.spTwist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.spTwist

/-- info: 'Minerva.Affect.DependentCode.MapLedger.spStart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.spStart

/-- info: 'Minerva.Affect.DependentCode.MapLedger.spTwist_moves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.spTwist_moves

/-- info: 'Minerva.Affect.DependentCode.MapLedger.refutation_does_not_ascend' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.refutation_does_not_ascend

/-- info: 'Minerva.Affect.DependentCode.MapLedger.spPair_not_structural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.MapLedger.spPair_not_structural
