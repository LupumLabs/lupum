import Minerva.Experiments.FutureEvidence.FutureEvidenceGateSource

/-!
# Signed receipt result of the finite gated source bind

A receipt is indexed by an actual displayed return, its native profile and
the capture carried by its negative tail. The source supplies the producer
and all continuation cells. Its signed result is the native dependent
extension at a receipt motive with two distinct arities.
-/

namespace Minerva.Experiments.FutureEvidence.GateSource

open CategoryTheory
open MinervaOrder
open MinervaOrder.FutureEvidence
open MinervaOrder.RestrictedEvidence.Examples (World step)
open FunctorToTypesSlice RestrictedEvidence Refinement
open ThinStage GateSeparation DependentExtension

private theorem atDisplay {d : World} (a : output.obj d) : d = 1 := by
  rcases world_cases d with rfl | rfl
  · exact Empty.elim a
  · rfl

def displayedKind {d : World} (a : output.obj d) : Kind :=
  cast (congrArg output.obj (atDisplay a)) a

private theorem terminalIndex_eq {D : World ⥤ Type} {x y : D.Elements} (f : x ⟶ y)
    (hx : x.1 = 1) : x = y := by
  obtain ⟨d, x⟩ := x
  obtain ⟨e, y⟩ := y
  change d = 1 at hx
  subst d
  have hy : e = 1 := top_of_arrow f.val
  subst e
  have arrow : f.val = 𝟙 (1 : World) := Subsingleton.elim _ _
  have same := f.property
  rw [arrow, Functor.map_id_apply] at same
  cases same
  rfl

abbrev CaptureTail : (MinervaOrder.FutureEvidence.diagram output).Elements ⥤ Type :=
  CategoryOfElements.π _ ⋙ (Functor.const World).obj Bool

def captureNegative : NegativeTail CaptureTail :=
  NegativeTail.constant ((Functor.const World).obj Bool)

abbrev ReceiptTail := GateSigned.gatedTail gate CaptureTail

def receiptNegative : NegativeTail ReceiptTail :=
  GateSigned.gatedNegative gate captureNegative

abbrev ReceiptPoint := (totalFunctor ReceiptTail).Elements

def receiptPoint (d : World) (R : Behavior output d) (bit : Bool) (admissible : GateThin gate R) :
    ReceiptPoint := ⟨d, ⟨R, ⟨bit, admissible⟩⟩⟩

private theorem pointData_ext {d : World} {x y : (totalFunctor ReceiptTail).obj d}
    (profile : x.1 = y.1) (capture : x.2.val = y.2.val) : x = y := by
  obtain ⟨R, r⟩ := x
  obtain ⟨S, s⟩ := y
  change R = S at profile
  subst S
  exact Sigma.ext rfl (heq_of_eq (Subtype.ext capture))

/-- The profile must be exactly the displayed return. The ordered entries
also carry the display's arity and the capture from the actual tail. -/
structure Receipt (x : ReceiptPoint) where
  displayed : output.obj x.1
  profile : x.2.1 = Behavior.pure displayed
  entries : Entries (displayedKind displayed) x.2.2.val

def Receipt.ordered {x : ReceiptPoint} (r : Receipt x) : List Bool :=
  r.entries.ordered

private def Receipt.move {x y : ReceiptPoint} (same : x = y) (r : Receipt x) : Receipt y :=
  cast (congrArg Receipt same) r

private theorem Receipt.move_heq {x y : ReceiptPoint} (same : x = y) (r : Receipt x) :
    r.move same ≍ r := by
  subst y
  rfl

private theorem Receipt.move_comp {x y z : ReceiptPoint} (r : Receipt x) (f : x = y)
    (g : y = z) (h : x = z) : (r.move f).move g = r.move h := by
  subst y z
  rfl

/-- With a displayed witness, the only ordinary world transport is within the
terminal display world. It preserves the entire indexed receipt. -/
def receiptFamily : ReceiptPoint ⥤ Type where
  obj := Receipt
  map f := ↾fun r => r.move (terminalIndex_eq f (atDisplay r.displayed))
  map_id x := by
    apply ConcreteCategory.hom_ext
    intro r
    exact eq_of_heq (r.move_heq (terminalIndex_eq (𝟙 x) (atDisplay r.displayed)))
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro r
    let first := terminalIndex_eq f (atDisplay r.displayed)
    let last := terminalIndex_eq g (atDisplay (r.move first).displayed)
    exact (r.move_comp first last (terminalIndex_eq (f ≫ g) (atDisplay r.displayed))).symm

private theorem endpoints_eq (x : (tailContext ReceiptTail).Elements)
    (r : Receipt ((CategoryOfElements.map (smallerTail ReceiptTail receiptNegative)).obj x)) :
    (CategoryOfElements.map (smallerTail ReceiptTail receiptNegative)).obj x =
      (CategoryOfElements.map (largerTail ReceiptTail)).obj x := by
  change receiptPoint x.1 x.2.1.lower x.2.2.val _ =
    receiptPoint x.1 x.2.1.upper x.2.2.val _
  have lower : x.2.1.lower = Behavior.pure r.displayed := r.profile
  have member : r.displayed ∈ x.2.1.lower.app (𝟙 x.1) := by
    erw [lower, Behavior.pure_current]
    exact Finset.mem_singleton_self _
  have safe := safe_of_separates gate_separates x.2.2.property
  have upper : x.2.1.upper = Behavior.pure r.displayed :=
    safe.eq_pure r.displayed (x.2.1.included x.1 (𝟙 x.1) member)
  exact Sigma.ext rfl (heq_of_eq (pointData_ext (lower.trans upper.symm) rfl))

/-- Gate separation ensures that positive transport keeps the displayed
profile with the same capture, so the exact receipt moves forward. -/
def receiptTransport : PositiveValueTransport receiptNegative receiptFamily where
  app x := ↾fun r => r.move (endpoints_eq x r)
  naturality x y f := by
    apply ConcreteCategory.hom_ext
    intro r
    let lower := (CategoryOfElements.map (smallerTail ReceiptTail receiptNegative)).map f
    let upper := (CategoryOfElements.map (largerTail ReceiptTail)).map f
    let forward := terminalIndex_eq lower (atDisplay r.displayed)
    let refineAtSource := endpoints_eq x r
    let finishLower := endpoints_eq y (r.move forward)
    let finishUpper := terminalIndex_eq upper (atDisplay (r.move refineAtSource).displayed)
    exact (r.move_comp forward finishLower (forward.trans finishLower)).trans
      (r.move_comp refineAtSource finishUpper (forward.trans finishLower)).symm

private theorem reindex_cast_heq {D : World ⥤ Type} {f g : D ⟶ totalFunctor ReceiptTail}
    (same : f = g) (x : D.Elements) (r : (reindex f receiptFamily).obj x) :
    ((eqToHom (congrArg (fun h => reindex h receiptFamily) same)).app x r) ≍ r := by
  subst g
  rfl

private theorem receiptTransport_heq (x : (tailContext ReceiptTail).Elements)
    (r : (reindex (smallerTail ReceiptTail receiptNegative) receiptFamily).obj x) :
    receiptTransport.app x r ≍ r :=
  r.move_heq (endpoints_eq x r)

def receiptPositive : PositiveValueFamily receiptNegative receiptFamily where
  transport := receiptTransport
  identity := (PositiveValueTransport.identity_apply_iff _).mpr
    (fun x r => receiptTransport_heq ((CategoryOfElements.map (diagonalTail ReceiptTail)).obj x) r)
  composition := by
    apply (PositiveValueTransport.composition_apply_iff _).mpr
    intro x r
    let first := (CategoryOfElements.map (firstTail ReceiptTail receiptNegative)).obj x
    let last := (CategoryOfElements.map (lastTail ReceiptTail)).obj x
    let combined := (CategoryOfElements.map (compositeTail ReceiptTail)).obj x
    let same := chainTail_lower ReceiptTail receiptNegative
    let moved := (eqToHom (congrArg (fun h => reindex h receiptFamily) same)).app x r
    exact eq_of_heq (((receiptTransport_heq last (receiptTransport.app first r)).trans
      (receiptTransport_heq first r)).trans
      ((receiptTransport_heq combined moved).trans (reindex_cast_heq same x r)).symm)

noncomputable abbrev receiptMotive := receiptPositive.free

def pureReceipt (x : (singletonContext ReceiptTail).Elements) :
    Receipt ((CategoryOfElements.map (unitLift ReceiptTail)).obj x) :=
  ⟨x.2.1, rfl, (displayedKind x.2.1).entries x.2.2.val⟩

/-- The body constructs the receipt at the actual singleton and tail. -/
def receiptValues : Section (reindex (unitLift ReceiptTail) receiptFamily) where
  app x := ↾fun _ => pureReceipt x
  naturality x y f := by
    apply ConcreteCategory.hom_ext
    intro t
    have same : x = y := terminalIndex_eq f (atDisplay x.2.1)
    subst y
    have arrow : f = 𝟙 x := Subtype.ext (Subsingleton.elim _ _)
    subst f
    change pureReceipt x =
      (reindex (unitLift ReceiptTail) receiptFamily).map (𝟙 x) (pureReceipt x)
    rw [Functor.map_id_apply]

noncomputable def receiptBody : Body (monad.free.obj receiptFamily) :=
  receiptValues ≫ Functor.whiskerLeft (CategoryOfElements.map (unitLift ReceiptTail)) (unit receiptFamily)

noncomputable def signedReceipt : Section (MinervaOrder.FutureEvidence.diagram receiptFamily) :=
  DependentExtension.extend receiptMotive receiptBody

theorem signedReceipt_pure (x : (singletonContext ReceiptTail).Elements) :
    signedReceipt.app ((CategoryOfElements.map (unitLift ReceiptTail)).obj x) PUnit.unit =
      Behavior.pure (B := receiptFamily) (pureReceipt x) := by
  exact congrArg (fun s => s.app x PUnit.unit) (DependentExtension.unit_law receiptMotive receiptBody)

namespace Source.Checked

noncomputable def rootPoint {s : Source} (p : Checked s) (bit : Bool) : ReceiptPoint :=
  receiptPoint 0 (denote s.bind) bit p.bind_gate

/-- The signed reading is evaluated on the profile produced by the source bind. -/
noncomputable def bindReceipt {s : Source} (p : Checked s) (bit : Bool) :
    Behavior receiptFamily (p.rootPoint bit) :=
  signedReceipt.app (p.rootPoint bit) PUnit.unit

noncomputable def producerPoint {s : Source} (p : Checked s) (bit : Bool) :
    (totalFunctor (GateSigned.gatedTail gate (reindex (Safety.kleisli p.kernel) CaptureTail))).Elements :=
  ⟨0, ⟨denote s.producer, ⟨bit, p.producer_gate⟩⟩⟩

/-- The source table's native comparison reaches exactly the source result
profile and keeps the actual capture. -/
theorem comparison_point {s : Source} (p : Checked s) (bit : Bool) :
    let h := GateSigned.kleisliComparison gate p.kernel captureNegative p.kernel_gate
    ((CategoryOfElements.map (totalNatTrans h.map ≫ KleisliRefinement.lift p.kernel ReceiptTail)).obj
      (p.producerPoint bit)) = p.rootPoint bit := by
  exact Sigma.ext rfl (heq_of_eq (pointData_ext p.denote_bind.symm rfl))

private theorem section_at_eq_heq {D : ReceiptPoint ⥤ Type} (valueSection : Section D)
    {x y : ReceiptPoint} (same : x = y) : valueSection.app x PUnit.unit ≍ valueSection.app y PUnit.unit := by
  subst y
  rfl

/-- Native reassociation at the actual source producer, with its elaborated
kernel and indexed receipt body. -/
theorem bindReceipt_composition {s : Source} (p : Checked s) (bit : Bool) :
    let h := GateSigned.kleisliComparison gate p.kernel captureNegative p.kernel_gate
    (DependentExtension.extend (h.positiveFamily (KleisliRefinement.positiveFamily p.kernel receiptMotive))
      (TailSubstitution.body h (NestedExtension.body p.kernel signedReceipt))).app
        (p.producerPoint bit) PUnit.unit ≍ p.bindReceipt bit := by
  dsimp only
  let same := GateSigned.kleisliComposition gate p.kernel p.kernel_gate receiptMotive receiptBody
  refine (heq_of_eq (congrArg (fun valueSection => valueSection.app (p.producerPoint bit) PUnit.unit) same)).trans ?_
  have index := p.comparison_point bit
  change signedReceipt.app _ PUnit.unit ≍ signedReceipt.app _ PUnit.unit
  exact section_at_eq_heq signedReceipt index

/-- At the root the receipt family is empty, even when there are early producer
alternatives. -/
theorem bindReceipt_root_empty {s : Source} (p : Checked s) (bit : Bool) :
    (p.bindReceipt bit).app (𝟙 (p.rootPoint bit)) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro r _
  exact Empty.elim r.displayed

def displayedPoint (kind : Kind) (bit : Bool) : (singletonContext ReceiptTail).Elements :=
  ⟨1, ⟨kind, ⟨bit, GateThin.pure kind⟩⟩⟩

noncomputable def displayArrow {s : Source} (p : Checked s) (kind : Kind) (bit : Bool)
    (member : kind ∈ s.lateOutputs) :
    p.rootPoint bit ⟶ (CategoryOfElements.map (unitLift ReceiptTail)).obj (displayedPoint kind bit) :=
  CategoryOfElements.homMk _ _ step (pointData_ext (p.bind_pure kind member) rfl)

theorem bindReceipt_display {s : Source} (p : Checked s) (kind : Kind) (bit : Bool)
    (member : kind ∈ s.lateOutputs) :
    (p.bindReceipt bit).app (p.displayArrow kind bit member) = {pureReceipt (displayedPoint kind bit)} := by
  have natural := signedReceipt.naturality_apply (p.displayArrow kind bit member) PUnit.unit
  change signedReceipt.app _ PUnit.unit =
    (p.bindReceipt bit).restrict (p.displayArrow kind bit member) at natural
  rw [← DiscardChart.restrict_current, ← natural, signedReceipt_pure, Behavior.pure_current]
  rfl

theorem bindReceipt_ordered {s : Source} (p : Checked s) (kind : Kind) (bit : Bool)
    (member : kind ∈ s.lateOutputs) :
    ((p.bindReceipt bit).app (p.displayArrow kind bit member)).image Receipt.ordered =
      {kind.receiptEntries bit} := by
  rw [bindReceipt_display]
  erw [Finset.image_singleton]
  cases kind <;> rfl

theorem observation_iff_native {s : Source} (p : Checked s) (kind : Kind) (bit : Bool)
    (entries : List Bool) (member : kind ∈ s.lateOutputs) :
    s.acceptObservation kind bit entries = true ↔
      ((p.bindReceipt bit).app (p.displayArrow kind bit member)).image Receipt.ordered = {entries} := by
  rw [s.acceptObservation_iff, p.bindReceipt_ordered]
  simp [p.formed, p.outputs_eq_singleton kind member, eq_comm]

end Source.Checked

/-- Form the source bind and run its native signed result in the actual capture. -/
noncomputable def Source.checkedBind (s : Source) (bit : Bool) :
    Option (Σ p : s.Checked, Behavior receiptFamily (p.rootPoint bit)) :=
  s.admit.map (fun p => ⟨p, p.bindReceipt bit⟩)

theorem Source.checkedBind_none_iff (s : Source) (bit : Bool) :
    s.checkedBind bit = none ↔ s.accept = false := by
  by_cases h : s.Admitted <;> simp [Source.checkedBind, Source.admit, Source.accept, h]

theorem Source.checkedBind_some (s : Source) (bit : Bool) (accepted : s.accept = true) :
    let p : s.Checked := ⟨(s.accept_iff.mp accepted)⟩
    s.checkedBind bit = some ⟨p, p.bindReceipt bit⟩ := by
  simp [Source.checkedBind, Source.admit, s.accept_iff.mp accepted]

/-- A successful ordered observation is exactly the readout of the signed
source bind. The proof constructs the admitted kernel from the source test. -/
theorem accepted_ordered_receipt (s : Source) (kind : Kind) (bit : Bool) (entries : List Bool)
    (accepted : s.acceptObservation kind bit entries = true) :
    let evidence := (s.acceptObservation_iff kind bit entries).mp accepted
    let p : s.Checked := ⟨evidence.1⟩
    let member : kind ∈ s.lateOutputs := evidence.2.1 ▸ Finset.mem_singleton_self _
    ((p.bindReceipt bit).app (p.displayArrow kind bit member)).image Receipt.ordered = {entries} := by
  dsimp only
  rw [Source.Checked.bindReceipt_ordered, ((s.acceptObservation_iff kind bit entries).mp accepted).2.2]

end Minerva.Experiments.FutureEvidence.GateSource

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Source.checkedBind_some' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Source.checkedBind_some

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Source.Checked.bindReceipt_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Source.Checked.bindReceipt_composition

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.Source.Checked.observation_iff_native' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.Source.Checked.observation_iff_native

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.accepted_ordered_receipt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.accepted_ordered_receipt
