import Minerva.Experiments.FutureEvidence.QuotientDemandGate

/-!
# Finite controls for transport of retiring receipt demand

Both leaves lie over the forced target terminal. Only the long branch visits
the middle world where the display is active. The short branch therefore has
no active predecessor from which a delayed challenger can be issued. A
second diamond has uniform pointwise equality despite incomplete backward
lifting. On an identity frame, two signed models agree on every pure tail
fibre and every same-world activation while their delayed gates differ.
-/

namespace Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples

open CategoryTheory
open MinervaOrder.FutureEvidence
open MinervaOrder.ResidualReindexing (UpLift DownLift)
open Minerva.Experiments.FutureEvidence.ReceiptDemandGate
open Minerva.Experiments.FutureEvidence.RetiredDemandGate

inductive Node where
  | root | demand | longLeaf | shortLeaf
  deriving DecidableEq

open Node

instance instFintypeNode : Fintype Node where
  elems := {root, demand, longLeaf, shortLeaf}
  complete s := by cases s <;> simp

private def coords : Node → Nat × Nat
  | root => (0, 0)
  | demand => (1, 0)
  | longLeaf => (2, 0)
  | shortLeaf => (0, 1)

instance instPartialOrderNode : PartialOrder Node := PartialOrder.lift coords (by
  intro s t
  cases s <;> cases t <;> decide)

instance instDecidableLENode (s t : Node) : Decidable (s ≤ t) := inferInstanceAs (Decidable (coords s ≤ coords t))
instance instDecidableLTNode (s t : Node) : Decidable (s < t) := decidable_of_iff (s ≤ t ∧ ¬ t ≤ s) lt_iff_le_not_ge.symm

private def label : Node → Fin 3
  | root => 0
  | demand => 1
  | longLeaf | shortLeaf => 2

def worldMap : Node →o Fin 3 where
  toFun := label
  monotone' := by intro s t; cases s <;> cases t <;> decide

/-- Root preservation, surjectivity and exact lifting of every target successor. -/
theorem rooted_surjective_back :
    (∀ s : Node, root ≤ s) ∧ worldMap root = 0 ∧
      Function.Surjective worldMap ∧ UpLift worldMap := by
  refine ⟨by decide, rfl, ?_, ?_⟩
  · change ∀ q : Fin 3, ∃ s : Node, worldMap s = q
    decide
  · unfold UpLift
    decide

/-- These actual source transitions give the long lift via the demand and the short direct lift. -/
theorem positive_lifts :
    root < demand ∧ demand < longLeaf ∧ root < shortLeaf ∧ ¬ demand ≤ shortLeaf ∧
      worldMap demand = 1 ∧ worldMap longLeaf = 2 ∧ worldMap shortLeaf = 2 := by decide

/-- The target predecessor supporting the active receipt has no lift below the short leaf. -/
theorem short_leaf_has_no_active_predecessor :
    ¬ ∃ s : Node, s ≤ shortLeaf ∧ worldMap s = 1 := by decide

private theorem middle_iff (s : Node) : worldMap s = 1 ↔ s = demand := by cases s <;> decide
private theorem after_demand (s : Node) : demand ≤ s → s = demand ∨ s = longLeaf := by cases s <;> decide
private theorem long_maximal (s : Node) : ¬ longLeaf < s := by cases s <;> decide
private theorem short_maximal (s : Node) : ¬ shortLeaf < s := by cases s <;> decide

theorem both_fibre_maximal : FibreMax worldMap longLeaf ∧ FibreMax worldMap shortLeaf :=
  ⟨fun s strict => (long_maximal s strict).elim, fun s strict => (short_maximal s strict).elim⟩

def receipts : Fin 3 ⥤ Type := (Functor.const _).obj Bool
def display : (Functor.const (Fin 3)).obj Unit ⟶ receipts :=
  (Functor.const _).map (↾fun _ : Unit => false)

def targetDemand : PureDemand display (ReturnDisplay.tail receipts) := fun {q} _ _ => q = 1
abbrev sourceReceipts := worldMap.toFunctor ⋙ receipts
abbrev sourceDisplay := pullDisplay worldMap display
def sourceDemand : PureDemand sourceDisplay (ReturnDisplay.tail sourceReceipts) :=
  fun {s} x δ => targetDemand (c := worldMap s) x δ

abbrev targetGate : Set (Fin 3) := delayedForcedGate display (ReturnDisplay.negative receipts) targetDemand
abbrev sourceGate : Set Node := delayedForcedGate sourceDisplay (ReturnDisplay.negative sourceReceipts) sourceDemand

/-- Literal pullback preserves activation of the actual delayed pair in both directions. -/
theorem reindexes_delayed_activation :
    ProjectsActivation worldMap display (ReturnDisplay.negative receipts) targetDemand
      (ReturnDisplay.negative sourceReceipts) sourceDemand ∧
    LiftsActivation worldMap display (ReturnDisplay.negative receipts) targetDemand
      (ReturnDisplay.negative sourceReceipts) sourceDemand :=
  ⟨fun _ _ _ _ _ _ ⟨_, on⟩ => ⟨PUnit.unit, on⟩,
   fun _ _ _ _ _ _ _ ⟨_, on⟩ => ⟨PUnit.unit, on⟩⟩

theorem target_gate : targetGate = {2} := by
  ext t
  constructor
  · rintro ⟨d, k, x, b, fragile, _, _⟩
    apply Set.mem_singleton_iff.mpr
    by_contra early
    have strict : t < 2 := lt_of_le_of_ne (Fin.le_last t) early
    exact fragile.1 (fragile.2 2 (homOfLE strict.le) strict)
  · intro last
    obtain rfl : t = 2 := Set.mem_singleton_iff.mp last
    refine ⟨1, homOfLE (by decide), (), true, ⟨Bool.false_ne_true, ?_⟩, PUnit.unit, rfl⟩
    intro e _ strict
    exact ((not_lt_of_ge (Fin.le_last e)) strict).elim

theorem source_gate : sourceGate = {longLeaf} := by
  ext s
  constructor
  · rintro ⟨d, k, x, b, fragile, _, on⟩
    change worldMap d = 1 at on
    obtain rfl : d = demand := (middle_iff d).mp on
    rcases after_demand s (leOfHom k) with rfl | rfl
    · exact (fragile.1 (fragile.2 longLeaf (homOfLE (by decide)) (by decide))).elim
    · exact Set.mem_singleton _
  · intro last
    obtain rfl : s = longLeaf := Set.mem_singleton_iff.mp last
    refine ⟨demand, homOfLE (by decide), (), true, ⟨Bool.false_ne_true, ?_⟩, PUnit.unit, rfl⟩
    intro e _ strict
    exact (long_maximal e strict).elim

/-- The maximal short-branch representative lies in the filtered inverse image and misses the source gate. -/
theorem short_branch_witness :
    shortLeaf ∈ (worldMap ⁻¹' targetGate) ∩ {s | FibreMax worldMap s} ∧ shortLeaf ∉ sourceGate := by
  refine ⟨⟨?_, both_fibre_maximal.2⟩, ?_⟩
  · rw [target_gate]
    exact Set.mem_singleton _
  · rw [source_gate, Set.mem_singleton_iff]
    decide

theorem filtered_inverse_image_fails :
    sourceGate ≠ (worldMap ⁻¹' targetGate) ∩ {s | FibreMax worldMap s} :=
  fun same => short_branch_witness.2 (same ▸ short_branch_witness.1)

theorem strict_inclusion :
    sourceGate ⊂ (worldMap ⁻¹' targetGate) ∩ {s | FibreMax worldMap s} := by
  apply lt_of_le_of_ne _ filtered_inverse_image_fails
  intro s hs
  rw [source_gate, Set.mem_singleton_iff] at hs
  subst s
  exact ⟨target_gate ▸ Set.mem_singleton _, both_fibre_maximal.1⟩

/-- The map has exact image transport for all finite unit-tail tests, while a maximal
representative misses an ordered lift. -/
theorem image_exact_and_point_inexact : ImageExact worldMap ∧ ¬PointExact worldMap := by
  have mapFacts := rooted_surjective_back
  refine ⟨(imageExact_iff_upLift worldMap mapFacts.2.2.1).mpr mapFacts.2.2.2, ?_⟩
  intro allPoints
  have past := ((pointExact_iff worldMap).mp allPoints).2
  exact short_leaf_has_no_active_predecessor (past shortLeaf both_fibre_maximal.2 1 (by decide))

/-- The top and its short predecessor have the same image, so the predecessor
is not maximal in its fibre and can lack a lift of the middle target world. -/
def diamondMap : Bool × Bool →o Fin 3 where
  toFun p := if p.2 then 2 else if p.1 then 1 else 0
  monotone' := by decide

theorem diamond_full_past_unnecessary :
    Function.Surjective diamondMap ∧ UpLift diamondMap ∧ BackAtMax diamondMap ∧
      ¬DownLift diamondMap ∧ PointExact diamondMap := by
  have forward : UpLift diamondMap := by unfold UpLift; decide
  have past : BackAtMax diamondMap := by
    letI (a b : Bool × Bool) : Decidable (a < b) :=
      decidable_of_iff (a ≤ b ∧ ¬ b ≤ a) lt_iff_le_not_ge.symm
    unfold BackAtMax FibreMax
    decide
  refine ⟨?_, forward, past, ?_, (pointExact_iff diamondMap).mpr ⟨forward, past⟩⟩
  · change ∀ q : Fin 3, ∃ s : Bool × Bool, diamondMap s = q
    decide
  · intro full
    have missing : ¬ ∃ s : Bool × Bool, s ≤ (false, true) ∧ diamondMap s = 1 := by decide
    exact missing (full (p := (false, true)) (q := 1) (by decide))

/-- The downset probe can force a target strictly before its terminal world. -/
theorem nonterminal_probe :
    unitGate (probeDisplay (2 : Fin 4)) (onlyAt (1 : Fin 4)) = {(2 : Fin 4)} ∧
      (2 : Fin 4) < 3 :=
  ⟨probe_target_gate _ _ (by decide), by decide⟩

namespace IdentityTail

open Minerva.Experiments.FutureEvidence.ReceiptDemandGate.LapsedDemand (World values step)
open MinervaOrder.FutureEvidence.Refinement (NegativeTail NegativeMap)

/-- Both models test the current row at root zero. Only the stronger model tests
the later row there. At the terminal root every profile admits a tail. -/
private def Allowed (auditLater : Prop) {c : World} (R : Behavior values c) : Prop :=
  ∀ (e : World) (g : c ⟶ e), c = 0 → (auditLater ∨ e = 0) → (R.app g).card ≤ 1

private theorem allowed_move {auditLater : Prop} {c d : World} {R : Behavior values c}
    {T : Behavior values d} (k : c ⟶ d) (sub : T.Included (R.restrict k)) (ok : Allowed auditLater R) :
    Allowed auditLater T := by
  intro e g zero checked
  have root : c = 0 := le_antisymm (zero ▸ leOfHom k) (Fin.zero_le _)
  exact (Finset.card_le_card (sub e g)).trans (ok e (k ≫ g) root checked)

def tails (auditLater : Prop) : (diagram values).Elements ⥤ Type where
  obj y := PLift (Allowed auditLater y.2)
  map {x y} k := ↾fun ok => ⟨allowed_move k.val (by
    intro e g v member
    exact (congrArg (fun R : Behavior values y.1 => v ∈ R.app g) k.property).mpr member) ok.down⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def negative (auditLater : Prop) : NegativeTail (tails auditLater) where
  restriction := {
    app p := ↾fun ok => ⟨fun e g zero check => (Finset.card_le_card (p.2.included e g)).trans
      (ok.down e g zero check)⟩
    naturality _ _ _ := rfl }
  identity _ _ _ := rfl
  composition _ _ _ := rfl

def auditForget : NegativeMap (negative True) (negative False) where
  map := {
    app _ := ↾fun ok => ⟨fun e g zero _ => ok.down e g zero (Or.inl trivial)⟩
    naturality _ _ _ := rfl }
  preserves := rfl

def rootDemand (auditLater : Prop) : PureDemand LapsedDemand.display (tails auditLater) := fun {c} _ _ => c = 0

abbrev gate (auditLater : Prop) : Set World := delayedForcedGate LapsedDemand.display (negative auditLater) (rootDemand auditLater)

private def pureTail (auditLater : Prop) {c : World} (a : values.obj c) :
    (tails auditLater).obj ⟨c, Behavior.pure a⟩ :=
  ⟨fun e g _ _ => DiscardChart.thin_pure a e g⟩

def pureEquiv {c : World} (a : values.obj c) :
    (tails False).obj ⟨c, Behavior.pure a⟩ ≃ (tails True).obj ⟨c, Behavior.pure a⟩ where
  toFun _ := pureTail True a
  invFun _ := pureTail False a
  left_inv _ := rfl
  right_inv _ := rfl

private theorem bornValues {d t : World} (k : d ⟶ t) (a : values.obj d) (b : values.obj t) :
    a ∈ (delayedPair k a b).app k ∧ b ∈ (delayedPair k a b).app k :=
  ⟨(mem_delayedPair _ _ _ _ _).mpr (Or.inl rfl),
    (mem_delayedPair _ _ _ _ _).mpr (Or.inr ⟨𝟙 t, rfl⟩)⟩

theorem same_world_activation (c : World) (x : Unit) (b : values.obj c) :
    DelayedActive LapsedDemand.display (negative False) (rootDemand False) (𝟙 c) x b ↔
      DelayedActive LapsedDemand.display (negative True) (rootDemand True) (𝟙 c) x b := by
  constructor
  · rintro ⟨δ, on⟩
    change c = 0 at on
    have thin := δ.down c (𝟙 c) on (Or.inr on)
    obtain ⟨ha, hb⟩ := bornValues (𝟙 c) (LapsedDemand.display.app c x) b
    obtain rfl : b = LapsedDemand.display.app c x := Finset.card_le_one.mp thin _ hb _ ha
    refine ⟨⟨?_⟩, on⟩
    intro e g _ _
    have unique (v : values.obj e) (hv : v ∈ (delayedPair (𝟙 c) (LapsedDemand.display.app c x) (LapsedDemand.display.app c x)).app g) :
        v = LapsedDemand.display.app c x := by
      rcases (mem_delayedPair _ _ _ _ _).mp hv with eq | ⟨_, eq⟩ <;> exact eq
    exact Finset.card_le_one.mpr fun v hv w hw => (unique v hv).trans (unique w hw).symm
  · rintro ⟨δ, on⟩
    exact ⟨auditForget.map.app _ δ, on⟩

theorem later_audit_gate : gate True = ∅ := by
  apply Set.Subset.antisymm _ (Set.empty_subset _)
  rintro t ⟨d, k, x, b, fragile, δ, on⟩
  change d = 0 at on
  obtain ⟨ha, hb⟩ := bornValues k (LapsedDemand.display.app d x) b
  exact (fragile.1 (Finset.card_le_one.mp (δ.down t k on (Or.inl trivial)) _ ha _ hb)).elim

theorem current_audit_gate : gate False = {1} := by
  ext t
  constructor
  · rintro ⟨d, k, x, b, fragile, δ, on⟩
    change t = 1
    by_contra early
    exact fragile.1 (fragile.2 1 (homOfLE (Fin.le_last t)) (lt_of_le_of_ne (Fin.le_last t) early))
  · intro last
    obtain rfl : t = 1 := Set.mem_singleton_iff.mp last
    refine ⟨0, step, (), true, ⟨Bool.false_ne_true, fun e _ strict => ((not_lt_of_ge (Fin.le_last e)) strict).elim⟩,
      ⟨?_⟩, rfl⟩
    intro e g _ checked
    obtain rfl : e = 0 := checked.resolve_left id
    have unique (v : Bool) (hv : v ∈ (delayedPair (A := values) step false true).app g) : v = false := by
      rcases (mem_delayedPair _ _ _ _ _).mp hv with eq | ⟨h, _⟩
      · exact eq
      · exact ((by decide : ¬ (1 : World) ≤ 0) (leOfHom h)).elim
    exact Finset.card_le_one.mpr fun v hv w hw => (unique v hv).trans (unique w hw).symm

end IdentityTail

end Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.Node' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.Node

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.instFintypeNode' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.instFintypeNode

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.instPartialOrderNode' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.instPartialOrderNode

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.instDecidableLENode' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.instDecidableLENode

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.instDecidableLTNode' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.instDecidableLTNode

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.worldMap' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.worldMap

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.rooted_surjective_back' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.rooted_surjective_back

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.positive_lifts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.positive_lifts

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.short_leaf_has_no_active_predecessor' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.short_leaf_has_no_active_predecessor

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.both_fibre_maximal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.both_fibre_maximal

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.receipts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.receipts

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.display' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.display

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.targetDemand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.targetDemand

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.sourceReceipts' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.sourceReceipts

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.sourceDisplay' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.sourceDisplay

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.sourceDemand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.sourceDemand

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.targetGate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.targetGate

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.sourceGate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.sourceGate

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.reindexes_delayed_activation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.reindexes_delayed_activation

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.target_gate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.target_gate

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.source_gate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.source_gate

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.short_branch_witness' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.short_branch_witness

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.filtered_inverse_image_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.filtered_inverse_image_fails

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.strict_inclusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.strict_inclusion

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.image_exact_and_point_inexact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.image_exact_and_point_inexact

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.diamondMap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.diamondMap

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.diamond_full_past_unnecessary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.diamond_full_past_unnecessary

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.nonterminal_probe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.nonterminal_probe

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.IdentityTail.tails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.IdentityTail.tails

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.IdentityTail.negative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.IdentityTail.negative

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.IdentityTail.auditForget' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.IdentityTail.auditForget

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.IdentityTail.rootDemand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.IdentityTail.rootDemand

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.IdentityTail.gate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.IdentityTail.gate

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.IdentityTail.pureEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.IdentityTail.pureEquiv

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.IdentityTail.same_world_activation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.IdentityTail.same_world_activation

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.IdentityTail.later_audit_gate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.IdentityTail.later_audit_gate

/-- info: 'Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.IdentityTail.current_audit_gate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.QuotientDemandGate.Examples.IdentityTail.current_audit_gate
