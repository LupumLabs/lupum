import Minerva.Affect.DependentCode.SharedSourceNavigation
import Minerva.Affect.DependentCode.NestedSuppliedOwnerHeadRewrites

/-! Two fixed presentations of one supplied source admit endpoint normalization.
The finite stage language records only this head action and its inverse. -/

namespace Minerva.Affect.DependentCode.SharedSource.LayoutComposition

open Nested
open Minerva.Affect.ScheduleBank

set_option backward.isDefEq.respectTransparency false

variable {ctx : Context} {code : Nested.Code} {formed : Nested.Formed ctx code}
  {snapshot : LawfulPackets ctx}

def presentation (supplied : Supplied formed snapshot) : Bool → Supplied formed snapshot
  | false => supplied
  | true => reassociateSupplied supplied

abbrev CutToken (supplied : Supplied formed snapshot) (layout : Bool) (depth : Nat) :=
  ((presentation supplied layout).take depth).Token

def anchor (supplied : Supplied formed snapshot) :
    (layout : Bool) → (depth : Nat) → (supplied.take depth).Token ≃ CutToken supplied layout depth
  | false, _ => Equiv.refl _
  | true, depth => (reassociateTransport supplied).cutEquiv depth

def endpoint (supplied : Supplied formed snapshot) (first last : Bool) (depth : Nat) :
    CutToken supplied first depth ≃ CutToken supplied last depth :=
  (anchor supplied first depth).symm.trans (anchor supplied last depth)

def headTurn (supplied : Supplied formed snapshot) :
    (first : Bool) → (depth : Nat) → CutToken supplied first depth ≃ CutToken supplied (!first) depth
  | false, depth => (reassociateTransport supplied).cutEquiv depth
  | true, depth => ((reassociateTransport supplied).cutEquiv depth).symm

theorem endpoint_identity (supplied : Supplied formed snapshot) (layout : Bool) (depth : Nat) :
    endpoint supplied layout layout depth = Equiv.refl _ := by
  ext token
  simp [endpoint]

theorem endpoint_composition (supplied : Supplied formed snapshot) (first middle last : Bool)
    (depth : Nat) :
    (endpoint supplied first middle depth).trans (endpoint supplied middle last depth) =
      endpoint supplied first last depth := by
  ext token
  simp [endpoint]

theorem endpoint_inverse (supplied : Supplied formed snapshot) (first last : Bool) (depth : Nat) :
    (endpoint supplied first last depth).symm = endpoint supplied last first depth := by
  ext token
  rfl

theorem endpoint_headTurn (supplied : Supplied formed snapshot) (first : Bool) (depth : Nat) :
    endpoint supplied first (!first) depth = headTurn supplied first depth := by
  cases first <;> ext token <;> rfl

private theorem inverse_bank {α β : Type} (equivalence : α ≃ β) (left : Bank α) (right : Bank β)
    (same : Bank.map equivalence left = right) : Bank.map equivalence.symm right = left := by
  rw [← same, Bank.map_map]
  have inverse : equivalence.symm ∘ equivalence = id := funext equivalence.symm_apply_apply
  rw [inverse, Bank.map_id]

theorem anchor_bank (supplied : Supplied formed snapshot) (layout : Bool) (depth : Nat) :
    Bank.map (anchor supplied layout depth) (supplied.take depth).bank =
      ((presentation supplied layout).take depth).bank := by
  cases layout with
  | false => exact Bank.map_id _
  | true => exact (reassociateTransport supplied).cut_bank depth

theorem anchor_final (supplied : Supplied formed snapshot) (layout : Bool) (depth : Nat)
    (token : (supplied.take depth).Token) :
    ((presentation supplied layout).take depth).final (anchor supplied layout depth token) =
      (supplied.take depth).final token := by
  cases layout with
  | false => rfl
  | true => exact (reassociateTransport supplied).cut_final depth token

theorem anchor_restrict (supplied : Supplied formed snapshot) (layout : Bool)
    {first last : Nat} (bound : first ≤ last) (token : (supplied.take last).Token) :
    (presentation supplied layout).restrictCut first last bound (anchor supplied layout last token) =
      anchor supplied layout first (supplied.restrictCut first last bound token) := by
  cases layout with
  | false => rfl
  | true => exact (reassociateTransport supplied).naturality bound token

theorem anchor_release (supplied : Supplied formed snapshot) (layout : Bool) (depth : Nat)
    (token : (supplied.take depth).Token) :
    ((presentation supplied layout).take depth).release (anchor supplied layout depth token) =
      (supplied.take depth).release token := by
  cases layout with
  | false => rfl
  | true => exact (reassociateTransport supplied).cut_release depth token

theorem endpoint_bank (supplied : Supplied formed snapshot) (first last : Bool) (depth : Nat) :
    Bank.map (endpoint supplied first last depth) ((presentation supplied first).take depth).bank =
      ((presentation supplied last).take depth).bank := by
  change Bank.map (anchor supplied last depth ∘ (anchor supplied first depth).symm) _ = _
  rw [← Bank.map_map, inverse_bank _ _ _ (anchor_bank supplied first depth)]
  exact anchor_bank supplied last depth

theorem endpoint_query (supplied : Supplied formed snapshot) (first last : Bool) (depth time : Nat) :
    (((presentation supplied first).take depth).bank.query time).map (endpoint supplied first last depth) =
      ((presentation supplied last).take depth).bank.query time := by
  rw [← Bank.query_map, endpoint_bank]

theorem endpoint_final (supplied : Supplied formed snapshot) (first last : Bool) (depth : Nat)
    (token : CutToken supplied first depth) :
    ((presentation supplied last).take depth).final (endpoint supplied first last depth token) =
      ((presentation supplied first).take depth).final token := by
  have retained := anchor_final supplied first depth ((anchor supplied first depth).symm token)
  rw [Equiv.apply_symm_apply] at retained
  exact (anchor_final supplied last depth _).trans retained.symm

theorem endpoint_release (supplied : Supplied formed snapshot) (first last : Bool) (depth : Nat)
    (token : CutToken supplied first depth) :
    ((presentation supplied last).take depth).release (endpoint supplied first last depth token) =
      ((presentation supplied first).take depth).release token := by
  have retained := anchor_release supplied first depth ((anchor supplied first depth).symm token)
  rw [Equiv.apply_symm_apply] at retained
  exact (anchor_release supplied last depth _).trans retained.symm

theorem endpoint_restrict (supplied : Supplied formed snapshot) (source target : Bool)
    {first last : Nat} (bound : first ≤ last) (token : CutToken supplied source last) :
    (presentation supplied target).restrictCut first last bound (endpoint supplied source target last token) =
      endpoint supplied source target first ((presentation supplied source).restrictCut first last bound token) := by
  have retained := anchor_restrict supplied source bound ((anchor supplied source last).symm token)
  rw [Equiv.apply_symm_apply] at retained
  have inverse : supplied.restrictCut first last bound ((anchor supplied source last).symm token) =
      (anchor supplied source first).symm ((presentation supplied source).restrictCut first last bound token) := by
    apply (anchor supplied source first).injective
    rw [Equiv.apply_symm_apply]
    exact retained.symm
  exact (anchor_restrict supplied target bound _).trans (congrArg (anchor supplied target first) inverse)

section Owner

open Nested.OwnerView

variable {source target : Context} {family : Family} {origin : Expr}
  {producer : Scheduled.Code} {continuation : Nested.Code}
  {annotation : Has target origin (.read family.domain)}
  {prescribed : Scheduled.Formed target family origin producer}
  {body : Nested.Formed (target ++ [⟨family, origin⟩]) continuation}
  {root : LawfulPackets target}

private theorem presentation_call (supplied : Supplied (.call annotation prescribed body) root) :
    presentation supplied true = supplied.reassociateHead := by
  cases supplied
  rfl

def headCoordinate (supplied : Supplied (.call annotation prescribed body) root) (depth : Nat) :
    CutToken supplied true depth ≃ (supplied.reassociateHead.take depth).Token :=
  Equiv.cast (congrArg (fun actual => (actual.take depth).Token) (presentation_call supplied))

theorem headCoordinate_endpoint (supplied : Supplied (.call annotation prescribed body) root) (depth : Nat) :
    (endpoint supplied false true depth).trans (headCoordinate supplied depth) =
      supplied.reassociateHeadCutEquiv depth := by
  cases supplied
  rfl

theorem endpoint_owner_original (frame : InstantiationFrame (source := source) (.call annotation prescribed body))
    (depth : Nat) (reference : Ref frame depth) :
    headCoordinate frame.original depth (endpoint frame.original false true depth reference.original) =
      (frame.reassociateHeadRefs depth reference).original := by
  exact congrArg (fun action => action reference.original) (headCoordinate_endpoint frame.original depth)

theorem endpoint_owner_inverse (frame : InstantiationFrame (source := source) (.call annotation prescribed body))
    (depth : Nat) (reference : Ref frame depth) :
    endpoint frame.original true false depth
        ((headCoordinate frame.original depth).symm (frame.reassociateHeadRefs depth reference).original) =
      reference.original := by
  let action := (endpoint frame.original false true depth).trans (headCoordinate frame.original depth)
  have inverse := action.symm_apply_apply reference.original
  rw [show action reference.original = (frame.reassociateHeadRefs depth reference).original from
    endpoint_owner_original frame depth reference] at inverse
  exact inverse

theorem endpoint_owner_successor
    (frame : InstantiationFrame (source := source) (.call annotation prescribed body))
    (depth : Nat) (reference : Ref frame (depth + 1)) :
    frame.reassociateHead.table = frame.table ∧ frame.reassociateHead.snapshot = frame.snapshot ∧
      headCoordinate frame.original (depth + 1)
          (endpoint frame.original false true (depth + 1) reference.original) =
        (frame.reassociateHeadRefs (depth + 1) reference).original ∧
      frame.reassociateHead.coordinate (depth + 1)
          (headCoordinate frame.original (depth + 1)
            (endpoint frame.original false true (depth + 1) reference.original)) =
        frame.original.reassociateHeadSubstCutEquiv frame.table frame.snapshot (depth + 1)
          (frame.current.reassociateHeadCutEquiv (depth + 1) reference.current) ∧
      (frame.reassociateHeadRefs (depth + 1) reference).originalSnapshot = reference.originalSnapshot ∧
      (frame.reassociateHeadRefs (depth + 1) reference).currentSnapshot = reference.currentSnapshot ∧
      HEq (frame.reassociateHeadRefs (depth + 1) reference).originalPlan reference.originalPlan ∧
      HEq (frame.reassociateHeadRefs (depth + 1) reference).currentPlan reference.currentPlan ∧
      (headSite frame.reassociateHead.original depth
        (frame.reassociateHeadRefs (depth + 1) reference).original).captureIndices =
        (headSite frame.original depth reference.original).captureIndices ∧
      (headSite frame.reassociateHead.current depth
        (frame.reassociateHeadRefs (depth + 1) reference).current).captureIndices =
        (headSite frame.current depth reference.current).captureIndices := by
  refine ⟨rfl, rfl, endpoint_owner_original frame _ reference, ?_,
    Ref.reassociateHead_originalSnapshot reference, Ref.reassociateHead_currentSnapshot reference,
    Ref.reassociateHead_originalPlan reference, Ref.reassociateHead_currentPlan reference,
    Ref.reassociateHead_originalCaptures reference, Ref.reassociateHead_currentCaptures reference⟩
  change frame.reassociateHead.coordinate (depth + 1)
      (((endpoint frame.original false true (depth + 1)).trans
        (headCoordinate frame.original (depth + 1))) reference.original) = _
  rw [headCoordinate_endpoint]
  exact Ref.reassociateHead_square reference

end Owner

structure Interface where
  source : Bool
  target : Bool
  deriving DecidableEq, Repr

def Interface.reverse (interface : Interface) : Interface := ⟨interface.target, interface.source⟩

/-- Indices count backwards from the newest earlier stored node. -/
inductive RawNode where
  | identity (layout : Bool)
  | head (source : Bool)
  | inverse (prior : Nat)
  | compose (first second : Nat)
  deriving DecidableEq, Repr

inductive Node (known : List Interface) : Interface → Type where
  | identity (layout : Bool) : Node known ⟨layout, layout⟩
  | head (source : Bool) : Node known ⟨source, !source⟩
  | inverse (prior : Fin known.length) : Node known (known.get prior).reverse
  | compose (first second : Fin known.length)
      (middle : (known.get first).target = (known.get second).source) :
      Node known ⟨(known.get first).source, (known.get second).target⟩

def Node.erase {known : List Interface} {interface : Interface} : Node known interface → RawNode
  | .identity layout => .identity layout
  | .head source => .head source
  | .inverse prior => .inverse prior.val
  | .compose first second _ => .compose first.val second.val

def checkNode (known : List Interface) : RawNode → Option ((interface : Interface) × Node known interface)
  | .identity layout => some ⟨_, .identity layout⟩
  | .head source => some ⟨_, .head source⟩
  | .inverse prior =>
      if bound : prior < known.length then some ⟨_, .inverse ⟨prior, bound⟩⟩ else none
  | .compose first second =>
      if firstBound : first < known.length then
        if secondBound : second < known.length then
          if middle : (known.get ⟨first, firstBound⟩).target = (known.get ⟨second, secondBound⟩).source then
            some ⟨_, .compose ⟨first, firstBound⟩ ⟨second, secondBound⟩ middle⟩
          else none
        else none
      else none

inductive Diagram : List Interface → Type where
  | nil : Diagram []
  | push {known : List Interface} {interface : Interface} (prior : Diagram known)
      (node : Node known interface) : Diagram (interface :: known)

def Diagram.erase {known : List Interface} : Diagram known → List RawNode
  | .nil => []
  | .push prior node => prior.erase ++ [node.erase]

def checkFrom {known : List Interface} (prior : Diagram known) :
    List RawNode → Option ((result : List Interface) × Diagram result)
  | [] => some ⟨known, prior⟩
  | node :: rest => do
      let ⟨_, checked⟩ ← checkNode known node
      checkFrom (.push prior checked) rest

structure Program where
  interfaces : List Interface
  diagram : Diagram interfaces
  root : Fin interfaces.length

def check (nodes : List RawNode) (root : Nat) : Option Program := do
  let ⟨interfaces, diagram⟩ ← checkFrom .nil nodes
  if bound : root < interfaces.length then some ⟨interfaces, diagram, ⟨root, bound⟩⟩ else none

def Program.interface (program : Program) : Interface := program.interfaces.get program.root

def Node.meaning (supplied : Supplied formed snapshot) {known : List Interface} {interface : Interface}
    (node : Node known interface)
    (prior : (index : Fin known.length) → (depth : Nat) →
      CutToken supplied (known.get index).source depth ≃ CutToken supplied (known.get index).target depth) :
    (depth : Nat) → CutToken supplied interface.source depth ≃ CutToken supplied interface.target depth :=
  match node with
  | .identity _ => fun _ => Equiv.refl _
  | .head source => headTurn supplied source
  | .inverse index => fun depth => (prior index depth).symm
  | .compose first second middle => fun depth =>
      (prior first depth).trans
        ((Equiv.cast (congrArg (fun layout => CutToken supplied layout depth) middle)).trans (prior second depth))

def Diagram.meaning (supplied : Supplied formed snapshot) :
    {known : List Interface} → Diagram known → (index : Fin known.length) → (depth : Nat) →
      CutToken supplied (known.get index).source depth ≃ CutToken supplied (known.get index).target depth
  | [], .nil, index => Fin.elim0 index
  | _ :: _, .push prior node, index =>
      Fin.cases (node.meaning supplied (prior.meaning supplied))
        (fun previous => prior.meaning supplied previous) index

def Program.meaning (program : Program) (supplied : Supplied formed snapshot) (depth : Nat) :=
  program.diagram.meaning supplied program.root depth

def Program.normalized (program : Program) (supplied : Supplied formed snapshot) (depth : Nat) :=
  endpoint supplied program.interface.source program.interface.target depth

theorem Node.check_erase {known : List Interface} {interface : Interface} (node : Node known interface) :
    checkNode known node.erase = some ⟨interface, node⟩ := by
  cases node with
  | identity layout => rfl
  | head source => rfl
  | inverse prior => simp [checkNode, Node.erase]
  | compose first second middle =>
      have same : known[first.val].target = known[second.val].source := by
        simpa only [List.get_eq_getElem] using middle
      simp [checkNode, Node.erase, same]

theorem checkNode_erase {known : List Interface} {raw : RawNode} {interface : Interface}
    {node : Node known interface} (returned : checkNode known raw = some ⟨interface, node⟩) :
    node.erase = raw := by
  cases raw with
  | identity layout => cases returned; rfl
  | head source => cases returned; rfl
  | inverse prior =>
      simp only [checkNode] at returned
      split at returned
      · cases returned; rfl
      · cases returned
  | compose first second =>
      simp only [checkNode] at returned
      split at returned
      · split at returned
        · split at returned
          · cases returned; rfl
          · cases returned
        · cases returned
      · cases returned

theorem checkFrom_erase {known : List Interface} (prior : Diagram known) (nodes : List RawNode)
    {result : List Interface} {diagram : Diagram result}
    (returned : checkFrom prior nodes = some ⟨result, diagram⟩) :
    diagram.erase = prior.erase ++ nodes := by
  induction nodes generalizing known with
  | nil => cases returned; exact (List.append_nil _).symm
  | cons node rest ih =>
      cases checked : checkNode known node with
      | none => simp [checkFrom, checked] at returned
      | some found =>
          rcases found with ⟨interface, formed⟩
          have after : checkFrom (.push prior formed) rest = some ⟨result, diagram⟩ := by
            rw [checkFrom, checked] at returned
            exact returned
          rw [ih (.push prior formed) after, Diagram.erase, checkNode_erase checked]
          simp only [List.append_assoc, List.singleton_append]

theorem checkFrom_append {known : List Interface} (prior : Diagram known) (first last : List RawNode) :
    checkFrom prior (first ++ last) = (do
      let ⟨_, middle⟩ ← checkFrom prior first
      checkFrom middle last) := by
  induction first generalizing known with
  | nil => rfl
  | cons node rest ih =>
      cases checked : checkNode known node with
      | none => simp [checkFrom, checked]
      | some found =>
          rcases found with ⟨interface, formed⟩
          rw [List.cons_append, checkFrom, checked, checkFrom, checked]
          exact ih (.push prior formed)

theorem Diagram.check_erase {known : List Interface} (diagram : Diagram known) :
    checkFrom .nil diagram.erase = some ⟨known, diagram⟩ := by
  induction diagram with
  | nil => rfl
  | push prior node ih =>
      rw [Diagram.erase, checkFrom_append, ih]
      change checkFrom prior [node.erase] = some ⟨_, .push prior node⟩
      rw [checkFrom, node.check_erase]
      rfl

theorem Program.check_erase (program : Program) :
    check program.diagram.erase program.root.val = some program := by
  cases program with
  | mk interfaces diagram root =>
      simp [check, diagram.check_erase, root.isLt]

theorem check_source {nodes : List RawNode} {root : Nat} {program : Program}
    (returned : check nodes root = some program) :
    program.diagram.erase = nodes ∧ program.root.val = root := by
  unfold check at returned
  cases checked : checkFrom .nil nodes with
  | none => simp [checked] at returned
  | some found =>
      rcases found with ⟨interfaces, diagram⟩
      rw [checked] at returned
      change (if bound : root < interfaces.length then
        some (⟨interfaces, diagram, ⟨root, bound⟩⟩ : Program) else none) = some program at returned
      split at returned
      · cases returned
        have erased := checkFrom_erase Diagram.nil nodes checked
        change diagram.erase = nodes at erased
        exact ⟨erased, rfl⟩
      · cases returned

private theorem endpoint_composition_cast (supplied : Supplied formed snapshot)
    (first middle other last : Bool) (same : middle = other) (depth : Nat) :
    (endpoint supplied first middle depth).trans
        ((Equiv.cast (congrArg (fun layout => CutToken supplied layout depth) same)).trans
          (endpoint supplied other last depth)) = endpoint supplied first last depth := by
  cases same
  ext token
  simp [endpoint]

theorem Node.meaning_endpoint (supplied : Supplied formed snapshot)
    {known : List Interface} {interface : Interface} (node : Node known interface)
    (prior : (index : Fin known.length) → (depth : Nat) →
      CutToken supplied (known.get index).source depth ≃ CutToken supplied (known.get index).target depth)
    (normalized : ∀ index depth, prior index depth =
      endpoint supplied (known.get index).source (known.get index).target depth)
    (depth : Nat) : node.meaning supplied prior depth =
      endpoint supplied interface.source interface.target depth := by
  cases node with
  | identity layout => exact (endpoint_identity supplied layout depth).symm
  | head source => exact (endpoint_headTurn supplied source depth).symm
  | inverse index =>
      simp only [Node.meaning]
      rw [normalized]
      exact endpoint_inverse supplied _ _ depth
  | compose first second middle =>
      simp only [Node.meaning]
      rw [normalized, normalized]
      exact endpoint_composition_cast supplied _ _ _ _ middle depth

theorem Diagram.meaning_endpoint (supplied : Supplied formed snapshot)
    {known : List Interface} (diagram : Diagram known) (index : Fin known.length) (depth : Nat) :
    diagram.meaning supplied index depth =
      endpoint supplied (known.get index).source (known.get index).target depth := by
  induction diagram generalizing depth with
  | nil => exact Fin.elim0 index
  | push prior node ih =>
      refine Fin.cases ?_ (fun previous => ?_) index
      · exact node.meaning_endpoint supplied (prior.meaning supplied) ih depth
      · exact ih previous depth

theorem Program.meaning_normalized (program : Program) (supplied : Supplied formed snapshot) (depth : Nat) :
    program.meaning supplied depth = program.normalized supplied depth :=
  program.diagram.meaning_endpoint supplied program.root depth

theorem checked_endpoint {nodes : List RawNode} {root : Nat} {program : Program}
    (returned : check nodes root = some program) (supplied : Supplied formed snapshot) (depth : Nat) :
    program.diagram.erase = nodes ∧ program.root.val = root ∧
      program.meaning supplied depth = program.normalized supplied depth :=
  ⟨(check_source returned).1, (check_source returned).2, program.meaning_normalized supplied depth⟩

theorem Program.bank (program : Program) (supplied : Supplied formed snapshot) (depth : Nat) :
    Bank.map (program.meaning supplied depth)
        ((presentation supplied program.interface.source).take depth).bank =
      ((presentation supplied program.interface.target).take depth).bank := by
  rw [program.meaning_normalized]
  exact endpoint_bank supplied _ _ depth

theorem Program.query (program : Program) (supplied : Supplied formed snapshot) (depth time : Nat) :
    (((presentation supplied program.interface.source).take depth).bank.query time).map
        (program.meaning supplied depth) =
      ((presentation supplied program.interface.target).take depth).bank.query time := by
  rw [← Bank.query_map, program.bank]

theorem Program.final (program : Program) (supplied : Supplied formed snapshot) (depth : Nat)
    (token : CutToken supplied program.interface.source depth) :
    ((presentation supplied program.interface.target).take depth).final (program.meaning supplied depth token) =
      ((presentation supplied program.interface.source).take depth).final token := by
  rw [program.meaning_normalized]
  exact endpoint_final supplied _ _ depth token

theorem Program.release (program : Program) (supplied : Supplied formed snapshot) (depth : Nat)
    (token : CutToken supplied program.interface.source depth) :
    ((presentation supplied program.interface.target).take depth).release (program.meaning supplied depth token) =
      ((presentation supplied program.interface.source).take depth).release token := by
  rw [program.meaning_normalized]
  exact endpoint_release supplied _ _ depth token

theorem Program.restrict (program : Program) (supplied : Supplied formed snapshot)
    {first last : Nat} (bound : first ≤ last) (token : CutToken supplied program.interface.source last) :
    (presentation supplied program.interface.target).restrictCut first last bound
        (program.meaning supplied last token) =
      program.meaning supplied first
        ((presentation supplied program.interface.source).restrictCut first last bound token) := by
  rw [program.meaning_normalized, program.meaning_normalized]
  exact endpoint_restrict supplied _ _ bound token

end Minerva.Affect.DependentCode.SharedSource.LayoutComposition

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.presentation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.presentation

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.CutToken' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.CutToken

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.anchor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.anchor

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.endpoint

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.headTurn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.headTurn

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.endpoint_identity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.endpoint_identity

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.endpoint_composition' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.endpoint_composition

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.endpoint_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.endpoint_inverse

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.endpoint_headTurn' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.endpoint_headTurn

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.anchor_bank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.anchor_bank

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.anchor_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.anchor_final

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.anchor_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.anchor_restrict

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.anchor_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.anchor_release

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.endpoint_bank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.endpoint_bank

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.endpoint_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.endpoint_query

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.endpoint_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.endpoint_final

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.endpoint_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.endpoint_release

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.endpoint_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.endpoint_restrict

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.headCoordinate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.headCoordinate

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.headCoordinate_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.headCoordinate_endpoint

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.endpoint_owner_original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.endpoint_owner_original

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.endpoint_owner_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.endpoint_owner_inverse

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.endpoint_owner_successor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.endpoint_owner_successor

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Interface' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Interface

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Interface.reverse' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Interface.reverse

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.RawNode' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.RawNode

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Node' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Node

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Node.erase' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Node.erase

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.checkNode' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.checkNode

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Diagram' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Diagram

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Diagram.erase' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Diagram.erase

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.checkFrom' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.checkFrom

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Program' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Program

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.check' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.check

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Program.interface' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Program.interface

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Node.meaning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Node.meaning

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Diagram.meaning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Diagram.meaning

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Program.meaning' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Program.meaning

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Program.normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Program.normalized

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Node.check_erase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Node.check_erase

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.checkNode_erase' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.checkNode_erase

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.checkFrom_erase' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.checkFrom_erase

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.checkFrom_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.checkFrom_append

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Diagram.check_erase' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Diagram.check_erase

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Program.check_erase' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Program.check_erase

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.check_source' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.check_source

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Node.meaning_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Node.meaning_endpoint

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Diagram.meaning_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Diagram.meaning_endpoint

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Program.meaning_normalized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Program.meaning_normalized

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.checked_endpoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.checked_endpoint

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Program.bank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Program.bank

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Program.query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Program.query

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Program.final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Program.final

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Program.release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Program.release

/-- info: 'Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Program.restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.LayoutComposition.Program.restrict
