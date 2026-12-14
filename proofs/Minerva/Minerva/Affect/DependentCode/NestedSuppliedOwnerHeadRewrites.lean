import Minerva.Affect.DependentCode.NestedSuppliedOwnerViews
import Minerva.Affect.DependentCode.NestedSuppliedHeadRewriteSubstitution

/-! Concrete head reassociation retains the actual table, snapshot and stored
continuations. Its current action follows the two concrete typed routes. -/

namespace Minerva.Affect.DependentCode.Nested.OwnerView

open Minerva.Affect.ScheduleBank

set_option backward.isDefEq.respectTransparency false

section Head

variable {source target : Context} {family : Family} {origin : Expr}
  {code : Scheduled.Code} {continuation : Code}
  {annotation : Has target origin (.read family.domain)}
  {prescribed : Scheduled.Formed target family origin code}
  {body : Formed (target ++ [⟨family, origin⟩]) continuation}

def InstantiationFrame.reassociateHead
    (frame : InstantiationFrame (source := source) (.call annotation prescribed body)) :
    InstantiationFrame (source := source) (.call annotation prescribed body) :=
  ⟨frame.table, frame.snapshot, frame.original.reassociateHead⟩

def InstantiationFrame.reassociateHeadRefs
    (frame : InstantiationFrame (source := source) (.call annotation prescribed body)) (depth : Nat) :
    Ref frame depth ≃ Ref frame.reassociateHead depth where
  toFun reference := ⟨frame.original.reassociateHeadCutEquiv depth reference.original⟩
  invFun reference := ⟨(frame.original.reassociateHeadCutEquiv depth).symm reference.original⟩
  left_inv reference := by cases reference; simp only [Equiv.symm_apply_apply]
  right_inv reference := by cases reference; simp only [Equiv.apply_symm_apply]

def InstantiationFrame.reassociateHeadCurrentEquiv
    (frame : InstantiationFrame (source := source) (.call annotation prescribed body)) (depth : Nat) :
    CutRef frame.current depth ≃ CutRef frame.reassociateHead.current depth :=
  (frame.coordinate depth).symm.trans
    ((frame.original.reassociateHeadCutEquiv depth).trans (frame.reassociateHead.coordinate depth))

theorem Ref.reassociateHead_current {frame : InstantiationFrame (source := source) (.call annotation prescribed body)}
    {depth : Nat} (reference : Ref frame depth) :
    (frame.reassociateHeadRefs _ reference).current = InstantiationFrame.reassociateHeadCurrentEquiv frame depth reference.current := by
  simp only [InstantiationFrame.reassociateHeadRefs, Ref.current, InstantiationFrame.reassociateHeadCurrentEquiv, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem Ref.reassociateHead_originalSnapshot {frame : InstantiationFrame (source := source) (.call annotation prescribed body)}
    {depth : Nat} (reference : Ref frame depth) :
    (frame.reassociateHeadRefs _ reference).originalSnapshot = reference.originalSnapshot := by
  exact congrArg
    (cast (congrArg LawfulPackets
      ((Code.call family origin code continuation).prefix_finalContext target depth)))
    (frame.original.reassociateHeadTransport.cut_final depth reference.original)

theorem Ref.reassociateHead_originalPacket {frame : InstantiationFrame (source := source) (.call annotation prescribed body)}
    {depth : Nat} (reference : Ref frame depth) {expression valueOrigin : Expr}
    (read : Has ((Code.call family origin code continuation).prefixContext target depth)
      expression (.value .ordinal valueOrigin)) :
    (frame.reassociateHeadRefs _ reference).originalPacket read = reference.originalPacket read :=
  congrArg (fun snapshot => snapshot.eval read) (Ref.reassociateHead_originalSnapshot reference)

theorem Ref.reassociateHead_parent {frame : InstantiationFrame (source := source) (.call annotation prescribed body)}
    {m n : Nat} (bounded : m ≤ n) (reference : Ref frame n) :
    (frame.reassociateHeadRefs _ reference).parent bounded = frame.reassociateHeadRefs _ (reference.parent bounded) := by
  exact congrArg (fun original => (⟨original⟩ : Ref (frame.reassociateHead) m))
    (frame.original.reassociateHeadTransport.naturality bounded reference.original)

private theorem coordinateBank_inverse (frame : InstantiationFrame (source := source) (.call annotation prescribed body))
    (depth : Nat) :
    Bank.map (frame.coordinate depth).symm (frame.current.take depth).bank = (frame.original.take depth).bank := by
  rw [← frame.coordinate_bank depth]
  simp only [Bank.map, List.map_map, Function.comp_def, Equiv.symm_apply_apply]
  exact List.map_id _

theorem InstantiationFrame.reassociateHead_currentBank (frame : InstantiationFrame (source := source) (.call annotation prescribed body))
    (depth : Nat) :
    Bank.map (InstantiationFrame.reassociateHeadCurrentEquiv frame depth) (frame.current.take depth).bank = ((frame.reassociateHead).current.take depth).bank := by
  change Bank.map (((frame.reassociateHead).coordinate depth) ∘
      (frame.original.reassociateHeadCutEquiv depth) ∘ (frame.coordinate depth).symm)
      (frame.current.take depth).bank = _
  rw [← Bank.map_map, ← Bank.map_map, coordinateBank_inverse]
  exact (congrArg (Bank.map ((frame.reassociateHead).coordinate depth))
    (frame.original.reassociateHeadTransport.cut_bank depth)).trans ((frame.reassociateHead).coordinate_bank depth)

theorem InstantiationFrame.reassociateHead_currentRoute (frame : InstantiationFrame (source := source) (.call annotation prescribed body))
    (depth : Nat) (token : CutRef frame.current depth) :
    InstantiationFrame.reassociateHeadCurrentEquiv frame depth token =
      frame.original.reassociateHeadSubstCutEquiv frame.table frame.snapshot depth
        (frame.current.reassociateHeadCutEquiv depth token) := by
  have second : Bank.map
      ((frame.original.reassociateHeadSubstCutEquiv frame.table frame.snapshot depth) ∘
        (frame.current.reassociateHeadCutEquiv depth)) (frame.current.take depth).bank =
        ((frame.reassociateHead).current.take depth).bank := by
    rw [← Bank.map_map]
    exact (congrArg (Bank.map (frame.original.reassociateHeadSubstCutEquiv frame.table frame.snapshot depth))
      (frame.current.reassociateHeadTransport.cut_bank depth)).trans
        (frame.original.reassociateHeadSubstTransport.cut_bank depth)
  have same := congrArg (List.map Event.value) ((InstantiationFrame.reassociateHead_currentBank frame depth).trans second.symm)
  have ordered : List.map (InstantiationFrame.reassociateHeadCurrentEquiv frame depth) (List.map Event.value (frame.current.take depth).bank) =
      List.map ((frame.original.reassociateHeadSubstCutEquiv frame.table frame.snapshot depth) ∘
        (frame.current.reassociateHeadCutEquiv depth))
        (List.map Event.value (frame.current.take depth).bank) := by
    simpa only [Bank.map, List.map_map, Function.comp_def] using same
  have member : token ∈ List.map Event.value (frame.current.take depth).bank := by
    obtain ⟨event, retained, _, equal⟩ := Bank.mem_query.mp
      (((frame.current.take depth).mem_query_iff token ((frame.current.take depth).release token)).mpr le_rfl)
    exact List.mem_map.mpr ⟨event, retained, equal⟩
  exact List.map_inj_left.mp ordered token member

theorem Ref.reassociateHead_currentSnapshot {frame : InstantiationFrame (source := source) (.call annotation prescribed body)}
    {depth : Nat} (reference : Ref frame depth) :
    (frame.reassociateHeadRefs _ reference).currentSnapshot = reference.currentSnapshot := by
  have transported :=
    ((frame.current.reassociateHeadTransport).trans
      (frame.original.reassociateHeadSubstTransport frame.table frame.snapshot)).cut_final depth reference.current
  change ((frame.reassociateHead).current.take depth).final
    (frame.original.reassociateHeadSubstCutEquiv frame.table frame.snapshot depth
      (frame.current.reassociateHeadCutEquiv depth reference.current)) =
      (frame.current.take depth).final reference.current at transported
  rw [← InstantiationFrame.reassociateHead_currentRoute, ← Ref.reassociateHead_current] at transported
  exact congrArg
    (cast (congrArg LawfulPackets
      (((Code.call family origin code continuation).subst frame.table.data).prefix_finalContext source depth)))
    transported

theorem Ref.reassociateHead_currentPacket {frame : InstantiationFrame (source := source) (.call annotation prescribed body)}
    {depth : Nat} (reference : Ref frame depth) {expression valueOrigin : Expr}
    (read : Has ((Code.call family origin code continuation).prefixContext target depth)
      expression (.value .ordinal valueOrigin)) :
    (frame.reassociateHeadRefs _ reference).currentPacket read = reference.currentPacket read := by
  exact congrArg (fun snapshot => snapshot.eval
    ((Supplied.prefixTable (.call annotation prescribed body) frame.table depth).applyHas read))
    (Ref.reassociateHead_currentSnapshot reference)

end Head

private theorem selectedAt_snapshotCast {ctx : Context} {code : Code} {formed : Formed ctx code}
    {first second : LawfulPackets ctx} (same : first = second) (supplied : Supplied formed first)
    (depth : Nat) (reference : CutRef (cast (congrArg (Supplied formed) same) supplied) depth) :
    HEq (selectedAt (cast (congrArg (Supplied formed) same) supplied) depth reference)
      (selectedAt supplied depth ((Supplied.castCutToken same supplied depth).symm reference)) := by
  cases same
  rfl

private theorem selectedAt_head {ctx : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} {continuation : Code}
    {annotation : Has ctx origin (.read family.domain)}
    {prescribed : Scheduled.Formed ctx family origin code}
    {body : Formed (ctx ++ [⟨family, origin⟩]) continuation} {snapshot : LawfulPackets ctx}
    (supplied : Supplied (.call annotation prescribed body) snapshot) (depth : Nat)
    (reference : CutRef supplied.reassociateHead (depth + 1)) :
    HEq (selectedAt supplied.reassociateHead (depth + 1) reference)
      (selectedAt supplied (depth + 1) ((supplied.reassociateHeadCutEquiv (depth + 1)).symm reference)) := by
  cases supplied with
  | call annotation prescribed body snapshot actual compatible next =>
      exact selectedAt_snapshotCast _ _ depth reference.2

/-- Successor cuts retain the actual suffix. Cut zero has its head rewritten. -/
theorem Ref.reassociateHead_originalPlan {source target : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} {continuation : Code}
    {annotation : Has target origin (.read family.domain)}
    {prescribed : Scheduled.Formed target family origin code}
    {body : Formed (target ++ [⟨family, origin⟩]) continuation}
    {frame : InstantiationFrame (source := source) (.call annotation prescribed body)}
    {depth : Nat} (reference : Ref frame (depth + 1)) :
    HEq (frame.reassociateHeadRefs _ reference).originalPlan reference.originalPlan := by
  have observed := selectedAt_head frame.original depth
    (frame.original.reassociateHeadCutEquiv (depth + 1) reference.original)
  rw [Equiv.symm_apply_apply] at observed
  exact observed

private theorem substAt_heq {source target : Context} {code : Code} {formed : Formed target code}
    {firstRoot secondRoot : LawfulPackets target} (first : Supplied formed firstRoot)
    (second : Supplied formed secondRoot) (roots : firstRoot = secondRoot) (plans : HEq first second)
    (table : TypedSubst source target) {firstCurrent secondCurrent : LawfulPackets source}
    (current : firstCurrent = secondCurrent)
    (firstRelated : pullSnapshot table firstCurrent = firstRoot)
    (secondRelated : pullSnapshot table secondCurrent = secondRoot) :
    HEq (first.substAt table firstCurrent firstRelated) (second.substAt table secondCurrent secondRelated) := by
  cases roots
  cases current
  cases eq_of_heq plans
  rfl

theorem Ref.reassociateHead_currentPlan {source target : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} {continuation : Code}
    {annotation : Has target origin (.read family.domain)}
    {prescribed : Scheduled.Formed target family origin code}
    {body : Formed (target ++ [⟨family, origin⟩]) continuation}
    {frame : InstantiationFrame (source := source) (.call annotation prescribed body)}
    {depth : Nat} (reference : Ref frame (depth + 1)) :
    HEq (frame.reassociateHeadRefs _ reference).currentPlan reference.currentPlan := by
  exact (frame.reassociateHeadRefs _ reference).plan_substitution.trans
    ((substAt_heq (frame.reassociateHeadRefs _ reference).originalPlan reference.originalPlan
      (Ref.reassociateHead_originalSnapshot reference) (Ref.reassociateHead_originalPlan reference)
      (Supplied.prefixTable (.call annotation prescribed body) frame.table (depth + 1))
      (Ref.reassociateHead_currentSnapshot reference) (frame.reassociateHeadRefs _ reference).snapshot_pull reference.snapshot_pull).trans
        reference.plan_substitution.symm)

private theorem captureIndices_reassociate {code : Scheduled.Code} (site : Scheduled.Site code) :
    (code.reassociateSites site).captureIndices = site.captureIndices := by
  cases code with
  | choice first third =>
      cases first <;> cases site with
      | left inner => cases inner <;> rfl
      | right inner => rfl
  | empty => cases site
  | emit release expression => rfl
  | gate release child => rfl
  | joinCaptured children => rfl

private theorem headRaw_reassociate {ctx : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} {continuation : Code}
    {annotation : Has ctx origin (.read family.domain)}
    {prescribed : Scheduled.Formed ctx family origin code}
    {body : Formed (ctx ++ [⟨family, origin⟩]) continuation} {snapshot : LawfulPackets ctx}
    (supplied : Supplied (.call annotation prescribed body) snapshot) :
    (headProgram supplied.reassociateHead).raw = (headProgram supplied).raw.reassociate := by
  cases supplied
  rfl

private theorem headSite_headInverse {ctx : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} {continuation : Code}
    {annotation : Has ctx origin (.read family.domain)}
    {prescribed : Scheduled.Formed ctx family origin code}
    {body : Formed (ctx ++ [⟨family, origin⟩]) continuation} {snapshot : LawfulPackets ctx}
    (supplied : Supplied (.call annotation prescribed body) snapshot) (depth : Nat)
    (reference : CutRef supplied.reassociateHead (depth + 1)) :
    headSite supplied depth ((supplied.reassociateHeadCutEquiv (depth + 1)).symm reference) =
      (headProgram supplied).raw.reassociateSites.symm
        (Equiv.cast (congrArg Scheduled.Site (headRaw_reassociate supplied))
          (headSite supplied.reassociateHead depth reference)) := by
  cases supplied
  rfl

private theorem headRaw_reassociateSubst {source target : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} {continuation : Code}
    {annotation : Has target origin (.read family.domain)}
    {prescribed : Scheduled.Formed target family origin code}
    {body : Formed (target ++ [⟨family, origin⟩]) continuation}
    (table : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot table snapshot)) :
    (headProgram (supplied.reassociateHeadThenSubst table snapshot)).raw =
      (headProgram (supplied.substThenReassociateHead table snapshot)).raw := by
  cases supplied
  exact Scheduled.Code.reassociate_substitution _ _ _

private theorem headSite_headSubst {source target : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} {continuation : Code}
    {annotation : Has target origin (.read family.domain)}
    {prescribed : Scheduled.Formed target family origin code}
    {body : Formed (target ++ [⟨family, origin⟩]) continuation}
    (table : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot table snapshot))
    (depth : Nat) (reference : CutRef (supplied.substThenReassociateHead table snapshot) (depth + 1)) :
    headSite (supplied.reassociateHeadThenSubst table snapshot) depth
        (supplied.reassociateHeadSubstCutEquiv table snapshot (depth + 1) reference) =
      (Equiv.cast (congrArg Scheduled.Site (headRaw_reassociateSubst table snapshot supplied))).symm
        (headSite (supplied.substThenReassociateHead table snapshot) depth reference) := by
  cases supplied
  rfl

private theorem indices_cast {first second : Scheduled.Code} (same : first = second)
    (site : Scheduled.Site first) :
    (Equiv.cast (congrArg Scheduled.Site same) site).captureIndices = site.captureIndices := by
  cases same
  rfl

private theorem indices_symm_cast {first second : Scheduled.Code} (same : first = second)
    (site : Scheduled.Site second) :
    ((Equiv.cast (congrArg Scheduled.Site same)).symm site).captureIndices = site.captureIndices := by
  cases same
  rfl

private theorem headCaptures_reassociate {ctx : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} {continuation : Code}
    {annotation : Has ctx origin (.read family.domain)}
    {prescribed : Scheduled.Formed ctx family origin code}
    {body : Formed (ctx ++ [⟨family, origin⟩]) continuation} {snapshot : LawfulPackets ctx}
    (supplied : Supplied (.call annotation prescribed body) snapshot) (depth : Nat)
    (reference : CutRef supplied.reassociateHead (depth + 1)) :
    (headSite supplied.reassociateHead depth reference).captureIndices =
      (headSite supplied depth ((supplied.reassociateHeadCutEquiv (depth + 1)).symm reference)).captureIndices := by
  have structural := captureIndices_reassociate
    ((headProgram supplied).raw.reassociateSites.symm
      (Equiv.cast (congrArg Scheduled.Site (headRaw_reassociate supplied))
        (headSite supplied.reassociateHead depth reference)))
  rw [Equiv.apply_symm_apply] at structural
  exact (indices_cast (headRaw_reassociate supplied)
    (headSite supplied.reassociateHead depth reference)).symm.trans
      (structural.trans (congrArg Scheduled.Site.captureIndices (headSite_headInverse supplied depth reference).symm))

private theorem headCaptures_subst {source target : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} {continuation : Code}
    {annotation : Has target origin (.read family.domain)}
    {prescribed : Scheduled.Formed target family origin code}
    {body : Formed (target ++ [⟨family, origin⟩]) continuation}
    (table : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot table snapshot))
    (depth : Nat) (reference : CutRef (supplied.substThenReassociateHead table snapshot) (depth + 1)) :
    (headSite (supplied.reassociateHeadThenSubst table snapshot) depth
        (supplied.reassociateHeadSubstCutEquiv table snapshot (depth + 1) reference)).captureIndices =
      (headSite (supplied.substThenReassociateHead table snapshot) depth reference).captureIndices := by
  rw [headSite_headSubst]
  exact indices_symm_cast (headRaw_reassociateSubst table snapshot supplied)
    (headSite (supplied.substThenReassociateHead table snapshot) depth reference)

theorem Ref.reassociateHead_currentCaptures {source target : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} {continuation : Code}
    {annotation : Has target origin (.read family.domain)}
    {prescribed : Scheduled.Formed target family origin code}
    {body : Formed (target ++ [⟨family, origin⟩]) continuation}
    {frame : InstantiationFrame (source := source) (.call annotation prescribed body)}
    {depth : Nat} (reference : Ref frame (depth + 1)) :
    (headSite (frame.reassociateHead).current depth (frame.reassociateHeadRefs _ reference).current).captureIndices =
      (headSite frame.current depth reference.current).captureIndices := by
  have route := (Ref.reassociateHead_current reference).trans (InstantiationFrame.reassociateHead_currentRoute frame (depth + 1) reference.current)
  rw [route]
  refine (headCaptures_subst frame.table frame.snapshot frame.original depth
    (frame.current.reassociateHeadCutEquiv (depth + 1) reference.current)).trans ?_
  have retained := headCaptures_reassociate frame.current depth
    (frame.current.reassociateHeadCutEquiv (depth + 1) reference.current)
  simp only [Equiv.symm_apply_apply] at retained
  exact retained

section Observations

variable {source target : Context} {family : Family} {origin : Expr}
  {code : Scheduled.Code} {continuation : Code}
  {annotation : Has target origin (.read family.domain)}
  {prescribed : Scheduled.Formed target family origin code}
  {body : Formed (target ++ [⟨family, origin⟩]) continuation}
  {frame : InstantiationFrame (source := source) (.call annotation prescribed body)}

theorem InstantiationFrame.reassociateHead_inputs
    (frame : InstantiationFrame (source := source) (.call annotation prescribed body)) :
    frame.reassociateHead.table = frame.table ∧ frame.reassociateHead.snapshot = frame.snapshot :=
  ⟨rfl, rfl⟩

theorem Ref.reassociateHead_original {depth : Nat} (reference : Ref frame depth) :
    (frame.reassociateHeadRefs depth reference).original =
      frame.original.reassociateHeadCutEquiv depth reference.original := rfl

theorem Ref.reassociateHead_inverse {depth : Nat} (reference : Ref frame depth) :
    (frame.reassociateHeadRefs depth).symm (frame.reassociateHeadRefs depth reference) = reference :=
  (frame.reassociateHeadRefs depth).symm_apply_apply reference

theorem Ref.reassociateHead_inverse_inverse {depth : Nat} (reference : Ref frame.reassociateHead depth) :
    frame.reassociateHeadRefs depth ((frame.reassociateHeadRefs depth).symm reference) = reference :=
  (frame.reassociateHeadRefs depth).apply_symm_apply reference

theorem Ref.reassociateHead_eq_iff {depth : Nat} (first second : Ref frame depth) :
    frame.reassociateHeadRefs depth first = frame.reassociateHeadRefs depth second ↔ first = second :=
  ⟨fun same => (frame.reassociateHeadRefs depth).injective same, congrArg (frame.reassociateHeadRefs depth)⟩

theorem Ref.reassociateHead_parent_inverse {m n : Nat} (bounded : m ≤ n)
    (reference : Ref frame.reassociateHead n) :
    ((frame.reassociateHeadRefs n).symm reference).parent bounded =
      (frame.reassociateHeadRefs m).symm (reference.parent bounded) := by
  apply (frame.reassociateHeadRefs m).injective
  rw [Equiv.apply_symm_apply, ← Ref.reassociateHead_parent, Equiv.apply_symm_apply]

theorem Ref.reassociateHead_square {depth : Nat} (reference : Ref frame depth) :
    frame.reassociateHead.coordinate depth
        (frame.original.reassociateHeadCutEquiv depth reference.original) =
      frame.original.reassociateHeadSubstCutEquiv frame.table frame.snapshot depth
        (frame.current.reassociateHeadCutEquiv depth reference.current) :=
  (Ref.reassociateHead_current reference).trans (frame.reassociateHead_currentRoute depth reference.current)

def InstantiationFrame.reassociateHeadCurrentTransport
    (frame : InstantiationFrame (source := source) (.call annotation prescribed body)) :
    frame.current.Transport frame.reassociateHead.current :=
  frame.current.reassociateHeadTransport.trans
    (frame.original.reassociateHeadSubstTransport frame.table frame.snapshot)

theorem InstantiationFrame.reassociateHeadCurrentTransport_cutEquiv
    (frame : InstantiationFrame (source := source) (.call annotation prescribed body)) (depth : Nat) :
    frame.reassociateHeadCurrentTransport.cutEquiv depth = frame.reassociateHeadCurrentEquiv depth := by
  apply Equiv.ext
  intro token
  exact (frame.reassociateHead_currentRoute depth token).symm

theorem InstantiationFrame.reassociateHead_currentRoute_inverse
    (frame : InstantiationFrame (source := source) (.call annotation prescribed body))
    (depth : Nat) (token : CutRef frame.reassociateHead.current depth) :
    (frame.reassociateHeadCurrentEquiv depth).symm token =
      (frame.current.reassociateHeadCutEquiv depth).symm
        ((frame.original.reassociateHeadSubstCutEquiv frame.table frame.snapshot depth).symm token) := by
  apply (frame.reassociateHeadCurrentEquiv depth).injective
  rw [Equiv.apply_symm_apply, frame.reassociateHead_currentRoute,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]

theorem InstantiationFrame.reassociateHead_originalBank
    (frame : InstantiationFrame (source := source) (.call annotation prescribed body)) (depth : Nat) :
    Bank.map (frame.original.reassociateHeadCutEquiv depth) (frame.original.take depth).bank =
      (frame.reassociateHead.original.take depth).bank := frame.original.reassociateHeadTransport.cut_bank depth

theorem InstantiationFrame.reassociateHead_originalQuery
    (frame : InstantiationFrame (source := source) (.call annotation prescribed body)) (depth endpoint : Nat) :
    ((frame.original.take depth).bank.query endpoint).map (frame.original.reassociateHeadCutEquiv depth) =
      (frame.reassociateHead.original.take depth).bank.query endpoint := by
  rw [← Bank.query_map, frame.reassociateHead_originalBank]

theorem InstantiationFrame.reassociateHead_currentQuery
    (frame : InstantiationFrame (source := source) (.call annotation prescribed body)) (depth endpoint : Nat) :
    ((frame.current.take depth).bank.query endpoint).map (frame.reassociateHeadCurrentEquiv depth) =
      (frame.reassociateHead.current.take depth).bank.query endpoint := by
  rw [← Bank.query_map, frame.reassociateHead_currentBank]

private theorem bank_inverse {α β : Type} (equivalence : α ≃ β) (left : Bank α) (right : Bank β)
    (same : Bank.map equivalence left = right) : Bank.map equivalence.symm right = left := by
  rw [← same, Bank.map_map]
  have inverse : equivalence.symm ∘ equivalence = id := funext equivalence.symm_apply_apply
  rw [inverse, Bank.map_id]

theorem InstantiationFrame.reassociateHead_originalBank_inverse
    (frame : InstantiationFrame (source := source) (.call annotation prescribed body)) (depth : Nat) :
    Bank.map (frame.original.reassociateHeadCutEquiv depth).symm
      (frame.reassociateHead.original.take depth).bank = (frame.original.take depth).bank :=
  bank_inverse _ _ _ (frame.reassociateHead_originalBank depth)

theorem InstantiationFrame.reassociateHead_currentBank_inverse
    (frame : InstantiationFrame (source := source) (.call annotation prescribed body)) (depth : Nat) :
    Bank.map (frame.reassociateHeadCurrentEquiv depth).symm
      (frame.reassociateHead.current.take depth).bank = (frame.current.take depth).bank :=
  bank_inverse _ _ _ (frame.reassociateHead_currentBank depth)

theorem InstantiationFrame.reassociateHead_originalQuery_inverse
    (frame : InstantiationFrame (source := source) (.call annotation prescribed body)) (depth endpoint : Nat) :
    ((frame.reassociateHead.original.take depth).bank.query endpoint).map
      (frame.original.reassociateHeadCutEquiv depth).symm = (frame.original.take depth).bank.query endpoint := by
  rw [← Bank.query_map, frame.reassociateHead_originalBank_inverse]

theorem InstantiationFrame.reassociateHead_currentQuery_inverse
    (frame : InstantiationFrame (source := source) (.call annotation prescribed body)) (depth endpoint : Nat) :
    ((frame.reassociateHead.current.take depth).bank.query endpoint).map
      (frame.reassociateHeadCurrentEquiv depth).symm = (frame.current.take depth).bank.query endpoint := by
  rw [← Bank.query_map, frame.reassociateHead_currentBank_inverse]

theorem InstantiationFrame.reassociateHead_currentRelease
    (frame : InstantiationFrame (source := source) (.call annotation prescribed body))
    (depth : Nat) (token : CutRef frame.current depth) :
    (frame.reassociateHead.current.take depth).release (frame.reassociateHeadCurrentEquiv depth token) =
      (frame.current.take depth).release token := by
  rw [← frame.reassociateHeadCurrentTransport_cutEquiv]
  exact frame.reassociateHeadCurrentTransport.cut_release depth token

theorem InstantiationFrame.reassociateHead_currentRelease_inverse
    (frame : InstantiationFrame (source := source) (.call annotation prescribed body))
    (depth : Nat) (token : CutRef frame.reassociateHead.current depth) :
    (frame.current.take depth).release ((frame.reassociateHeadCurrentEquiv depth).symm token) =
      (frame.reassociateHead.current.take depth).release token := by
  have retained := frame.reassociateHead_currentRelease depth ((frame.reassociateHeadCurrentEquiv depth).symm token)
  rw [Equiv.apply_symm_apply] at retained
  exact retained.symm

theorem InstantiationFrame.reassociateHead_currentRestrict
    (frame : InstantiationFrame (source := source) (.call annotation prescribed body))
    {m n : Nat} (bounded : m ≤ n) (token : CutRef frame.current n) :
    frame.reassociateHead.current.restrictCut m n bounded (frame.reassociateHeadCurrentEquiv n token) =
      frame.reassociateHeadCurrentEquiv m (frame.current.restrictCut m n bounded token) := by
  rw [← frame.reassociateHeadCurrentTransport_cutEquiv, ← frame.reassociateHeadCurrentTransport_cutEquiv]
  exact frame.reassociateHeadCurrentTransport.naturality bounded token

theorem InstantiationFrame.reassociateHead_currentRestrict_inverse
    (frame : InstantiationFrame (source := source) (.call annotation prescribed body))
    {m n : Nat} (bounded : m ≤ n) (token : CutRef frame.reassociateHead.current n) :
    frame.current.restrictCut m n bounded ((frame.reassociateHeadCurrentEquiv n).symm token) =
      (frame.reassociateHeadCurrentEquiv m).symm
        (frame.reassociateHead.current.restrictCut m n bounded token) := by
  apply (frame.reassociateHeadCurrentEquiv m).injective
  rw [Equiv.apply_symm_apply, ← frame.reassociateHead_currentRestrict, Equiv.apply_symm_apply]

theorem Ref.reassociateHead_originalRelease {depth : Nat} (reference : Ref frame depth) :
    (frame.reassociateHead.original.take depth).release (frame.reassociateHeadRefs depth reference).original =
      (frame.original.take depth).release reference.original :=
  frame.original.reassociateHeadTransport.cut_release depth reference.original

theorem Ref.reassociateHead_currentRelease {depth : Nat} (reference : Ref frame depth) :
    (frame.reassociateHead.current.take depth).release (frame.reassociateHeadRefs depth reference).current =
      (frame.current.take depth).release reference.current := by
  rw [Ref.reassociateHead_current]
  exact frame.reassociateHead_currentRelease depth reference.current

theorem Ref.reassociateHead_formation {depth : Nat} (reference : Ref frame depth) :
    (frame.reassociateHeadRefs depth reference).originalFormation = reference.originalFormation ∧
      (frame.reassociateHeadRefs depth reference).currentSnapshot.formed = reference.currentSnapshot.formed :=
  ⟨congrArg LawfulPackets.formed (Ref.reassociateHead_originalSnapshot reference),
    congrArg LawfulPackets.formed (Ref.reassociateHead_currentSnapshot reference)⟩

theorem Ref.reassociateHead_originalCaptures {depth : Nat} (reference : Ref frame (depth + 1)) :
    (headSite frame.reassociateHead.original depth (frame.reassociateHeadRefs (depth + 1) reference).original).captureIndices =
      (headSite frame.original depth reference.original).captureIndices := by
  change (headSite frame.original.reassociateHead depth
    (frame.original.reassociateHeadCutEquiv (depth + 1) reference.original)).captureIndices = _
  have retained := headCaptures_reassociate frame.original depth
    (frame.original.reassociateHeadCutEquiv (depth + 1) reference.original)
  simpa only [Equiv.symm_apply_apply] using retained

theorem InstantiationFrame.reassociateHead_source
    (frame : InstantiationFrame (source := source) (.call annotation prescribed body)) :
    frame.reassociateHead.original.source = frame.original.source.reassociate := rfl

theorem InstantiationFrame.reassociateHead_next
    (frame : InstantiationFrame (source := source) (.call annotation prescribed body))
    (site : Scheduled.Site frame.original.source.raw.reassociate) :
    frame.reassociateHead.original.next site =
      cast (congrArg (Supplied body) (frame.original.reassociateHead_prefix_eq site).symm)
        (frame.original.next (frame.original.source.raw.reassociateSites.symm site)) := rfl

theorem InstantiationFrame.reassociateHead_currentHead
    (frame : InstantiationFrame (source := source) (.call annotation prescribed body)) :
    headProgram frame.reassociateHead.current = (headProgram frame.original.reassociateHead).subst frame.table :=
  headProgram_substitution frame.original.reassociateHead frame.table frame.snapshot rfl

theorem InstantiationFrame.reassociateHead_currentSource_raw
    (frame : InstantiationFrame (source := source) (.call annotation prescribed body)) :
    frame.reassociateHead.current.source.raw = frame.current.source.raw.reassociate :=
  frame.original.reassociateHeadSubst_raw frame.table frame.snapshot

theorem InstantiationFrame.reassociateHead_currentNext
    (frame : InstantiationFrame (source := source) (.call annotation prescribed body))
    (site : Scheduled.Site frame.current.source.raw.reassociate) :
    HEq (frame.reassociateHead.current.next
        (frame.original.reassociateHeadSubstSiteEquiv frame.table frame.snapshot site))
      (frame.current.reassociateHead.next site) :=
  frame.original.reassociateHeadSubst_next frame.table frame.snapshot site

def ParentVector.reassociateHead {m n q : Nat} (view : ParentVector frame m n q) :
    ParentVector frame.reassociateHead m n q :=
  ⟨frame.reassociateHeadRefs n view.point, fun index => frame.reassociateHeadRefs m (view.parents index)⟩

theorem ParentVector.reassociateHead_point {m n q : Nat} (view : ParentVector frame m n q) :
    view.reassociateHead.point = frame.reassociateHeadRefs n view.point := rfl

theorem ParentVector.reassociateHead_parents {m n q : Nat} (view : ParentVector frame m n q) (index : Fin q) :
    view.reassociateHead.parents index = frame.reassociateHeadRefs m (view.parents index) := rfl

theorem ParentVector.reassociateHead_currentAt {m n q : Nat} (view : ParentVector frame m n q) (index : Fin q) :
    view.reassociateHead.currentAt index = frame.reassociateHeadCurrentEquiv m (view.currentAt index) :=
  Ref.reassociateHead_current (view.parents index)

theorem ParentVector.reassociateHead_alias_iff {m n q : Nat} (view : ParentVector frame m n q)
    (first second : Fin q) :
    view.reassociateHead.parents first = view.reassociateHead.parents second ↔ view.parents first = view.parents second :=
  Ref.reassociateHead_eq_iff _ _

theorem ParentVector.reassociateHead_ownParents {m n : Nat} (bounded : m ≤ n)
    (point : Ref frame n) (q : Nat) :
    (ParentVector.ownParents bounded point q).reassociateHead =
      ParentVector.ownParents bounded (frame.reassociateHeadRefs n point) q := by
  change ParentVector.mk _ _ = ParentVector.mk _ _
  congr 1
  funext index
  exact (Ref.reassociateHead_parent bounded point).symm

def ChildParentVector.reassociateHead {m n : Nat} {expression valueOrigin : Expr}
    {read : Has ((Code.call family origin code continuation).prefixContext target n)
      expression (.value .ordinal valueOrigin)} (view : ChildParentVector frame m n read) :
    ChildParentVector frame.reassociateHead m n read :=
  ⟨frame.reassociateHeadRefs n view.point, fun index => frame.reassociateHeadRefs m
    (view.parents (Fin.cast (congrArg (fun packet : Packet .ordinal => packet.2.val)
      (Ref.reassociateHead_originalPacket view.point read)) index))⟩

theorem ChildParentVector.reassociateHead_point {m n : Nat} {expression valueOrigin : Expr}
    {read : Has ((Code.call family origin code continuation).prefixContext target n)
      expression (.value .ordinal valueOrigin)} (view : ChildParentVector frame m n read) :
    view.reassociateHead.point = frame.reassociateHeadRefs n view.point := rfl

theorem ChildParentVector.reassociateHead_parents {m n : Nat} {expression valueOrigin : Expr}
    {read : Has ((Code.call family origin code continuation).prefixContext target n)
      expression (.value .ordinal valueOrigin)} (view : ChildParentVector frame m n read)
    (index : Fin (view.point.originalPacket read).2.val) :
    view.reassociateHead.parents (Fin.cast
        (congrArg (fun packet : Packet .ordinal => packet.2.val) (Ref.reassociateHead_originalPacket view.point read)).symm index) =
      frame.reassociateHeadRefs m (view.parents index) := by
  change frame.reassociateHeadRefs m (view.parents _) = frame.reassociateHeadRefs m (view.parents index)
  apply congrArg (fun selected => frame.reassociateHeadRefs m (view.parents selected))
  apply Fin.ext
  rfl

theorem ChildParentVector.reassociateHead_currentAt {m n : Nat} {expression valueOrigin : Expr}
    {read : Has ((Code.call family origin code continuation).prefixContext target n)
      expression (.value .ordinal valueOrigin)} (view : ChildParentVector frame m n read)
    (index : Fin (view.reassociateHead.point.currentPacket read).2.val) :
    view.reassociateHead.currentAt index = frame.reassociateHeadCurrentEquiv m
      (view.currentAt (Fin.cast (congrArg (fun packet : Packet .ordinal => packet.2.val)
        (Ref.reassociateHead_currentPacket view.point read)) index)) := by
  change (frame.reassociateHeadRefs m (view.parents _)).current = _
  rw [Ref.reassociateHead_current]
  apply congrArg (fun selected => frame.reassociateHeadCurrentEquiv m (view.parents selected).current)
  apply Fin.ext
  rfl

theorem ChildParentVector.reassociateHead_alias_iff {m n : Nat} {expression valueOrigin : Expr}
    {read : Has ((Code.call family origin code continuation).prefixContext target n)
      expression (.value .ordinal valueOrigin)} (view : ChildParentVector frame m n read)
    (first second : Fin (view.point.originalPacket read).2.val) :
    view.reassociateHead.parents (Fin.cast
        (congrArg (fun packet : Packet .ordinal => packet.2.val) (Ref.reassociateHead_originalPacket view.point read)).symm first) =
      view.reassociateHead.parents (Fin.cast
        (congrArg (fun packet : Packet .ordinal => packet.2.val) (Ref.reassociateHead_originalPacket view.point read)).symm second) ↔
      view.parents first = view.parents second := by
  rw [view.reassociateHead_parents, view.reassociateHead_parents]
  exact Ref.reassociateHead_eq_iff _ _

end Observations

end Minerva.Affect.DependentCode.Nested.OwnerView

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHeadRefs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHeadRefs

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHeadCurrentEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHeadCurrentEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_current' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_current

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_originalSnapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_originalSnapshot

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_originalPacket' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_originalPacket

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_parent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_parent

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_currentBank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_currentBank

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_currentRoute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_currentRoute

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_currentSnapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_currentSnapshot

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_currentPacket' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_currentPacket

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_originalPlan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_originalPlan

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_currentPlan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_currentPlan

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_currentCaptures' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_currentCaptures

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_inputs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_inputs

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_original

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_inverse

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_inverse_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_inverse_inverse

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_eq_iff

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_parent_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_parent_inverse

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_square

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHeadCurrentTransport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHeadCurrentTransport

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHeadCurrentTransport_cutEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHeadCurrentTransport_cutEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_currentRoute_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_currentRoute_inverse

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_originalBank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_originalBank

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_originalQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_originalQuery

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_currentQuery' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_currentQuery

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_originalBank_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_originalBank_inverse

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_currentBank_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_currentBank_inverse

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_originalQuery_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_originalQuery_inverse

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_currentQuery_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_currentQuery_inverse

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_currentRelease' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_currentRelease

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_currentRelease_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_currentRelease_inverse

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_currentRestrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_currentRestrict

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_currentRestrict_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_currentRestrict_inverse

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_originalRelease' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_originalRelease

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_currentRelease' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_currentRelease

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_formation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_formation

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_originalCaptures' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.Ref.reassociateHead_originalCaptures

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_source

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_next' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_next

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_currentHead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_currentHead

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_currentSource_raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_currentSource_raw

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_currentNext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.InstantiationFrame.reassociateHead_currentNext

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.ParentVector.reassociateHead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.ParentVector.reassociateHead

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.ParentVector.reassociateHead_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.ParentVector.reassociateHead_point

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.ParentVector.reassociateHead_parents' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.ParentVector.reassociateHead_parents

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.ParentVector.reassociateHead_currentAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.ParentVector.reassociateHead_currentAt

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.ParentVector.reassociateHead_alias_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.ParentVector.reassociateHead_alias_iff

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.ParentVector.reassociateHead_ownParents' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.ParentVector.reassociateHead_ownParents

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.ChildParentVector.reassociateHead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.ChildParentVector.reassociateHead

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.ChildParentVector.reassociateHead_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.ChildParentVector.reassociateHead_point

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.ChildParentVector.reassociateHead_parents' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.ChildParentVector.reassociateHead_parents

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.ChildParentVector.reassociateHead_currentAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.ChildParentVector.reassociateHead_currentAt

/-- info: 'Minerva.Affect.DependentCode.Nested.OwnerView.ChildParentVector.reassociateHead_alias_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.OwnerView.ChildParentVector.reassociateHead_alias_iff
