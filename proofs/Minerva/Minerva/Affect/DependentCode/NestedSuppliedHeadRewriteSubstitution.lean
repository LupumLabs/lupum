import Minerva.Affect.DependentCode.NestedSuppliedHeadRewrites
import Minerva.Affect.DependentCode.NestedRowIsomorphismSubstitution

/-! Reassociation and typed substitution retain the same original next plan.
The comparison follows the actual head-code cast and dependent child indices. -/

namespace Minerva.Affect.DependentCode.Nested

open Minerva.Affect.ScheduleBank
open scoped Classical

set_option backward.isDefEq.respectTransparency false

private theorem extension_eq {ctx : Context} {family : Family} {origin : Expr}
    {firstCode secondCode : Scheduled.Code} (annotation : Has ctx origin (.read family.domain))
    (first : Scheduled.Formed ctx family origin firstCode)
    (second : Scheduled.Formed ctx family origin secondCode) (snapshot : LawfulPackets ctx)
    (left : Scheduled.Site firstCode) (right : Scheduled.Site secondCode)
    (same : Scheduled.evalSite first snapshot.env () left = Scheduled.evalSite second snapshot.env () right) :
    extendAt annotation first snapshot left = extendAt annotation second snapshot right := by
  have complete := (whole_childAt annotation first snapshot left).trans
    (same.trans (whole_childAt annotation second snapshot right).symm)
  exact congrArg (extend annotation snapshot) (eq_of_heq (Sigma.mk.inj complete).2)

private theorem eval_cast {ctx : Context} {family : Family} {origin : Expr}
    {firstCode secondCode : Scheduled.Code} (same : firstCode = secondCode)
    (first : Scheduled.Formed ctx family origin firstCode)
    (second : Scheduled.Formed ctx family origin secondCode) (snapshot : LawfulPackets ctx)
    (site : Scheduled.Site secondCode) :
    Scheduled.evalSite first snapshot.env () ((Equiv.cast (congrArg Scheduled.Site same)).symm site) =
      Scheduled.evalSite second snapshot.env () site := by
  cases same
  exact Scheduled.evalSite_coherent first second snapshot.env () site

private theorem castCode_heq {ctx : Context} {code other : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (same : code = other) (supplied : Supplied formed snapshot) :
    HEq (supplied.castCode same) supplied := by cases same; rfl

private theorem substAt_congr {source target : Context} {code : Code} {formed : Formed target code}
    {firstRoot secondRoot : LawfulPackets target} (first : Supplied formed firstRoot)
    (second : Supplied formed secondRoot) (roots : firstRoot = secondRoot) (plans : HEq first second)
    (σ : TypedSubst source target) {firstCurrent secondCurrent : LawfulPackets source}
    (current : firstCurrent = secondCurrent)
    (firstRelated : pullSnapshot σ firstCurrent = firstRoot)
    (secondRelated : pullSnapshot σ secondCurrent = secondRoot) :
    HEq (first.substAt σ firstCurrent firstRelated) (second.substAt σ secondCurrent secondRelated) := by
  cases roots
  cases current
  cases eq_of_heq plans
  rfl

private theorem dependent_heq {α : Type} {β : α → Type} (function : (a : α) → β a)
    {first second : α} (same : first = second) : HEq (function first) (function second) := by
  cases same
  rfl

private def childEquiv {ctx : Context} {code : Code} {formed : Formed ctx code}
    {firstRoot secondRoot : LawfulPackets ctx} (first : Supplied formed firstRoot)
    (second : Supplied formed secondRoot) (roots : firstRoot = secondRoot) (same : HEq first second) :
    first.Token ≃ second.Token := by
  cases roots
  cases eq_of_heq same
  exact Equiv.refl _

private theorem child_bank {ctx : Context} {code : Code} {formed : Formed ctx code}
    {firstRoot secondRoot : LawfulPackets ctx} (first : Supplied formed firstRoot)
    (second : Supplied formed secondRoot) (roots : firstRoot = secondRoot) (same : HEq first second) :
    Bank.map (childEquiv first second roots same) first.bank = second.bank := by
  cases roots
  cases eq_of_heq same
  exact Bank.map_id _

private theorem child_release {ctx : Context} {code : Code} {formed : Formed ctx code}
    {firstRoot secondRoot : LawfulPackets ctx} (first : Supplied formed firstRoot)
    (second : Supplied formed secondRoot) (roots : firstRoot = secondRoot) (same : HEq first second)
    (token : first.Token) :
    second.release (childEquiv first second roots same token) = first.release token := by
  cases roots
  cases eq_of_heq same
  rfl

private theorem child_final {ctx : Context} {code : Code} {formed : Formed ctx code}
    {firstRoot secondRoot : LawfulPackets ctx} (first : Supplied formed firstRoot)
    (second : Supplied formed secondRoot) (roots : firstRoot = secondRoot) (same : HEq first second)
    (token : first.Token) :
    second.final (childEquiv first second roots same token) = first.final token := by
  cases roots
  cases eq_of_heq same
  rfl

private theorem child_prefix {ctx : Context} {code : Code} {formed : Formed ctx code}
    {firstRoot secondRoot : LawfulPackets ctx} (first : Supplied formed firstRoot)
    (second : Supplied formed secondRoot) (roots : firstRoot = secondRoot) (same : HEq first second)
    (token : first.Token) (depth : Nat) :
    second.prefixSnapshot (childEquiv first second roots same token) depth = first.prefixSnapshot token depth := by
  cases roots
  cases eq_of_heq same
  rfl

private def childCutEquiv {ctx : Context} {code : Code} {formed : Formed ctx code}
    {firstRoot secondRoot : LawfulPackets ctx} (first : Supplied formed firstRoot)
    (second : Supplied formed secondRoot) (roots : firstRoot = secondRoot) (same : HEq first second)
    (depth : Nat) : (first.take depth).Token ≃ (second.take depth).Token := by
  cases roots
  cases eq_of_heq same
  exact Equiv.refl _

private theorem child_cut {ctx : Context} {code : Code} {formed : Formed ctx code}
    {firstRoot secondRoot : LawfulPackets ctx} (first : Supplied formed firstRoot)
    (second : Supplied formed secondRoot) (roots : firstRoot = secondRoot) (same : HEq first second)
    (token : first.Token) (depth : Nat) :
    childCutEquiv first second roots same depth (first.cut depth token) =
      second.cut depth (childEquiv first second roots same token) := by
  cases roots
  cases eq_of_heq same
  rfl

private theorem child_cut_release {ctx : Context} {code : Code} {formed : Formed ctx code}
    {firstRoot secondRoot : LawfulPackets ctx} (first : Supplied formed firstRoot)
    (second : Supplied formed secondRoot) (roots : firstRoot = secondRoot) (same : HEq first second)
    (depth : Nat) (token : (first.take depth).Token) :
    (second.take depth).release (childCutEquiv first second roots same depth token) =
      (first.take depth).release token := by
  cases roots
  cases eq_of_heq same
  rfl

private theorem child_cut_bank {ctx : Context} {code : Code} {formed : Formed ctx code}
    {firstRoot secondRoot : LawfulPackets ctx} (first : Supplied formed firstRoot)
    (second : Supplied formed secondRoot) (roots : firstRoot = secondRoot) (same : HEq first second)
    (depth : Nat) :
    Bank.map (childCutEquiv first second roots same depth) (first.take depth).bank = (second.take depth).bank := by
  cases roots
  cases eq_of_heq same
  exact Bank.map_id _

private theorem child_cut_final {ctx : Context} {code : Code} {formed : Formed ctx code}
    {firstRoot secondRoot : LawfulPackets ctx} (first : Supplied formed firstRoot)
    (second : Supplied formed secondRoot) (roots : firstRoot = secondRoot) (same : HEq first second)
    (depth : Nat) (token : (first.take depth).Token) :
    (second.take depth).final (childCutEquiv first second roots same depth token) = (first.take depth).final token := by
  cases roots
  cases eq_of_heq same
  rfl

private theorem child_restrict {ctx : Context} {code : Code} {formed : Formed ctx code}
    {firstRoot secondRoot : LawfulPackets ctx} (first : Supplied formed firstRoot)
    (second : Supplied formed secondRoot) (roots : firstRoot = secondRoot) (same : HEq first second)
    (m n : Nat) (bounded : m ≤ n) (token : (first.take n).Token) :
    second.restrictCut m n bounded (childCutEquiv first second roots same n token) =
      childCutEquiv first second roots same m (first.restrictCut m n bounded token) := by
  cases roots
  cases eq_of_heq same
  rfl

private theorem siteBank_cast {first second : Scheduled.Code} (same : first = second) :
    Bank.map (Equiv.cast (congrArg Scheduled.Site same)) (siteBank first) = siteBank second := by
  cases same
  exact Bank.map_id _

private theorem site_release_cast {first second : Scheduled.Code} (same : first = second)
    (site : Scheduled.Site first) : (Equiv.cast (congrArg Scheduled.Site same) site).release = site.release := by
  cases same
  rfl

private theorem token_mem_bank {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot) (token : supplied.Token) :
    token ∈ List.map Event.value supplied.bank := by
  obtain ⟨event, retained, _, same⟩ := Bank.mem_query.mp
    ((supplied.mem_query_iff token (supplied.release token)).mpr le_rfl)
  exact List.mem_map.mpr ⟨event, retained, same⟩

section Call

variable {ctx : Context} {family : Family} {origin : Expr}
  {code : Scheduled.Code} {continuation : Code}
  {annotation : Has ctx origin (.read family.domain)}
  {prescribed : Scheduled.Formed ctx family origin code}
  {body : Formed (ctx ++ [⟨family, origin⟩]) continuation} {snapshot : LawfulPackets ctx}

private def headCutEquiv (supplied : Supplied (.call annotation prescribed body) snapshot) (depth : Nat) :
    (supplied.take (depth + 1)).Token ≃
      ((site : Scheduled.Site supplied.source.raw) × ((supplied.next site).take depth).Token) := by
  cases supplied
  exact Equiv.refl _

private theorem headCut_cut (supplied : Supplied (.call annotation prescribed body) snapshot)
    (token : supplied.Token) (depth : Nat) :
    headCutEquiv supplied depth (supplied.cut (depth + 1) token) =
      ⟨(supplied.headEquiv token).1, (supplied.next (supplied.headEquiv token).1).cut depth
        (supplied.headEquiv token).2⟩ := by cases supplied; rfl

private theorem headCut_release (supplied : Supplied (.call annotation prescribed body) snapshot)
    (depth : Nat) (token : (supplied.take (depth + 1)).Token) :
    (supplied.take (depth + 1)).release token = max (headCutEquiv supplied depth token).1.release
      (((supplied.next (headCutEquiv supplied depth token).1).take depth).release
        (headCutEquiv supplied depth token).2) := by cases supplied; rfl

private theorem headCut_bank (supplied : Supplied (.call annotation prescribed body) snapshot) (depth : Nat) :
    Bank.map (headCutEquiv supplied depth) (supplied.take (depth + 1)).bank =
      Bank.bindSigma (siteBank supplied.source.raw) (fun site => ((supplied.next site).take depth).bank) := by
  cases supplied
  exact Bank.map_id _

private theorem headCut_final (supplied : Supplied (.call annotation prescribed body) snapshot)
    (depth : Nat) (token : (supplied.take (depth + 1)).Token) :
    (supplied.take (depth + 1)).final token =
      ((supplied.next (headCutEquiv supplied depth token).1).take depth).final
        (headCutEquiv supplied depth token).2 := by cases supplied; rfl

private theorem headCut_restrict (supplied : Supplied (.call annotation prescribed body) snapshot)
    (m n : Nat) (bounded : m + 1 ≤ n + 1) (token : (supplied.take (n + 1)).Token) :
    headCutEquiv supplied m (supplied.restrictCut (m + 1) (n + 1) bounded token) =
      ⟨(headCutEquiv supplied n token).1,
        (supplied.next (headCutEquiv supplied n token).1).restrictCut m n
          (Nat.le_of_succ_le_succ bounded) (headCutEquiv supplied n token).2⟩ := by cases supplied; rfl

private theorem headCut_zero_final (supplied : Supplied (.call annotation prescribed body) snapshot)
    (token : (supplied.take 0).Token) : (supplied.take 0).final token = snapshot := by cases supplied; rfl

private theorem headCut_zero_unique (supplied : Supplied (.call annotation prescribed body) snapshot)
    (first second : (supplied.take 0).Token) : first = second := by
  cases supplied
  cases first
  cases second
  rfl

private theorem headMap_final (first second : Supplied (.call annotation prescribed body) snapshot)
    (parent : Scheduled.Site first.source.raw ≃ Scheduled.Site second.source.raw)
    (children : ∀ depth site, ((first.next site).take depth).Token ≃ ((second.next (parent site)).take depth).Token)
    (preserved : ∀ depth site token, ((second.next (parent site)).take depth).final (children depth site token) =
      ((first.next site).take depth).final token)
    (depth : Nat) (token : (first.take (depth + 1)).Token) :
    (second.take (depth + 1)).final ((headCutEquiv second depth).symm
      ((Equiv.sigmaCongr parent (children depth)) (headCutEquiv first depth token))) =
        (first.take (depth + 1)).final token := by
  rw [headCut_final, Equiv.apply_symm_apply, headCut_final]
  exact preserved depth _ _

private theorem headMap_natural (first second : Supplied (.call annotation prescribed body) snapshot)
    (parent : Scheduled.Site first.source.raw ≃ Scheduled.Site second.source.raw)
    (children : ∀ depth site, ((first.next site).take depth).Token ≃ ((second.next (parent site)).take depth).Token)
    (coherent : ∀ m n (bounded : m ≤ n) site token,
      (second.next (parent site)).restrictCut m n bounded (children n site token) =
        children m site ((first.next site).restrictCut m n bounded token))
    (m n : Nat) (bounded : m ≤ n) (token : (first.take (n + 1)).Token) :
    second.restrictCut (m + 1) (n + 1) (Nat.succ_le_succ bounded)
        ((headCutEquiv second n).symm ((Equiv.sigmaCongr parent (children n)) (headCutEquiv first n token))) =
      (headCutEquiv second m).symm ((Equiv.sigmaCongr parent (children m))
        (headCutEquiv first m (first.restrictCut (m + 1) (n + 1) (Nat.succ_le_succ bounded) token))) := by
  apply (headCutEquiv second m).injective
  rw [headCut_restrict, Equiv.apply_symm_apply, Equiv.apply_symm_apply, headCut_restrict]
  exact congrArg (fun tail => (⟨parent (headCutEquiv first n token).1, tail⟩ :
    (site : Scheduled.Site second.source.raw) × ((second.next site).take m).Token)) (coherent m n bounded _ _)

end Call


section Head

variable {source target : Context} {family : Family} {origin : Expr}
  {code : Scheduled.Code} {continuation : Code}
  {annotation : Has target origin (.read family.domain)}
  {prescribed : Scheduled.Formed target family origin code}
  {body : Formed (target ++ [⟨family, origin⟩]) continuation}

private theorem subst_head_raw
    (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot)) :
    let changed := @Supplied.subst source target (.call family origin code continuation)
      (@Formed.call target family origin code continuation annotation prescribed body) σ snapshot supplied
    changed.source.raw = supplied.source.raw.subst σ.data.root.raw σ.data.image := by
  cases supplied
  rfl

private theorem subst_next_original
    (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot)) :
    let changed := @Supplied.subst source target (.call family origin code continuation)
      (@Formed.call target family origin code continuation annotation prescribed body) σ snapshot supplied
    ∀ site : Scheduled.Site changed.source.raw,
    ∃ related : pullSnapshot (σ.lift family origin annotation)
        (extendAt (σ.applyHas annotation) changed.source.formed snapshot site) =
      extendAt annotation supplied.source.formed (pullSnapshot σ snapshot)
        ((Scheduled.Site.substEquiv supplied.source.raw σ.data.root.raw σ.data.image).symm
          ((Equiv.cast (congrArg Scheduled.Site (subst_head_raw σ snapshot supplied))) site)),
    HEq (changed.next site)
      ((supplied.next ((Scheduled.Site.substEquiv supplied.source.raw σ.data.root.raw σ.data.image).symm
          ((Equiv.cast (congrArg Scheduled.Site (subst_head_raw σ snapshot supplied))) site))).substAt
        (σ.lift family origin annotation)
        (extendAt (σ.applyHas annotation) changed.source.formed snapshot site) related) := by
  dsimp only
  intro site
  cases supplied with
  | call annotation prescribed body original actual compatible next =>
      have related := extendAt_substitution annotation actual.formed σ snapshot
        ((Scheduled.Site.substEquiv actual.raw σ.data.root.raw σ.data.image).symm site)
      rw [Equiv.apply_symm_apply] at related
      exact ⟨related, castCode_heq _ _⟩

def Supplied.reassociateHeadThenSubst (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot)) :=
  supplied.reassociateHead.subst σ snapshot

def Supplied.substThenReassociateHead (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot)) :=
  (supplied.subst σ snapshot).reassociateHead

theorem Supplied.reassociateHeadSubst_raw (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot)) :
    (supplied.reassociateHeadThenSubst σ snapshot).source.raw =
      (supplied.substThenReassociateHead σ snapshot).source.raw := by
  cases supplied
  exact Scheduled.Code.reassociate_substitution _ _ _

def Supplied.reassociateHeadSubstSiteEquiv (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot)) :
    Scheduled.Site (supplied.substThenReassociateHead σ snapshot).source.raw ≃
      Scheduled.Site (supplied.reassociateHeadThenSubst σ snapshot).source.raw :=
  (Equiv.cast (congrArg Scheduled.Site (supplied.reassociateHeadSubst_raw σ snapshot))).symm

theorem Supplied.reassociateHeadSubst_prefix_eq (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot))
    (site : Scheduled.Site (supplied.substThenReassociateHead σ snapshot).source.raw) :
    extendAt (σ.applyHas annotation) (supplied.reassociateHeadThenSubst σ snapshot).source.formed snapshot
        (supplied.reassociateHeadSubstSiteEquiv σ snapshot site) =
      extendAt (σ.applyHas annotation) (supplied.substThenReassociateHead σ snapshot).source.formed snapshot site :=
  extension_eq _ _ _ _ _ _ (eval_cast (supplied.reassociateHeadSubst_raw σ snapshot) _ _ _ site)

theorem Supplied.reassociateHeadSubst_next (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot))
    (site : Scheduled.Site (supplied.substThenReassociateHead σ snapshot).source.raw) :
    HEq ((supplied.reassociateHeadThenSubst σ snapshot).next
        (supplied.reassociateHeadSubstSiteEquiv σ snapshot site))
      ((supplied.substThenReassociateHead σ snapshot).next site) := by
  cases supplied with
  | call annotation prescribed body original actual compatible next =>
      let original := Supplied.call (family := family) annotation prescribed body (pullSnapshot σ snapshot) actual compatible next
      let changed := original.subst σ snapshot
      let A := original.reassociateHeadThenSubst σ snapshot
      let B := original.substThenReassociateHead σ snapshot
      let H := original.reassociateHeadSubstSiteEquiv σ snapshot
      let old := (Scheduled.Site.substEquiv actual.raw σ.data.root.raw σ.data.image).symm
        ((actual.raw.subst σ.data.root.raw σ.data.image).reassociateSites.symm site)
      let rewrittenOld := (Scheduled.Site.substEquiv actual.raw.reassociate σ.data.root.raw σ.data.image).symm
        (H site)
      have oldSites : actual.raw.reassociateSites.symm rewrittenOld = old := by
        have square := actual.raw.reassociateSites_substitution_inverse σ.data.root.raw σ.data.image site
        exact (congrArg actual.raw.reassociateSites.symm square).trans
          (actual.raw.reassociateSites.symm_apply_apply old)
      obtain ⟨relatedA, planA⟩ := subst_next_original σ snapshot original.reassociateHead (H site)
      obtain ⟨relatedB, planB⟩ := subst_next_original σ snapshot original
        ((actual.raw.subst σ.data.root.raw σ.data.image).reassociateSites.symm site)
      have originalRoots := original.reassociateHead_prefix_eq rewrittenOld
      have originalPlans : HEq (original.reassociateHead.next rewrittenOld)
          (next (actual.raw.reassociateSites.symm rewrittenOld)) := cast_heq _ _
      have sameCurrent : extendAt (σ.applyHas annotation) A.source.formed snapshot (H site) =
          extendAt (σ.applyHas annotation) (actual.subst σ).formed snapshot
            ((actual.raw.subst σ.data.root.raw σ.data.image).reassociateSites.symm site) :=
        (original.reassociateHeadSubst_prefix_eq σ snapshot site).trans
          (changed.reassociateHead_prefix_eq site)
      have parentRoots := congrArg (extendAt annotation actual.formed (pullSnapshot σ snapshot)) oldSites
      have parentPlans : HEq (next (actual.raw.reassociateSites.symm rewrittenOld)) (next old) := by
        exact dependent_heq next oldSites
      have childSame := substAt_congr (original.reassociateHead.next rewrittenOld) (next old)
        (originalRoots.trans parentRoots) (originalPlans.trans parentPlans)
        (σ.lift family origin annotation) sameCurrent relatedA relatedB
      have retained : HEq (B.next site)
          (changed.next ((actual.raw.subst σ.data.root.raw σ.data.image).reassociateSites.symm site)) :=
        cast_heq _ _
      exact planA.trans (childSame.trans (planB.symm.trans retained.symm))

private def nextComparison (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot))
    (site : Scheduled.Site (supplied.substThenReassociateHead σ snapshot).source.raw) :
    ((supplied.substThenReassociateHead σ snapshot).next site).Token ≃
      ((supplied.reassociateHeadThenSubst σ snapshot).next
        (supplied.reassociateHeadSubstSiteEquiv σ snapshot site)).Token :=
  childEquiv _ _ (supplied.reassociateHeadSubst_prefix_eq σ snapshot site).symm
    (supplied.reassociateHeadSubst_next σ snapshot site).symm

def Supplied.reassociateHeadSubstEquiv (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot)) :
    (supplied.substThenReassociateHead σ snapshot).Token ≃ (supplied.reassociateHeadThenSubst σ snapshot).Token :=
  (supplied.substThenReassociateHead σ snapshot).headEquiv.trans
    ((Equiv.sigmaCongr (supplied.reassociateHeadSubstSiteEquiv σ snapshot) (nextComparison σ snapshot supplied)).trans
      (supplied.reassociateHeadThenSubst σ snapshot).headEquiv.symm)

theorem Supplied.reassociateHeadSubst_parent (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot))
    (token : (supplied.substThenReassociateHead σ snapshot).Token) :
    ((supplied.reassociateHeadThenSubst σ snapshot).headEquiv
        (supplied.reassociateHeadSubstEquiv σ snapshot token)).1 =
      supplied.reassociateHeadSubstSiteEquiv σ snapshot
        ((supplied.substThenReassociateHead σ snapshot).headEquiv token).1 := by
  change ((supplied.reassociateHeadThenSubst σ snapshot).headEquiv
    ((supplied.reassociateHeadThenSubst σ snapshot).headEquiv.symm _)).1 = _
  rw [Equiv.apply_symm_apply]
  rfl

theorem Supplied.reassociateHeadSubst_bank (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot)) :
    Bank.map (supplied.reassociateHeadSubstEquiv σ snapshot) (supplied.substThenReassociateHead σ snapshot).bank =
      (supplied.reassociateHeadThenSubst σ snapshot).bank := by
  let A := supplied.reassociateHeadThenSubst σ snapshot
  let B := supplied.substThenReassociateHead σ snapshot
  let H := supplied.reassociateHeadSubstSiteEquiv σ snapshot
  have branches := Bank.bindSigma_naturality H (fun site token => nextComparison σ snapshot supplied site token)
    (siteBank B.source.raw) (fun site => (B.next site).bank) (fun site => (A.next site).bank)
    (fun site => child_bank _ _ _ _)
  have head : Bank.map H (siteBank B.source.raw) = siteBank A.source.raw :=
    siteBank_cast (supplied.reassociateHeadSubst_raw σ snapshot).symm
  change Bank.map (Equiv.sigmaCongr H (nextComparison σ snapshot supplied))
      (Bank.bindSigma (siteBank B.source.raw) (fun site => (B.next site).bank)) =
    Bank.bindSigma (Bank.map H (siteBank B.source.raw)) (fun site => (A.next site).bank) at branches
  change Bank.map (A.headEquiv.symm ∘ (Equiv.sigmaCongr H (nextComparison σ snapshot supplied)) ∘ B.headEquiv)
    B.bank = A.bank
  rw [← Bank.map_map, ← Bank.map_map, B.head_bank, branches, head, ← A.head_bank, Bank.map_map]
  have inverse : A.headEquiv.symm ∘ A.headEquiv = id := funext A.headEquiv.symm_apply_apply
  rw [inverse, Bank.map_id]

theorem Supplied.reassociateHeadSubst_query (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot)) (endpoint : Nat) :
    ((supplied.substThenReassociateHead σ snapshot).bank.query endpoint).map
        (supplied.reassociateHeadSubstEquiv σ snapshot) =
      (supplied.reassociateHeadThenSubst σ snapshot).bank.query endpoint := by
  rw [← Bank.query_map, supplied.reassociateHeadSubst_bank]

theorem Supplied.reassociateHeadSubst_release (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot))
    (token : (supplied.substThenReassociateHead σ snapshot).Token) :
    (supplied.reassociateHeadThenSubst σ snapshot).release (supplied.reassociateHeadSubstEquiv σ snapshot token) =
      (supplied.substThenReassociateHead σ snapshot).release token := by
  rw [Supplied.head_release, Supplied.head_release]
  change max
    (((supplied.reassociateHeadThenSubst σ snapshot).headEquiv
      ((supplied.reassociateHeadThenSubst σ snapshot).headEquiv.symm _)).1.release) _ = _
  rw [Equiv.apply_symm_apply]
  exact congrArg₂ max (site_release_cast (supplied.reassociateHeadSubst_raw σ snapshot).symm _)
    (child_release _ _ _ _ _)

theorem Supplied.reassociateHeadSubst_final (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot))
    (token : (supplied.substThenReassociateHead σ snapshot).Token) :
    (supplied.reassociateHeadThenSubst σ snapshot).final (supplied.reassociateHeadSubstEquiv σ snapshot token) =
      (supplied.substThenReassociateHead σ snapshot).final token := by
  rw [Supplied.head_final, Supplied.head_final]
  simp only [reassociateHeadSubstEquiv, Equiv.trans_apply]
  exact child_final _ _ _ _ _

theorem Supplied.reassociateHeadSubst_prefix (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot))
    (token : (supplied.substThenReassociateHead σ snapshot).Token) (depth : Nat) :
    (supplied.reassociateHeadThenSubst σ snapshot).prefixSnapshot
        (supplied.reassociateHeadSubstEquiv σ snapshot token) depth =
      (supplied.substThenReassociateHead σ snapshot).prefixSnapshot token depth := by
  cases depth with
  | zero =>
      cases supplied
      rfl
  | succ depth =>
      rw [Supplied.head_prefix, Supplied.head_prefix]
      simp only [reassociateHeadSubstEquiv, Equiv.trans_apply]
      exact child_prefix _ _ _ _ _ depth

/-- The structural comparison reaches the original reassociated occurrence on both routes. -/
theorem Supplied.reassociateHeadSubst_square (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot))
    (token : (supplied.subst σ snapshot).Token) :
    supplied.reassociateHead.tokenPullEquiv σ snapshot
        (supplied.reassociateHeadSubstEquiv σ snapshot
          ((supplied.subst σ snapshot).reassociateHeadEquiv token)) =
      supplied.reassociateHeadEquiv (supplied.tokenPullEquiv σ snapshot token) := by
  let S := supplied.subst σ snapshot
  let P := supplied.tokenPullEquiv σ snapshot
  let Q := supplied.reassociateHead.tokenPullEquiv σ snapshot
  let C := supplied.reassociateHeadSubstEquiv σ snapshot
  let R := S.reassociateHeadEquiv
  let originalR := supplied.reassociateHeadEquiv
  have compared : Bank.map C S.reassociateHead.bank = (supplied.reassociateHeadThenSubst σ snapshot).bank :=
    supplied.reassociateHeadSubst_bank σ snapshot
  have pulled : Bank.map Q (supplied.reassociateHeadThenSubst σ snapshot).bank = supplied.reassociateHead.bank :=
    supplied.reassociateHead.bank_substitution σ snapshot
  have first : Bank.map (Q ∘ C ∘ R) S.bank = supplied.reassociateHead.bank := by
    rw [← Bank.map_map, ← Bank.map_map, S.reassociateHead_bank, compared, pulled]
  have second : Bank.map (originalR ∘ P) S.bank = supplied.reassociateHead.bank := by
    rw [← Bank.map_map, supplied.bank_substitution, supplied.reassociateHead_bank]
  have same := congrArg (List.map Event.value) (first.trans second.symm)
  have ordered : List.map (Q ∘ C ∘ R) (List.map Event.value S.bank) =
      List.map (originalR ∘ P) (List.map Event.value S.bank) := by
    simpa only [Bank.map, List.map_map, Function.comp_def] using same
  exact List.map_inj_left.mp ordered token (token_mem_bank S token)

theorem Supplied.reassociateHeadSubst_square_inverse
    (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot)) (token : supplied.Token) :
    (supplied.reassociateHeadSubstEquiv σ snapshot).symm
        ((supplied.reassociateHead.tokenPullEquiv σ snapshot).symm (supplied.reassociateHeadEquiv token)) =
      (supplied.subst σ snapshot).reassociateHeadEquiv ((supplied.tokenPullEquiv σ snapshot).symm token) := by
  apply (supplied.reassociateHeadSubstEquiv σ snapshot).injective
  apply (supplied.reassociateHead.tokenPullEquiv σ snapshot).injective
  rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    supplied.reassociateHeadSubst_square, Equiv.apply_symm_apply]

private def nextCutComparison (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot))
    (depth : Nat) (site : Scheduled.Site (supplied.substThenReassociateHead σ snapshot).source.raw) :
    (((supplied.substThenReassociateHead σ snapshot).next site).take depth).Token ≃
      (((supplied.reassociateHeadThenSubst σ snapshot).next
        (supplied.reassociateHeadSubstSiteEquiv σ snapshot site)).take depth).Token :=
  childCutEquiv _ _ (supplied.reassociateHeadSubst_prefix_eq σ snapshot site).symm
    (supplied.reassociateHeadSubst_next σ snapshot site).symm depth

private theorem nextCutComparison_final (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot)) (depth : Nat)
    (site : Scheduled.Site (supplied.substThenReassociateHead σ snapshot).source.raw)
    (token : (((supplied.substThenReassociateHead σ snapshot).next site).take depth).Token) :
    (((supplied.reassociateHeadThenSubst σ snapshot).next
        (supplied.reassociateHeadSubstSiteEquiv σ snapshot site)).take depth).final
      (nextCutComparison σ snapshot supplied depth site token) =
        (((supplied.substThenReassociateHead σ snapshot).next site).take depth).final token :=
  child_cut_final _ _ (supplied.reassociateHeadSubst_prefix_eq σ snapshot site).symm
    (supplied.reassociateHeadSubst_next σ snapshot site).symm depth token

private theorem nextCutComparison_restrict (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot))
    (m n : Nat) (bounded : m ≤ n)
    (site : Scheduled.Site (supplied.substThenReassociateHead σ snapshot).source.raw)
    (token : (((supplied.substThenReassociateHead σ snapshot).next site).take n).Token) :
    ((supplied.reassociateHeadThenSubst σ snapshot).next
        (supplied.reassociateHeadSubstSiteEquiv σ snapshot site)).restrictCut m n bounded
        (nextCutComparison σ snapshot supplied n site token) =
      nextCutComparison σ snapshot supplied m site
        (((supplied.substThenReassociateHead σ snapshot).next site).restrictCut m n bounded token) :=
  child_restrict _ _ (supplied.reassociateHeadSubst_prefix_eq σ snapshot site).symm
    (supplied.reassociateHeadSubst_next σ snapshot site).symm m n bounded token

def Supplied.reassociateHeadSubstCutEquiv (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot)) (depth : Nat) :
    ((supplied.substThenReassociateHead σ snapshot).take depth).Token ≃
      ((supplied.reassociateHeadThenSubst σ snapshot).take depth).Token := by
  cases depth with
  | zero =>
      cases supplied
      exact Equiv.refl _
  | succ depth =>
      exact (headCutEquiv (supplied.substThenReassociateHead σ snapshot) depth).trans
        ((Equiv.sigmaCongr (supplied.reassociateHeadSubstSiteEquiv σ snapshot)
          (nextCutComparison σ snapshot supplied depth)).trans
            (headCutEquiv (supplied.reassociateHeadThenSubst σ snapshot) depth).symm)

theorem Supplied.reassociateHeadSubst_cut (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot))
    (token : (supplied.substThenReassociateHead σ snapshot).Token) (depth : Nat) :
    supplied.reassociateHeadSubstCutEquiv σ snapshot depth
        ((supplied.substThenReassociateHead σ snapshot).cut depth token) =
      (supplied.reassociateHeadThenSubst σ snapshot).cut depth (supplied.reassociateHeadSubstEquiv σ snapshot token) := by
  cases depth with
  | zero => cases supplied; rfl
  | succ depth =>
      apply (headCutEquiv (supplied.reassociateHeadThenSubst σ snapshot) depth).injective
      simp only [reassociateHeadSubstCutEquiv, Equiv.trans_apply, Equiv.apply_symm_apply, headCut_cut,
        reassociateHeadSubstEquiv]
      apply Sigma.ext (by rfl)
      exact heq_of_eq (child_cut _ _ _ _ _ depth)

theorem Supplied.reassociateHeadSubst_cut_release (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot)) (depth : Nat)
    (token : ((supplied.substThenReassociateHead σ snapshot).take depth).Token) :
    ((supplied.reassociateHeadThenSubst σ snapshot).take depth).release
        (supplied.reassociateHeadSubstCutEquiv σ snapshot depth token) =
      ((supplied.substThenReassociateHead σ snapshot).take depth).release token := by
  cases depth with
  | zero => cases supplied; rfl
  | succ depth =>
      rw [headCut_release, headCut_release]
      simp only [reassociateHeadSubstCutEquiv, Equiv.trans_apply, Equiv.apply_symm_apply]
      exact congrArg₂ max (site_release_cast (supplied.reassociateHeadSubst_raw σ snapshot).symm _)
        (child_cut_release _ _ _ _ depth _)

private theorem comparison_cut_bank (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot)) (depth : Nat) :
    Bank.map (supplied.reassociateHeadSubstCutEquiv σ snapshot depth)
        ((supplied.substThenReassociateHead σ snapshot).take depth).bank =
      ((supplied.reassociateHeadThenSubst σ snapshot).take depth).bank := by
  cases depth with
  | zero => cases supplied; rfl
  | succ depth =>
      let A := supplied.reassociateHeadThenSubst σ snapshot
      let B := supplied.substThenReassociateHead σ snapshot
      let H := supplied.reassociateHeadSubstSiteEquiv σ snapshot
      have branches := Bank.bindSigma_naturality H
        (fun site token => nextCutComparison σ snapshot supplied depth site token)
        (siteBank B.source.raw) (fun site => ((B.next site).take depth).bank)
        (fun site => ((A.next site).take depth).bank) (fun site => child_cut_bank _ _ _ _ depth)
      have head : Bank.map H (siteBank B.source.raw) = siteBank A.source.raw :=
        siteBank_cast (supplied.reassociateHeadSubst_raw σ snapshot).symm
      change Bank.map (Equiv.sigmaCongr H (nextCutComparison σ snapshot supplied depth))
        (Bank.bindSigma (siteBank B.source.raw) (fun site => ((B.next site).take depth).bank)) =
          Bank.bindSigma (Bank.map H (siteBank B.source.raw))
            (fun site => ((A.next site).take depth).bank) at branches
      change Bank.map ((headCutEquiv A depth).symm ∘
        (Equiv.sigmaCongr H (nextCutComparison σ snapshot supplied depth)) ∘ headCutEquiv B depth)
          (B.take (depth + 1)).bank = (A.take (depth + 1)).bank
      rw [← Bank.map_map, ← Bank.map_map, headCut_bank, branches, head, ← headCut_bank, Bank.map_map]
      have inverse : (headCutEquiv A depth).symm ∘ headCutEquiv A depth = id :=
        funext (headCutEquiv A depth).symm_apply_apply
      rw [inverse, Bank.map_id]

private theorem comparison_cut_final (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot)) (depth : Nat)
    (token : ((supplied.substThenReassociateHead σ snapshot).take depth).Token) :
    ((supplied.reassociateHeadThenSubst σ snapshot).take depth).final
        (supplied.reassociateHeadSubstCutEquiv σ snapshot depth token) =
      ((supplied.substThenReassociateHead σ snapshot).take depth).final token := by
  cases depth with
  | zero =>
      exact (headCut_zero_final (supplied.reassociateHeadThenSubst σ snapshot) _).trans
        (headCut_zero_final (supplied.substThenReassociateHead σ snapshot) token).symm
  | succ depth =>
      exact headMap_final (supplied.substThenReassociateHead σ snapshot)
        (supplied.reassociateHeadThenSubst σ snapshot) (supplied.reassociateHeadSubstSiteEquiv σ snapshot)
        (nextCutComparison σ snapshot supplied) (nextCutComparison_final σ snapshot supplied) depth token

private theorem comparison_cut_natural (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot))
    {m n : Nat} (bounded : m ≤ n) (token : ((supplied.substThenReassociateHead σ snapshot).take n).Token) :
    (supplied.reassociateHeadThenSubst σ snapshot).restrictCut m n bounded
        (supplied.reassociateHeadSubstCutEquiv σ snapshot n token) =
      supplied.reassociateHeadSubstCutEquiv σ snapshot m
        ((supplied.substThenReassociateHead σ snapshot).restrictCut m n bounded token) := by
  cases m with
  | zero => exact headCut_zero_unique (supplied.reassociateHeadThenSubst σ snapshot) _ _
  | succ m =>
      cases n with
      | zero => simp at bounded
      | succ n =>
          exact headMap_natural (supplied.substThenReassociateHead σ snapshot)
            (supplied.reassociateHeadThenSubst σ snapshot) (supplied.reassociateHeadSubstSiteEquiv σ snapshot)
            (nextCutComparison σ snapshot supplied) (nextCutComparison_restrict σ snapshot supplied)
            m n (Nat.le_of_succ_le_succ bounded) token

def Supplied.reassociateHeadSubstTransport (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot)) :
    (supplied.substThenReassociateHead σ snapshot).Transport (supplied.reassociateHeadThenSubst σ snapshot) where
  cutEquiv := supplied.reassociateHeadSubstCutEquiv σ snapshot
  cut_bank := comparison_cut_bank σ snapshot supplied
  cut_final := comparison_cut_final σ snapshot supplied
  naturality := comparison_cut_natural σ snapshot supplied

theorem Supplied.reassociateHeadSubstTransport_tokenEquiv
    (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied (.call annotation prescribed body) (pullSnapshot σ snapshot)) :
    (supplied.reassociateHeadSubstTransport σ snapshot).tokenEquiv = supplied.reassociateHeadSubstEquiv σ snapshot := by
  apply Equiv.ext
  intro token
  apply (supplied.reassociateHeadThenSubst σ snapshot).finishEquiv.symm.injective
  rw [Supplied.finishEquiv_symm_apply, Supplied.finishEquiv_symm_apply]
  exact ((supplied.reassociateHeadSubstTransport σ snapshot).cut token _).symm.trans
    (supplied.reassociateHeadSubst_cut σ snapshot token _)

end Head

end Minerva.Affect.DependentCode.Nested

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadThenSubst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadThenSubst

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.substThenReassociateHead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.substThenReassociateHead

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubst_raw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubst_raw

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubstSiteEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubstSiteEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubst_prefix_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubst_prefix_eq

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubst_next' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubst_next

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubstEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubstEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubst_parent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubst_parent

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubst_bank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubst_bank

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubst_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubst_query

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubst_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubst_release

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubst_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubst_final

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubst_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubst_prefix

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubst_square' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubst_square

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubst_square_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubst_square_inverse

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubstCutEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubstCutEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubst_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubst_cut

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubst_cut_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubst_cut_release

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubstTransport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubstTransport

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubstTransport_tokenEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadSubstTransport_tokenEquiv
