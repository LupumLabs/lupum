import Minerva.Affect.DependentCode.NestedRowIsomorphism
import Minerva.Affect.DependentCode.NestedSuppliedTransport

/-! Reassociate one actual head source above its existing finite continuation.
Each new site keeps the old inverse site's exact dependent plan. -/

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

private theorem rewritten_query {ctx : Context} {family : Family} {origin : Expr}
    (annotation : Has ctx origin (.read family.domain)) (program : Scheduled.Program ctx family origin)
    (snapshot : LawfulPackets ctx) (endpoint : Nat) :
    queryDen (.call annotation program.reassociate.formed .done) snapshot endpoint =
      queryDen (.call annotation program.formed .done) snapshot endpoint := by
  rw [← query_one_call, ← query_one_call]
  change ((siteBank program.raw.reassociate).query endpoint).map
      (extendAt annotation program.formed.reassociate snapshot) =
    ((siteBank program.raw).query endpoint).map (extendAt annotation program.formed snapshot)
  rw [← program.raw.reassociate_bank, Bank.query_map, List.map_map]
  apply List.map_congr_left
  intro site _
  exact extension_eq annotation program.formed.reassociate program.formed snapshot _ _
    (program.formed.reassociate_packet snapshot.env () site)

private theorem site_release (code : Scheduled.Code) (site : Scheduled.Site code) :
    (code.reassociateSites site).release = site.release := by
  cases code with
  | choice first third =>
      cases first <;> cases site with
      | left inner => cases inner <;> rfl
      | right inner => rfl
  | empty => cases site
  | emit release expression => rfl
  | gate release child => rfl
  | joinCaptured children => rfl

section Head

variable {ctx : Context} {family : Family} {origin : Expr}
  {code : Scheduled.Code} {continuation : Code}
  {annotation : Has ctx origin (.read family.domain)}
  {prescribed : Scheduled.Formed ctx family origin code}
  {body : Formed (ctx ++ [⟨family, origin⟩]) continuation} {snapshot : LawfulPackets ctx}

theorem Supplied.reassociateHead_prefix_eq (supplied : Supplied (.call annotation prescribed body) snapshot)
    (site : Scheduled.Site supplied.source.raw.reassociate) :
    extendAt annotation supplied.source.reassociate.formed snapshot site =
      extendAt annotation supplied.source.formed snapshot (supplied.source.raw.reassociateSites.symm site) := by
  have packet := supplied.source.formed.reassociate_packet snapshot.env ()
    (supplied.source.raw.reassociateSites.symm site)
  rw [Equiv.apply_symm_apply] at packet
  exact extension_eq annotation _ _ snapshot _ _ packet

private theorem head_compatible (supplied : Supplied (.call annotation prescribed body) snapshot) :
    HeadCompatible annotation prescribed snapshot supplied.source := by cases supplied; assumption

def Supplied.reassociateHead (supplied : Supplied (.call annotation prescribed body) snapshot) :
    Supplied (.call annotation prescribed body) snapshot :=
  .call annotation prescribed body snapshot supplied.source.reassociate
    (fun endpoint => (congrArg List.toFinset (rewritten_query annotation supplied.source snapshot endpoint)).trans
      (head_compatible supplied endpoint))
    (fun site => cast (congrArg (Supplied body) (supplied.reassociateHead_prefix_eq site).symm)
      (supplied.next (supplied.source.raw.reassociateSites.symm site)))

theorem Supplied.reassociateHead_source (supplied : Supplied (.call annotation prescribed body) snapshot) :
    supplied.reassociateHead.source = supplied.source.reassociate := rfl

/-- This equation retains the inverse site's stored plan, rather than selecting
a continuation from equality of its evaluated parent. -/
theorem Supplied.reassociateHead_next (supplied : Supplied (.call annotation prescribed body) snapshot)
    (site : Scheduled.Site supplied.source.raw.reassociate) :
    supplied.reassociateHead.next site =
      cast (congrArg (Supplied body) (supplied.reassociateHead_prefix_eq site).symm)
        (supplied.next (supplied.source.raw.reassociateSites.symm site)) := rfl

private def headPull (supplied : Supplied (.call annotation prescribed body) snapshot) :
    supplied.reassociateHead.Token ≃ supplied.Token :=
  (Equiv.sigmaCongrRight (fun site =>
    (Supplied.castToken (supplied.reassociateHead_prefix_eq site).symm
      (supplied.next (supplied.source.raw.reassociateSites.symm site))).symm)).trans
    ((Equiv.sigmaCongrLeft supplied.source.raw.reassociateSites.symm).trans supplied.headEquiv.symm)

def Supplied.reassociateHeadEquiv (supplied : Supplied (.call annotation prescribed body) snapshot) :
    supplied.Token ≃ supplied.reassociateHead.Token := (headPull supplied).symm

theorem Supplied.reassociateHead_parent (supplied : Supplied (.call annotation prescribed body) snapshot)
    (token : supplied.reassociateHead.Token) :
    (supplied.headEquiv (supplied.reassociateHeadEquiv.symm token)).1 =
      supplied.source.raw.reassociateSites.symm (supplied.reassociateHead.headEquiv token).1 := by
  cases supplied
  rfl

private theorem headPull_bank (supplied : Supplied (.call annotation prescribed body) snapshot) :
    Bank.map (headPull supplied) supplied.reassociateHead.bank = supplied.bank := by
  cases supplied with
  | call annotation prescribed body snapshot actual compatible next =>
      let original := Supplied.call annotation prescribed body snapshot actual compatible next
      let E := actual.raw.reassociateSites
      let plans := fun site => cast (congrArg (Supplied body) (original.reassociateHead_prefix_eq site).symm)
        (next (E.symm site))
      have each (site : Scheduled.Site actual.raw.reassociate) :
          Bank.map (Supplied.castToken (original.reassociateHead_prefix_eq site).symm (next (E.symm site))).symm
            (plans site).bank = (next (E.symm site)).bank := Supplied.cast_bank _ _
      have compared := Bank.bindSigma_naturality E.symm
        (fun site => (Supplied.castToken (original.reassociateHead_prefix_eq site).symm (next (E.symm site))).symm)
        (siteBank actual.raw.reassociate) (fun site => (plans site).bank) (fun site => (next site).bank) each
      have outer : Bank.map E.symm (siteBank actual.raw.reassociate) = siteBank actual.raw := by
        rw [← actual.raw.reassociate_bank, Bank.map_map]
        have inverse : E.symm ∘ E = id := funext E.symm_apply_apply
        rw [inverse, Bank.map_id]
      exact compared.trans (congrArg (fun bank => Bank.bindSigma bank (fun site => (next site).bank)) outer)

theorem Supplied.reassociateHead_bank (supplied : Supplied (.call annotation prescribed body) snapshot) :
    Bank.map supplied.reassociateHeadEquiv supplied.bank = supplied.reassociateHead.bank := by
  rw [← headPull_bank supplied, Bank.map_map]
  have inverse : supplied.reassociateHeadEquiv ∘ headPull supplied = id :=
    funext (headPull supplied).symm_apply_apply
  rw [inverse, Bank.map_id]

theorem Supplied.reassociateHead_query (supplied : Supplied (.call annotation prescribed body) snapshot)
    (endpoint : Nat) :
    (supplied.bank.query endpoint).map supplied.reassociateHeadEquiv =
      supplied.reassociateHead.bank.query endpoint := by
  rw [← Bank.query_map, supplied.reassociateHead_bank]

private theorem headPull_release (supplied : Supplied (.call annotation prescribed body) snapshot)
    (token : supplied.reassociateHead.Token) :
    supplied.reassociateHead.release token = supplied.release (headPull supplied token) := by
  cases supplied with
  | call annotation prescribed body snapshot actual compatible next =>
      rcases token with ⟨site, tail⟩
      have released := site_release actual.raw (actual.raw.reassociateSites.symm site)
      rw [Equiv.apply_symm_apply] at released
      exact congrArg₂ max released (Supplied.cast_release _ _ tail)

theorem Supplied.reassociateHead_release (supplied : Supplied (.call annotation prescribed body) snapshot)
    (token : supplied.Token) :
    supplied.reassociateHead.release (supplied.reassociateHeadEquiv token) = supplied.release token := by
  have same := headPull_release supplied (supplied.reassociateHeadEquiv token)
  simpa only [reassociateHeadEquiv, Equiv.apply_symm_apply] using same

private theorem headPull_final (supplied : Supplied (.call annotation prescribed body) snapshot)
    (token : supplied.reassociateHead.Token) :
    supplied.reassociateHead.final token = supplied.final (headPull supplied token) := by
  cases supplied with
  | call => exact Supplied.cast_final _ _ token.2

theorem Supplied.reassociateHead_final (supplied : Supplied (.call annotation prescribed body) snapshot)
    (token : supplied.Token) :
    supplied.reassociateHead.final (supplied.reassociateHeadEquiv token) = supplied.final token := by
  have same := headPull_final supplied (supplied.reassociateHeadEquiv token)
  simpa only [reassociateHeadEquiv, Equiv.apply_symm_apply] using same

private theorem headPull_prefix (supplied : Supplied (.call annotation prescribed body) snapshot)
    (token : supplied.reassociateHead.Token) (depth : Nat) :
    supplied.reassociateHead.prefixSnapshot token depth =
      supplied.prefixSnapshot (headPull supplied token) depth := by
  cases supplied with
  | call =>
      cases depth with
      | zero => rfl
      | succ depth => exact Supplied.cast_prefix _ _ token.2 depth

theorem Supplied.reassociateHead_prefix (supplied : Supplied (.call annotation prescribed body) snapshot)
    (token : supplied.Token) (depth : Nat) :
    supplied.reassociateHead.prefixSnapshot (supplied.reassociateHeadEquiv token) depth =
      supplied.prefixSnapshot token depth := by
  have same := headPull_prefix supplied (supplied.reassociateHeadEquiv token) depth
  simpa only [reassociateHeadEquiv, Equiv.apply_symm_apply] using same

private def headCutPull (supplied : Supplied (.call annotation prescribed body) snapshot)
    (depth : Nat) : (supplied.reassociateHead.take depth).Token ≃ (supplied.take depth).Token := by
  cases supplied with
  | call annotation prescribed body snapshot actual compatible next =>
      cases depth with
      | zero => exact Equiv.refl _
      | succ depth =>
          let original := Supplied.call annotation prescribed body snapshot actual compatible next
          exact (Equiv.sigmaCongrRight (fun site =>
            (Supplied.castCutToken (original.reassociateHead_prefix_eq site).symm
              (next (actual.raw.reassociateSites.symm site)) depth).symm)).trans
            (Equiv.sigmaCongrLeft (β := fun site => ((next site).take depth).Token)
              actual.raw.reassociateSites.symm)

def Supplied.reassociateHeadCutEquiv (supplied : Supplied (.call annotation prescribed body) snapshot)
    (depth : Nat) : (supplied.take depth).Token ≃ (supplied.reassociateHead.take depth).Token :=
  (headCutPull supplied depth).symm

private theorem headCutPull_release (supplied : Supplied (.call annotation prescribed body) snapshot)
    (depth : Nat) (token : (supplied.reassociateHead.take depth).Token) :
    (supplied.reassociateHead.take depth).release token =
      (supplied.take depth).release (headCutPull supplied depth token) := by
  cases supplied with
  | call annotation prescribed body snapshot actual compatible next =>
      cases depth with
      | zero => rfl
      | succ depth =>
          rcases token with ⟨site, tail⟩
          have released := site_release actual.raw (actual.raw.reassociateSites.symm site)
          rw [Equiv.apply_symm_apply] at released
          exact congrArg₂ max released (Supplied.cast_cut_release _ _ depth tail)

theorem Supplied.reassociateHead_cut_release (supplied : Supplied (.call annotation prescribed body) snapshot)
    (depth : Nat) (token : (supplied.take depth).Token) :
    (supplied.reassociateHead.take depth).release (supplied.reassociateHeadCutEquiv depth token) =
      (supplied.take depth).release token := by
  have same := headCutPull_release supplied depth (supplied.reassociateHeadCutEquiv depth token)
  simpa only [reassociateHeadCutEquiv, Equiv.apply_symm_apply] using same

private theorem headPull_cut (supplied : Supplied (.call annotation prescribed body) snapshot)
    (token : supplied.reassociateHead.Token) (depth : Nat) :
    headCutPull supplied depth (supplied.reassociateHead.cut depth token) =
      supplied.cut depth (headPull supplied token) := by
  cases supplied with
  | call annotation prescribed body snapshot actual compatible next =>
      cases depth with
      | zero => rfl
      | succ depth =>
          change (⟨actual.raw.reassociateSites.symm token.1, _⟩ :
            (site : Scheduled.Site actual.raw) × ((next site).take depth).Token) = ⟨_, _⟩
          dsimp only [headPull, Supplied.headEquiv, Supplied.reassociateHead, Supplied.source,
            Supplied.next, Supplied.cut, Equiv.trans_apply, Equiv.refl_apply]
          apply Sigma.ext (by rfl)
          exact heq_of_eq (Supplied.cast_cut _ _ token.2 depth)

theorem Supplied.reassociateHead_cut (supplied : Supplied (.call annotation prescribed body) snapshot)
    (token : supplied.Token) (depth : Nat) :
    supplied.reassociateHeadCutEquiv depth (supplied.cut depth token) =
      supplied.reassociateHead.cut depth (supplied.reassociateHeadEquiv token) := by
  apply (supplied.reassociateHeadCutEquiv depth).symm.injective
  rw [Equiv.symm_apply_apply]
  exact (headPull_cut supplied (supplied.reassociateHeadEquiv token) depth).trans
    (congrArg (supplied.cut depth) ((headPull supplied).apply_symm_apply token)) |>.symm

theorem Supplied.reassociateHead_inverse (supplied : Supplied (.call annotation prescribed body) snapshot)
    (token : supplied.reassociateHead.Token) :
    supplied.reassociateHeadEquiv (supplied.reassociateHeadEquiv.symm token) = token :=
  supplied.reassociateHeadEquiv.apply_symm_apply token

private def headCongruence (supplied : Supplied (.call annotation prescribed body) snapshot) :
    supplied.reassociateHead.Transport supplied :=
  Supplied.Transport.callCongr supplied.reassociateHead supplied supplied.source.raw.reassociateSites.symm
    (by
      change Bank.map supplied.source.raw.reassociateSites.symm (siteBank supplied.source.raw.reassociate) =
        siteBank supplied.source.raw
      rw [← supplied.source.raw.reassociate_bank, Bank.map_map]
      have inverse : supplied.source.raw.reassociateSites.symm ∘ supplied.source.raw.reassociateSites = id :=
        funext supplied.source.raw.reassociateSites.symm_apply_apply
      rw [inverse, Bank.map_id])
    (fun site => (supplied.reassociateHead_prefix_eq site).symm)
    (fun _ => Supplied.Transport.refl _)

private theorem headCongruence_cutEquiv (supplied : Supplied (.call annotation prescribed body) snapshot)
    (depth : Nat) : (headCongruence supplied).cutEquiv depth = headCutPull supplied depth := by
  cases supplied
  cases depth <;> apply Equiv.ext <;> intro token <;> rfl

private theorem headCutPull_bank (supplied : Supplied (.call annotation prescribed body) snapshot)
    (depth : Nat) :
    Bank.map (headCutPull supplied depth) (supplied.reassociateHead.take depth).bank = (supplied.take depth).bank := by
  simpa only [headCongruence_cutEquiv] using (headCongruence supplied).cut_bank depth

private theorem headCutPull_final (supplied : Supplied (.call annotation prescribed body) snapshot)
    (depth : Nat) (token : (supplied.reassociateHead.take depth).Token) :
    (supplied.reassociateHead.take depth).final token = (supplied.take depth).final (headCutPull supplied depth token) := by
  simpa only [headCongruence_cutEquiv] using ((headCongruence supplied).cut_final depth token).symm

private theorem headCutPull_natural (supplied : Supplied (.call annotation prescribed body) snapshot)
    (m n : Nat) (bounded : m ≤ n) (token : (supplied.reassociateHead.take n).Token) :
    supplied.restrictCut m n bounded (headCutPull supplied n token) =
      headCutPull supplied m (supplied.reassociateHead.restrictCut m n bounded token) := by
  simpa only [headCongruence_cutEquiv] using (headCongruence supplied).naturality bounded token

def Supplied.reassociateHeadTransport (supplied : Supplied (.call annotation prescribed body) snapshot) :
    supplied.Transport supplied.reassociateHead where
  cutEquiv := supplied.reassociateHeadCutEquiv
  cut_bank depth := by
    rw [← headCutPull_bank supplied depth, Bank.map_map]
    have inverse : supplied.reassociateHeadCutEquiv depth ∘ headCutPull supplied depth = id :=
      funext (headCutPull supplied depth).symm_apply_apply
    rw [inverse, Bank.map_id]
  cut_final depth token := by
    have same := headCutPull_final supplied depth (supplied.reassociateHeadCutEquiv depth token)
    simpa only [reassociateHeadCutEquiv, Equiv.apply_symm_apply] using same
  naturality {m n} bounded token := by
    apply (headCutPull supplied m).injective
    rw [show headCutPull supplied m (supplied.reassociateHeadCutEquiv m
      (supplied.restrictCut m n bounded token)) = supplied.restrictCut m n bounded token from
        (headCutPull supplied m).apply_symm_apply _]
    rw [← headCutPull_natural]
    exact congrArg (supplied.restrictCut m n bounded) ((headCutPull supplied n).apply_symm_apply token)

theorem Supplied.reassociateHeadTransport_tokenEquiv (supplied : Supplied (.call annotation prescribed body) snapshot) :
    supplied.reassociateHeadTransport.tokenEquiv = supplied.reassociateHeadEquiv := by
  apply Equiv.ext
  intro token
  apply supplied.reassociateHead.finishEquiv.symm.injective
  rw [Supplied.finishEquiv_symm_apply, Supplied.finishEquiv_symm_apply]
  exact (supplied.reassociateHeadTransport.cut token _).symm.trans (supplied.reassociateHead_cut token _)

end Head

end Minerva.Affect.DependentCode.Nested

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHead_prefix_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHead_prefix_eq

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHead' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHead

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHead_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHead_source

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHead_next' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHead_next

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHead_parent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHead_parent

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHead_bank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHead_bank

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHead_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHead_query

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHead_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHead_release

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHead_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHead_final

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHead_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHead_prefix

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadCutEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadCutEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHead_cut_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHead_cut_release

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHead_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHead_cut

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHead_inverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHead_inverse

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadTransport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadTransport

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadTransport_tokenEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.reassociateHeadTransport_tokenEquiv
