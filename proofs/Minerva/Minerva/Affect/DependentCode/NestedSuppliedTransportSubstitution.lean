import Minerva.Affect.DependentCode.NestedSuppliedTransport
import Minerva.Affect.DependentCode.NestedSuppliedOccurrenceSubstitution

/-! A fixed typed table lifts supplied transport at one common source snapshot.
Whole cut snapshots are reflected only for constructor-built substitutions. -/

namespace Minerva.Affect.DependentCode.Nested

open Minerva.Affect.ScheduleBank
open scoped Classical

private theorem subst_heq {source target otherSource otherTarget : Nat}
    (first : ScopedSubst source target) (second : ScopedSubst otherSource otherTarget)
    (sources : source = otherSource) (targets : target = otherTarget)
    (same : HEq first second) (code : Code) : code.subst first = code.subst second := by
  cases sources
  cases targets
  cases eq_of_heq same
  rfl

private theorem lifted_code {source target : Context} (σ : TypedSubst source target)
    (family : Family) (origin : Expr) (annotation : Has target origin (.read family.domain))
    (code : Code) :
    code.subst (σ.lift family origin annotation).data = code.subst σ.data.lift :=
  subst_heq _ _
    (by simp only [List.length_append, List.length_singleton])
    (by simp only [List.length_append, List.length_singleton])
    (TypedSubst.lift_data σ family origin annotation) code

private theorem prefix_relation {source target : Context} {family : Family} {origin : Expr}
    (annotation : Has target origin (.read family.domain)) (actual : Scheduled.Program target family origin)
    (σ : TypedSubst source target) (snapshot : LawfulPackets source) (original : LawfulPackets target)
    (same : pullSnapshot σ snapshot = original)
    (site : Scheduled.Site (actual.subst σ).raw) :
    pullSnapshot (σ.lift family origin annotation)
        (extendAt (σ.applyHas annotation) (actual.subst σ).formed snapshot site) =
      extendAt annotation actual.formed original
        ((Scheduled.Site.substEquiv actual.raw σ.data.root.raw σ.data.image).symm site) := by
  let E := Scheduled.Site.substEquiv actual.raw σ.data.root.raw σ.data.image
  have extended := extendAt_substitution annotation actual.formed σ snapshot (E.symm site)
  rw [show E (E.symm site) = site from E.apply_symm_apply site] at extended
  exact extended.trans (congrArg (fun root => extendAt annotation actual.formed root (E.symm site)) same)

private theorem cast_cut_bank {ctx : Context} {code other : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (same : code = other) (supplied : Supplied formed snapshot) (depth : Nat) :
    Bank.map (supplied.castCodeCutToken same depth) ((supplied.castCode same).take depth).bank =
      (supplied.take depth).bank := by
  cases same
  exact Bank.map_id _

private theorem cast_restrict {ctx : Context} {code other : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (same : code = other) (supplied : Supplied formed snapshot)
    {m n : Nat} (bounded : m ≤ n) (token : ((supplied.castCode same).take n).Token) :
    supplied.castCodeCutToken same m ((supplied.castCode same).restrictCut m n bounded token) =
      supplied.restrictCut m n bounded (supplied.castCodeCutToken same n token) := by
  cases same
  rfl

private theorem site_bank (code : Scheduled.Code) (rootImage : Expr) (image : Nat → Expr) :
    Bank.map (Scheduled.Site.substEquiv code rootImage image) (siteBank code) =
      siteBank (code.subst rootImage image) := by
  unfold siteBank Bank.map
  rw [← Scheduled.sites_substitution code rootImage image]
  simp only [List.map_map, Function.comp_def, Scheduled.Site.release_substitution]

private theorem site_bank_inverse (code : Scheduled.Code) (rootImage : Expr) (image : Nat → Expr) :
    Bank.map (Scheduled.Site.substEquiv code rootImage image).symm
      (siteBank (code.subst rootImage image)) = siteBank code := by
  rw [← site_bank code rootImage image]
  simp only [Bank.map, List.map_map, Function.comp_def, Equiv.symm_apply_apply]
  change List.map id (siteBank code) = siteBank code
  exact List.map_id _

private theorem pull_cut_bank {target : Context} {code : Code} {formed : Formed target code}
    {original : LawfulPackets target} (supplied : Supplied formed original) :
    ∀ {source : Context} (σ : TypedSubst source target) (snapshot : LawfulPackets source)
      (same : pullSnapshot σ snapshot = original) (depth : Nat),
      Bank.map (supplied.cutPullEquivAt σ snapshot same depth)
        ((supplied.substAt σ snapshot same).take depth).bank = (supplied.take depth).bank := by
  induction supplied with
  | done => intros; rfl
  | @call target family origin code continuation annotation prescribed body original actual compatible next ih =>
      intro source σ snapshot same depth
      cases depth with
      | zero => rfl
      | succ depth =>
          let E := Scheduled.Site.substEquiv actual.raw σ.data.root.raw σ.data.image
          let lifted := σ.lift family origin annotation
          let sameCode := lifted_code σ family origin annotation continuation
          let current := fun site : Scheduled.Site (actual.subst σ).raw =>
            extendAt (σ.applyHas annotation) (actual.subst σ).formed snapshot site
          let related := fun site => prefix_relation annotation actual σ snapshot original same site
          let child := fun site : Scheduled.Site (actual.subst σ).raw =>
            ((next (E.symm site)).substAt lifted (current site) (related site)).castCode sameCode
          let childMap := fun site : Scheduled.Site (actual.subst σ).raw =>
            (Supplied.castCodeCutToken sameCode
              ((next (E.symm site)).substAt lifted (current site) (related site)) depth).trans
                ((next (E.symm site)).cutPullEquivAt lifted (current site) (related site) depth)
          change Bank.map (fun pair => (⟨E.symm pair.1, childMap pair.1 pair.2⟩ :
            Sigma fun site => ((next site).take depth).Token))
            (Bank.bindSigma (siteBank (actual.subst σ).raw) (fun site => ((child site).take depth).bank)) = _
          have natural := Bank.bindSigma_naturality E.symm (fun site => childMap site)
            (siteBank (actual.subst σ).raw) (fun site => ((child site).take depth).bank)
            (fun site => ((next site).take depth).bank) (by
              intro site
              change Bank.map
                (((next (E.symm site)).cutPullEquivAt lifted (current site) (related site) depth) ∘
                  (Supplied.castCodeCutToken sameCode
                    ((next (E.symm site)).substAt lifted (current site) (related site)) depth))
                ((child site).take depth).bank = _
              rw [← Bank.map_map, cast_cut_bank, ih (E.symm site) lifted (current site) (related site)])
          exact natural.trans (by
            dsimp only [Scheduled.Program.subst]
            rw [site_bank_inverse]
            rfl)

private theorem pull_cut_restrict {target : Context} {code : Code} {formed : Formed target code}
    {original : LawfulPackets target} (supplied : Supplied formed original) :
    ∀ {source : Context} (σ : TypedSubst source target) (snapshot : LawfulPackets source)
      (same : pullSnapshot σ snapshot = original) {m n : Nat} (bounded : m ≤ n)
      (token : ((supplied.substAt σ snapshot same).take n).Token),
      supplied.cutPullEquivAt σ snapshot same m
          ((supplied.substAt σ snapshot same).restrictCut m n bounded token) =
        supplied.restrictCut m n bounded (supplied.cutPullEquivAt σ snapshot same n token) := by
  induction supplied with
  | done => intros; rfl
  | @call target family origin code continuation annotation prescribed body original actual compatible next ih =>
      intro source σ snapshot same m n bounded token
      cases m with
      | zero => rfl
      | succ m =>
          cases n with
          | zero => simp at bounded
          | succ n =>
              let E := Scheduled.Site.substEquiv actual.raw σ.data.root.raw σ.data.image
              let lifted := σ.lift family origin annotation
              let sameCode := lifted_code σ family origin annotation continuation
              let current := extendAt (σ.applyHas annotation) (actual.subst σ).formed snapshot token.1
              let related := prefix_relation annotation actual σ snapshot original same token.1
              let child := (next (E.symm token.1)).substAt lifted current related
              change (⟨E.symm token.1,
                (next (E.symm token.1)).cutPullEquivAt lifted current related m
                  (child.castCodeCutToken sameCode m
                    ((child.castCode sameCode).restrictCut m n
                      (Nat.le_of_succ_le_succ bounded) token.2))⟩ :
                Sigma fun site => ((next site).take m).Token) = _
              rw [cast_restrict, ih (E.symm token.1) lifted current related]
              rfl

private theorem final_inclusion (ctx : Context) (code : Code) :
    Context.Inclusion ctx (code.finalContext ctx) := by
  induction code generalizing ctx with
  | done => exact Context.Inclusion.refl _
  | call family origin producer continuation ih =>
      exact (Context.inclusion_append ctx [⟨family, origin⟩]).trans (ih _)

private theorem final_lookup {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot) (token : supplied.Token)
    {family : Family} {level : Nat} {origin : Expr}
    (found : ctx[level]? = some ⟨family, origin⟩)
    (later : (code.finalContext ctx)[level]? = some ⟨family, origin⟩) :
    (supplied.final token).lookup family level origin later = snapshot.lookup family level origin found := by
  induction supplied with
  | done => rfl
  | call annotation prescribed body snapshot actual compatible next ih =>
      exact (ih token.1 token.2 (Context.inclusion_append _ _ _ _ found) later).trans
        (extend_lookup_old annotation snapshot (childAt annotation actual.formed snapshot token.1) found)

private theorem cast_cut_final {ctx : Context} {code other : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (same : code = other) (supplied : Supplied formed snapshot)
    (depth : Nat) (token : ((supplied.castCode same).take depth).Token) :
    cast (congrArg LawfulPackets (congrArg (fun raw => (raw.prefix depth).finalContext ctx) same))
        ((supplied.take depth).final (supplied.castCodeCutToken same depth token)) =
      ((supplied.castCode same).take depth).final token := by
  cases same
  rfl

/-- Both source prefixes are equal actual records; no arbitrary pullback is cancelled. -/
private theorem cut_reflect (depth : Nat) :
    ∀ {target : Context} {code : Code} {formed : Formed target code}
      {originalLeft originalRight : LawfulPackets target}
      (left : Supplied formed originalLeft) (right : Supplied formed originalRight)
      {source : Context} (σ : TypedSubst source target)
      (snapshotLeft snapshotRight : LawfulPackets source) (_aligned : snapshotRight = snapshotLeft)
      (sameLeft : pullSnapshot σ snapshotLeft = originalLeft)
      (sameRight : pullSnapshot σ snapshotRight = originalRight)
      (first : ((left.substAt σ snapshotLeft sameLeft).take depth).Token)
      (second : ((right.substAt σ snapshotRight sameRight).take depth).Token),
      (right.take depth).final (right.cutPullEquivAt σ snapshotRight sameRight depth second) =
        (left.take depth).final (left.cutPullEquivAt σ snapshotLeft sameLeft depth first) →
      ((right.substAt σ snapshotRight sameRight).take depth).final second =
        ((left.substAt σ snapshotLeft sameLeft).take depth).final first := by
  induction depth with
  | zero =>
      intro target code formed originalLeft originalRight left right source σ snapshotLeft snapshotRight
        aligned sameLeft sameRight first second _
      cases left <;> cases right <;> exact aligned
  | succ depth ih =>
      intro target code formed originalLeft originalRight left right source σ snapshotLeft snapshotRight
        aligned sameLeft sameRight first second same
      cases aligned
      cases left with
      | done => cases right; rfl
      | @call target family origin code continuation annotation prescribed body originalLeft actualLeft compatibleLeft nextLeft =>
          cases right with
          | call _ _ _ originalRight actualRight compatibleRight nextRight =>
              let EL := Scheduled.Site.substEquiv actualLeft.raw σ.data.root.raw σ.data.image
              let ER := Scheduled.Site.substEquiv actualRight.raw σ.data.root.raw σ.data.image
              let lifted := σ.lift family origin annotation
              let sameCode := lifted_code σ family origin annotation continuation
              let currentLeft := extendAt (σ.applyHas annotation) (actualLeft.subst σ).formed snapshotLeft first.1
              let currentRight := extendAt (σ.applyHas annotation) (actualRight.subst σ).formed snapshotLeft second.1
              let relatedLeft := prefix_relation annotation actualLeft σ snapshotLeft originalLeft sameLeft first.1
              let relatedRight := prefix_relation annotation actualRight σ snapshotLeft originalRight sameRight second.1
              let childLeft := (nextLeft (EL.symm first.1)).substAt lifted currentLeft relatedLeft
              let childRight := (nextRight (ER.symm second.1)).substAt lifted currentRight relatedRight
              let tailLeft := childLeft.castCodeCutToken sameCode depth first.2
              let tailRight := childRight.castCodeCutToken sameCode depth second.2
              change ((nextRight (ER.symm second.1)).take depth).final
                  ((nextRight (ER.symm second.1)).cutPullEquivAt lifted currentRight relatedRight depth tailRight) =
                ((nextLeft (EL.symm first.1)).take depth).final
                  ((nextLeft (EL.symm first.1)).cutPullEquivAt lifted currentLeft relatedLeft depth tailLeft) at same
              have fresh : (target ++ [(⟨family, origin⟩ : FieldDecl)])[target.length]? =
                  some ⟨family, origin⟩ := by simp
              have later := final_inclusion (target ++ [⟨family, origin⟩]) (continuation.prefix depth)
                target.length ⟨family, origin⟩ fresh
              have packets := congrArg (fun output : LawfulPackets
                  ((continuation.prefix depth).finalContext (target ++ [⟨family, origin⟩])) =>
                output.lookup family target.length origin later) same
              rw [final_lookup _ _ fresh, final_lookup _ _ fresh,
                extendAt_packet, extendAt_packet] at packets
              have heads : currentRight = currentLeft := by
                apply pull_extend_same_prefix_injective σ annotation snapshotLeft
                  (childAt (σ.applyHas annotation) (actualRight.subst σ).formed snapshotLeft second.1)
                  (childAt (σ.applyHas annotation) (actualLeft.subst σ).formed snapshotLeft first.1)
                change pullSnapshot lifted currentRight = pullSnapshot lifted currentLeft
                rw [relatedRight, relatedLeft]
                have roots : originalRight = originalLeft := sameRight.symm.trans sameLeft
                cases roots
                apply congrArg (extend annotation originalLeft)
                have whole := (whole_childAt annotation actualRight.formed originalLeft (ER.symm second.1)).trans
                  (packets.trans (whole_childAt annotation actualLeft.formed originalLeft (EL.symm first.1)).symm)
                exact eq_of_heq (Sigma.mk.inj whole).2
              have result := ih (nextLeft (EL.symm first.1)) (nextRight (ER.symm second.1))
                lifted currentLeft currentRight heads relatedLeft relatedRight tailLeft tailRight same
              change ((childRight.castCode sameCode).take depth).final second.2 =
                ((childLeft.castCode sameCode).take depth).final first.2
              rw [← cast_cut_final sameCode childRight depth second.2,
                ← cast_cut_final sameCode childLeft depth first.2]
              exact congrArg (cast (congrArg LawfulPackets
                (congrArg (fun raw => (raw.prefix depth).finalContext
                  (source ++ [⟨family, origin.subst σ.data.root.raw σ.data.image⟩])) sameCode))) result

private theorem inverse_bank {A B : Type} (equivalence : A ≃ B) (bank : Bank A) :
    Bank.map equivalence.symm (Bank.map equivalence bank) = bank := by
  rw [Bank.map_map]
  have inverse : equivalence.symm ∘ equivalence = id := funext equivalence.symm_apply_apply
  rw [inverse, Bank.map_id]

private theorem cut_injective {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot) :
    Function.Injective (supplied.cut code.depth) := by
  have same : supplied.cut code.depth = supplied.finishEquiv.symm :=
    funext (fun token => (supplied.finishEquiv_symm_apply token).symm)
  rw [same]
  exact supplied.finishEquiv.symm.injective

namespace Supplied.Transport

variable {source target : Context} {code : Code} {formed : Formed target code}
  (σ : TypedSubst source target) (snapshot : LawfulPackets source)
  {left right : Supplied formed (pullSnapshot σ snapshot)} (transport : left.Transport right)

/-- Lift through one typed table at the same actual source snapshot. -/
def subst : (left.subst σ snapshot).Transport (right.subst σ snapshot) where
  cutEquiv depth := (left.cutPullEquivAt σ snapshot rfl depth).trans
    ((transport.cutEquiv depth).trans (right.cutPullEquivAt σ snapshot rfl depth).symm)
  cut_bank depth := by
    dsimp only [Supplied.subst]
    change Bank.map ((right.cutPullEquivAt σ snapshot rfl depth).symm ∘
      transport.cutEquiv depth ∘ left.cutPullEquivAt σ snapshot rfl depth) _ = _
    rw [← Bank.map_map, ← Bank.map_map, pull_cut_bank left σ snapshot rfl depth, transport.cut_bank,
      ← pull_cut_bank right σ snapshot rfl depth, inverse_bank]
  cut_final depth token := by
    dsimp only [Supplied.subst] at token ⊢
    apply cut_reflect depth left right σ snapshot snapshot rfl rfl rfl token
    change (right.take depth).final
      ((right.cutPullEquivAt σ snapshot rfl depth)
        ((right.cutPullEquivAt σ snapshot rfl depth).symm
          (transport.cutEquiv depth (left.cutPullEquivAt σ snapshot rfl depth token)))) = _
    rw [Equiv.apply_symm_apply]
    exact transport.cut_final depth (left.cutPullEquivAt σ snapshot rfl depth token)
  naturality {m n} bounded token := by
    dsimp only [Supplied.subst] at token ⊢
    apply (right.cutPullEquivAt σ snapshot rfl m).injective
    change right.cutPullEquivAt σ snapshot rfl m
        ((right.substAt σ snapshot rfl).restrictCut m n bounded
          ((right.cutPullEquivAt σ snapshot rfl n).symm
            (transport.cutEquiv n (left.cutPullEquivAt σ snapshot rfl n token)))) =
      right.cutPullEquivAt σ snapshot rfl m
        ((right.cutPullEquivAt σ snapshot rfl m).symm
          (transport.cutEquiv m (left.cutPullEquivAt σ snapshot rfl m
            ((left.substAt σ snapshot rfl).restrictCut m n bounded token))))
    rw [pull_cut_restrict right σ snapshot rfl, Equiv.apply_symm_apply,
      transport.naturality, ← pull_cut_restrict left σ snapshot rfl]
    exact ((right.cutPullEquivAt σ snapshot rfl m).apply_symm_apply _).symm

theorem subst_cutEquiv (depth : Nat) :
    (transport.subst σ snapshot).cutEquiv depth =
      (left.cutPullEquivAt σ snapshot rfl depth).trans
        ((transport.cutEquiv depth).trans (right.cutPullEquivAt σ snapshot rfl depth).symm) := rfl

theorem subst_tokenEquiv :
    (transport.subst σ snapshot).tokenEquiv = (left.tokenPullEquiv σ snapshot).trans
      (transport.tokenEquiv.trans (right.tokenPullEquiv σ snapshot).symm) := by
  apply Equiv.ext
  intro token
  let depth := (code.subst σ.data).depth
  let changed := (right.tokenPullEquiv σ snapshot).symm
    (transport.tokenEquiv (left.tokenPullEquiv σ snapshot token))
  change (transport.subst σ snapshot).tokenEquiv token = changed
  apply cut_injective (right.subst σ snapshot)
  apply (right.cutPullEquivAt σ snapshot rfl depth).injective
  calc
    right.cutPullEquivAt σ snapshot rfl depth
        ((right.subst σ snapshot).cut depth ((transport.subst σ snapshot).tokenEquiv token)) =
      right.cutPullEquivAt σ snapshot rfl depth
        ((transport.subst σ snapshot).cutEquiv depth ((left.subst σ snapshot).cut depth token)) :=
          congrArg (right.cutPullEquivAt σ snapshot rfl depth)
            ((transport.subst σ snapshot).cut token depth).symm
    _ = transport.cutEquiv depth
        (left.cutPullEquivAt σ snapshot rfl depth ((left.subst σ snapshot).cut depth token)) :=
          (right.cutPullEquivAt σ snapshot rfl depth).apply_symm_apply _
    _ = transport.cutEquiv depth (left.cut depth (left.tokenPullEquiv σ snapshot token)) :=
          congrArg (transport.cutEquiv depth) (left.cut_substitutionAt σ snapshot rfl token depth)
    _ = right.cut depth (transport.tokenEquiv (left.tokenPullEquiv σ snapshot token)) :=
          transport.cut _ depth
    _ = right.cutPullEquivAt σ snapshot rfl depth ((right.subst σ snapshot).cut depth changed) := by
          have pulled := right.cut_substitutionAt σ snapshot rfl changed depth
          exact (pulled.trans (congrArg (right.cut depth)
            ((right.tokenPullEquiv σ snapshot).apply_symm_apply _))).symm

end Supplied.Transport

end Minerva.Affect.DependentCode.Nested

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.subst' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.subst

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.subst_cutEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.subst_cutEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Transport.subst_tokenEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Transport.subst_tokenEquiv
