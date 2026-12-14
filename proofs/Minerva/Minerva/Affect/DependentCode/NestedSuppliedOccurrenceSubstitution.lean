import Minerva.Affect.DependentCode.NestedSuppliedOccurrences
import Minerva.Affect.DependentCode.NestedOccurrenceSubstitution

/-! Typed transport of recursively supplied sources retains each selected
program and its actual source-site continuation before endpoint filtering.
Only the fresh field of a common one-call prefix is reflected. -/

namespace Minerva.Affect.DependentCode.Nested

open Minerva.Affect.ScheduleBank
open scoped Classical

private theorem supplied_subst_heq {source target otherSource otherTarget : Nat}
    (first : ScopedSubst source target) (second : ScopedSubst otherSource otherTarget)
    (sources : source = otherSource) (targets : target = otherTarget)
    (same : HEq first second) (code : Code) : code.subst first = code.subst second := by
  cases sources
  cases targets
  cases eq_of_heq same
  rfl

private theorem supplied_lifted_code {source target : Context} (σ : TypedSubst source target)
    (family : Family) (origin : Expr) (annotation : Has target origin (.read family.domain))
    (code : Code) :
    code.subst (σ.lift family origin annotation).data = code.subst σ.data.lift :=
  supplied_subst_heq _ _
    (by simp only [List.length_append, List.length_singleton])
    (by simp only [List.length_append, List.length_singleton])
    (TypedSubst.lift_data σ family origin annotation) code

/-- Compatibility is recovered at the same actual prefix and annotation. -/
theorem HeadCompatible.substitution {source target : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} (annotation : Has target origin (.read family.domain))
    (prescribed : Scheduled.Formed target family origin code) (actual : Scheduled.Program target family origin)
    (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (compatible : HeadCompatible annotation prescribed (pullSnapshot σ snapshot) actual) :
    HeadCompatible (σ.applyHas annotation) (prescribed.subst σ) snapshot (actual.subst σ) := by
  intro endpoint
  apply one_call_support_reflected σ annotation
  dsimp only [Scheduled.Program.subst]
  rw [one_call_substitution, one_call_substitution]
  exact compatible endpoint

/-- Transport only the raw index equality, retaining its actual formation value. -/
def Supplied.castCode {ctx : Context} {code other : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (same : code = other) (supplied : Supplied formed snapshot) :
    Supplied (cast (congrArg (Formed ctx) same) formed) snapshot := by
  cases same
  exact supplied

/-- The equality is only the actual root relation for this substitution step.
Selected programs are substituted structurally; no source is reconstructed from values. -/
def Supplied.substAt {target : Context} {code : Code} {formed : Formed target code}
    {original : LawfulPackets target} (supplied : Supplied formed original) :
    {source : Context} → (σ : TypedSubst source target) → (snapshot : LawfulPackets source) →
      pullSnapshot σ snapshot = original → Supplied (formed.subst σ) snapshot :=
  match supplied with
  | .done original => by
      intro σ snapshot same
      exact .done snapshot
  | .call (family := family) (origin := origin) (continuation := continuation)
      annotation prescribed body original actual compatible next => by
      intro σ snapshot same
      let E := Scheduled.Site.substEquiv actual.raw σ.data.root.raw σ.data.image
      let lifted := σ.lift family origin annotation
      have admitted : HeadCompatible (σ.applyHas annotation) (prescribed.subst σ) snapshot (actual.subst σ) := by
        apply HeadCompatible.substitution annotation prescribed actual σ snapshot
        simpa only [same] using compatible
      have later : ∀ site : Scheduled.Site (actual.subst σ).raw,
          Supplied (body.subst lifted)
            (extendAt (σ.applyHas annotation) (actual.subst σ).formed snapshot site) := by
        intro site
        apply Supplied.substAt (next (E.symm site)) lifted
          (extendAt (σ.applyHas annotation) (actual.subst σ).formed snapshot site)
        have extended := extendAt_substitution annotation actual.formed σ snapshot (E.symm site)
        rw [show E (E.symm site) = site from E.apply_symm_apply site] at extended
        exact extended.trans (congrArg (fun root => extendAt annotation actual.formed root (E.symm site)) same)
      let sameCode := supplied_lifted_code σ family origin annotation continuation
      exact Supplied.call (σ.applyHas annotation) (prescribed.subst σ)
        (cast (congrArg (Formed _) sameCode) (body.subst lifted)) snapshot (actual.subst σ) admitted
        (fun site => (later site).castCode sameCode)

/-- Genuine typed substitution transports every independently supplied lexical call. -/
def Supplied.subst {source target : Context} {code : Code} {formed : Formed target code}
    (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied formed (pullSnapshot σ snapshot)) : Supplied (formed.subst σ) snapshot :=
  supplied.substAt σ snapshot rfl

/-- The raw-index cast does not change a supplied source position. -/
def Supplied.castCodeToken {ctx : Context} {code other : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (same : code = other) (supplied : Supplied formed snapshot) :
    (supplied.castCode same).Token ≃ supplied.Token := by
  cases same
  exact Equiv.refl _

theorem Supplied.castCode_release {ctx : Context} {code other : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (same : code = other) (supplied : Supplied formed snapshot)
    (token : (supplied.castCode same).Token) :
    (supplied.castCode same).release token = supplied.release (supplied.castCodeToken same token) := by
  cases same
  rfl

theorem Supplied.castCode_prefix {ctx : Context} {code other : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (same : code = other) (supplied : Supplied formed snapshot)
    (token : (supplied.castCode same).Token) (depth : Nat) :
    cast (congrArg LawfulPackets (congrArg (fun raw => raw.prefixContext ctx depth) same))
        (supplied.prefixSnapshot (supplied.castCodeToken same token) depth) =
      (supplied.castCode same).prefixSnapshot token depth := by
  cases same
  rfl

theorem Supplied.castCode_final {ctx : Context} {code other : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (same : code = other) (supplied : Supplied formed snapshot)
    (token : (supplied.castCode same).Token) :
    cast (congrArg LawfulPackets (congrArg (fun raw => raw.finalContext ctx) same))
        (supplied.final (supplied.castCodeToken same token)) = (supplied.castCode same).final token := by
  cases same
  rfl

private theorem supplied_prefix_relation {source target : Context} {family : Family} {origin : Expr}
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

/-- The inverse traverses each retained selected program and the matching child;
its constructor path never depends on packet equality. -/
def Supplied.tokenPullEquivAt {target : Context} {code : Code} {formed : Formed target code}
    {original : LawfulPackets target} (supplied : Supplied formed original) :
    {source : Context} → (σ : TypedSubst source target) → (snapshot : LawfulPackets source) →
      (same : pullSnapshot σ snapshot = original) →
      (supplied.substAt σ snapshot same).Token ≃ supplied.Token :=
  match supplied with
  | .done _ => fun _ _ _ => Equiv.refl _
  | .call (family := family) (origin := origin) (continuation := continuation)
      annotation _ body original actual _ next => by
      intro σ snapshot same
      let E := Scheduled.Site.substEquiv actual.raw σ.data.root.raw σ.data.image
      let lifted := σ.lift family origin annotation
      let sameCode := supplied_lifted_code σ family origin annotation continuation
      exact Equiv.sigmaCongr E.symm (fun site =>
        let child := next (E.symm site)
        let current := extendAt (σ.applyHas annotation) (actual.subst σ).formed snapshot site
        let related := supplied_prefix_relation annotation actual σ snapshot original same site
        (Supplied.castCodeToken sameCode (child.substAt lifted current related)).trans
          (child.tokenPullEquivAt lifted current related))

def Supplied.tokenPullEquiv {source target : Context} {code : Code} {formed : Formed target code}
    (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied formed (pullSnapshot σ snapshot)) :
    (supplied.subst σ snapshot).Token ≃ supplied.Token :=
  supplied.tokenPullEquivAt σ snapshot rfl

theorem Supplied.release_substitutionAt {target : Context} {code : Code} {formed : Formed target code}
    {original : LawfulPackets target} (supplied : Supplied formed original) :
    ∀ {source : Context} (σ : TypedSubst source target) (snapshot : LawfulPackets source)
      (same : pullSnapshot σ snapshot = original) (token : (supplied.substAt σ snapshot same).Token),
      (supplied.substAt σ snapshot same).release token =
        supplied.release (supplied.tokenPullEquivAt σ snapshot same token) := by
  induction supplied with
  | done => intros; rfl
  | @call target family origin code continuation annotation prescribed body original actual compatible next ih =>
      intro source σ snapshot same token
      let E := Scheduled.Site.substEquiv actual.raw σ.data.root.raw σ.data.image
      let lifted := σ.lift family origin annotation
      let sameCode := supplied_lifted_code σ family origin annotation continuation
      let current := extendAt (σ.applyHas annotation) (actual.subst σ).formed snapshot token.1
      let related := supplied_prefix_relation annotation actual σ snapshot original same token.1
      change max token.1.release
          ((((next (E.symm token.1)).substAt lifted current related).castCode sameCode).release token.2) = _
      rw [Supplied.castCode_release, ih (E.symm token.1) lifted current related]
      have clock := Scheduled.Site.release_substitution (E.symm token.1) σ.data.root.raw σ.data.image
      rw [show E (E.symm token.1) = token.1 from E.apply_symm_apply token.1] at clock
      exact congrArg (fun value => max value _) clock

theorem Supplied.release_substitution {source target : Context} {code : Code} {formed : Formed target code}
    (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied formed (pullSnapshot σ snapshot)) (token : (supplied.subst σ snapshot).Token) :
    (supplied.subst σ snapshot).release token = supplied.release (supplied.tokenPullEquiv σ snapshot token) :=
  supplied.release_substitutionAt σ snapshot rfl token

theorem Supplied.castCode_bank {ctx : Context} {code other : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (same : code = other) (supplied : Supplied formed snapshot) :
    Bank.map (supplied.castCodeToken same) (supplied.castCode same).bank = supplied.bank := by
  cases same
  change Bank.map id supplied.bank = supplied.bank
  exact Bank.map_id _

private theorem supplied_siteBank_substitution (code : Scheduled.Code) (rootImage : Expr) (image : Nat → Expr) :
    Bank.map (Scheduled.Site.substEquiv code rootImage image) (siteBank code) =
      siteBank (code.subst rootImage image) := by
  unfold siteBank Bank.map
  rw [← Scheduled.sites_substitution code rootImage image]
  simp only [List.map_map, Function.comp_def, Scheduled.Site.release_substitution]

private theorem supplied_siteBank_inverse (code : Scheduled.Code) (rootImage : Expr) (image : Nat → Expr) :
    Bank.map (Scheduled.Site.substEquiv code rootImage image).symm (siteBank (code.subst rootImage image)) =
      siteBank code := by
  rw [← supplied_siteBank_substitution code rootImage image]
  simp only [Bank.map, List.map_map, Function.comp_def, Equiv.symm_apply_apply]
  change List.map id (siteBank code) = siteBank code
  exact List.map_id _

theorem Supplied.bank_substitutionAt {target : Context} {code : Code} {formed : Formed target code}
    {original : LawfulPackets target} (supplied : Supplied formed original) :
    ∀ {source : Context} (σ : TypedSubst source target) (snapshot : LawfulPackets source)
      (same : pullSnapshot σ snapshot = original),
      Bank.map (supplied.tokenPullEquivAt σ snapshot same) (supplied.substAt σ snapshot same).bank =
        supplied.bank := by
  induction supplied with
  | done => intros; rfl
  | @call target family origin code continuation annotation prescribed body original actual compatible next ih =>
      intro source σ snapshot same
      let E := Scheduled.Site.substEquiv actual.raw σ.data.root.raw σ.data.image
      let lifted := σ.lift family origin annotation
      let sameCode := supplied_lifted_code σ family origin annotation continuation
      let current := fun site : Scheduled.Site (actual.subst σ).raw =>
        extendAt (σ.applyHas annotation) (actual.subst σ).formed snapshot site
      let related := fun site => supplied_prefix_relation annotation actual σ snapshot original same site
      let child := fun site : Scheduled.Site (actual.subst σ).raw =>
        ((next (E.symm site)).substAt lifted (current site) (related site)).castCode sameCode
      let childMap := fun site : Scheduled.Site (actual.subst σ).raw =>
        (Supplied.castCodeToken sameCode ((next (E.symm site)).substAt lifted (current site) (related site))).trans
          ((next (E.symm site)).tokenPullEquivAt lifted (current site) (related site))
      change Bank.map (fun pair => (⟨E.symm pair.1, childMap pair.1 pair.2⟩ : Sigma fun site => (next site).Token))
        (Bank.bindSigma (siteBank (actual.subst σ).raw) (fun site => (child site).bank)) = _
      have natural := Bank.bindSigma_naturality E.symm (fun site => childMap site)
        (siteBank (actual.subst σ).raw) (fun site => (child site).bank) (fun site => (next site).bank) (by
          intro site
          change Bank.map
            (((next (E.symm site)).tokenPullEquivAt lifted (current site) (related site)) ∘
              (Supplied.castCodeToken sameCode ((next (E.symm site)).substAt lifted (current site) (related site))))
            (child site).bank = _
          rw [← Bank.map_map, Supplied.castCode_bank, ih (E.symm site) lifted (current site) (related site)])
      exact natural.trans (by
        dsimp only [Scheduled.Program.subst]
        rw [supplied_siteBank_inverse]
        rfl)

theorem Supplied.bank_substitution {source target : Context} {code : Code} {formed : Formed target code}
    (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied formed (pullSnapshot σ snapshot)) :
    Bank.map (supplied.tokenPullEquiv σ snapshot) (supplied.subst σ snapshot).bank = supplied.bank :=
  supplied.bank_substitutionAt σ snapshot rfl

theorem Supplied.query_substitution {source target : Context} {code : Code} {formed : Formed target code}
    (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied formed (pullSnapshot σ snapshot)) (endpoint : Nat) :
    ((supplied.subst σ snapshot).bank.query endpoint).map (supplied.tokenPullEquiv σ snapshot) =
      supplied.bank.query endpoint := by
  rw [← Bank.query_map, Supplied.bank_substitution]

/-- The existing typed table is lifted once at each lexical declaration up to
the requested cut. Its source index is the actual transformed prefix context. -/
def Supplied.prefixTable {source target : Context} {code : Code} (formed : Formed target code)
    (σ : TypedSubst source target) (depth : Nat) :
    TypedSubst ((code.subst σ.data).prefixContext source depth) (code.prefixContext target depth) :=
  match formed, depth with
  | .done, _ => σ
  | .call _ _ _, 0 => σ
  | .call (family := family) (origin := origin) (continuation := continuation)
      annotation _ body, depth + 1 => by
      let current := source ++ [(⟨family, origin.subst σ.data.root.raw σ.data.image⟩ : FieldDecl)]
      let original := continuation.prefixContext (target ++ [⟨family, origin⟩]) depth
      let sameCode := supplied_lifted_code σ family origin annotation continuation
      let sameContext := congrArg (fun raw => raw.prefixContext current depth) sameCode
      exact cast (congrArg (fun ctx => TypedSubst ctx original) sameContext)
        (Supplied.prefixTable body (σ.lift family origin annotation) depth)

private theorem supplied_pull_cast {source other target : Context} (contexts : source = other)
    (σ : TypedSubst source target) (snapshot : LawfulPackets source) :
    pullSnapshot (cast (congrArg (fun ctx => TypedSubst ctx target) contexts) σ)
        (cast (congrArg LawfulPackets contexts) snapshot) = pullSnapshot σ snapshot := by
  cases contexts
  rfl

theorem Supplied.prefix_substitutionAt {target : Context} {code : Code} {formed : Formed target code}
    {original : LawfulPackets target} (supplied : Supplied formed original) :
    ∀ {source : Context} (σ : TypedSubst source target) (snapshot : LawfulPackets source)
      (same : pullSnapshot σ snapshot = original) (token : (supplied.substAt σ snapshot same).Token) (depth : Nat),
      pullSnapshot (Supplied.prefixTable formed σ depth)
          ((supplied.substAt σ snapshot same).prefixSnapshot token depth) =
        supplied.prefixSnapshot (supplied.tokenPullEquivAt σ snapshot same token) depth := by
  induction supplied with
  | done => intros; assumption
  | @call target family origin code continuation annotation prescribed body original actual compatible next ih =>
      intro source σ snapshot same token depth
      cases depth with
      | zero => exact same
      | succ depth =>
          let E := Scheduled.Site.substEquiv actual.raw σ.data.root.raw σ.data.image
          let lifted := σ.lift family origin annotation
          let sameCode := supplied_lifted_code σ family origin annotation continuation
          let current := extendAt (σ.applyHas annotation) (actual.subst σ).formed snapshot token.1
          let related := supplied_prefix_relation annotation actual σ snapshot original same token.1
          let child := (next (E.symm token.1)).substAt lifted current related
          let sameContext := congrArg (fun raw => raw.prefixContext
            (source ++ [⟨family, origin.subst σ.data.root.raw σ.data.image⟩]) depth) sameCode
          change pullSnapshot (cast (congrArg (fun ctx => TypedSubst ctx
              (continuation.prefixContext (target ++ [⟨family, origin⟩]) depth)) sameContext)
              (Supplied.prefixTable body lifted depth))
            ((child.castCode sameCode).prefixSnapshot token.2 depth) = _
          rw [← Supplied.castCode_prefix sameCode child token.2 depth]
          exact (supplied_pull_cast sameContext (Supplied.prefixTable body lifted depth)
            (child.prefixSnapshot (child.castCodeToken sameCode token.2) depth)).trans
              (ih (E.symm token.1) lifted current related _ depth)

theorem Supplied.prefix_substitution {source target : Context} {code : Code} {formed : Formed target code}
    (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied formed (pullSnapshot σ snapshot)) (token : (supplied.subst σ snapshot).Token) (depth : Nat) :
    pullSnapshot (Supplied.prefixTable formed σ depth) ((supplied.subst σ snapshot).prefixSnapshot token depth) =
      supplied.prefixSnapshot (supplied.tokenPullEquiv σ snapshot token) depth :=
  supplied.prefix_substitutionAt σ snapshot rfl token depth

theorem Supplied.final_substitutionAt {target : Context} {code : Code} {formed : Formed target code}
    {original : LawfulPackets target} (supplied : Supplied formed original) :
    ∀ {source : Context} (σ : TypedSubst source target) (snapshot : LawfulPackets source)
      (same : pullSnapshot σ snapshot = original) (token : (supplied.substAt σ snapshot same).Token),
      pullSnapshot (finalTable formed σ) ((supplied.substAt σ snapshot same).final token) =
        supplied.final (supplied.tokenPullEquivAt σ snapshot same token) := by
  induction supplied with
  | done => intros; assumption
  | @call target family origin code continuation annotation prescribed body original actual compatible next ih =>
      intro source σ snapshot same token
      let E := Scheduled.Site.substEquiv actual.raw σ.data.root.raw σ.data.image
      let lifted := σ.lift family origin annotation
      let sameCode := supplied_lifted_code σ family origin annotation continuation
      let current := extendAt (σ.applyHas annotation) (actual.subst σ).formed snapshot token.1
      let related := supplied_prefix_relation annotation actual σ snapshot original same token.1
      let child := (next (E.symm token.1)).substAt lifted current related
      let sameContext := congrArg (fun raw => raw.finalContext
        (source ++ [⟨family, origin.subst σ.data.root.raw σ.data.image⟩])) sameCode
      change pullSnapshot (cast (congrArg (fun ctx => TypedSubst ctx
          (continuation.finalContext (target ++ [⟨family, origin⟩]))) sameContext)
          (finalTable body lifted)) ((child.castCode sameCode).final token.2) = _
      rw [← Supplied.castCode_final sameCode child token.2]
      exact (supplied_pull_cast sameContext (finalTable body lifted)
        (child.final (child.castCodeToken sameCode token.2))).trans
          (ih (E.symm token.1) lifted current related _)

theorem Supplied.final_substitution {source target : Context} {code : Code} {formed : Formed target code}
    (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (supplied : Supplied formed (pullSnapshot σ snapshot)) (token : (supplied.subst σ snapshot).Token) :
    pullSnapshot (finalTable formed σ) ((supplied.subst σ snapshot).final token) =
      supplied.final (supplied.tokenPullEquiv σ snapshot token) :=
  supplied.final_substitutionAt σ snapshot rfl token

def Supplied.castCodeCutToken {ctx : Context} {code other : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (same : code = other) (supplied : Supplied formed snapshot) (depth : Nat) :
    ((supplied.castCode same).take depth).Token ≃ (supplied.take depth).Token := by
  cases same
  exact Equiv.refl _

theorem Supplied.castCode_cut {ctx : Context} {code other : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (same : code = other) (supplied : Supplied formed snapshot)
    (token : (supplied.castCode same).Token) (depth : Nat) :
    supplied.castCodeCutToken same depth ((supplied.castCode same).cut depth token) =
      supplied.cut depth (supplied.castCodeToken same token) := by
  cases same
  rfl

/-- Every lexical parent projection has its own structural position equivalence. -/
def Supplied.cutPullEquivAt {target : Context} {code : Code} {formed : Formed target code}
    {original : LawfulPackets target} (supplied : Supplied formed original) :
    {source : Context} → (σ : TypedSubst source target) → (snapshot : LawfulPackets source) →
      (same : pullSnapshot σ snapshot = original) → (depth : Nat) →
      ((supplied.substAt σ snapshot same).take depth).Token ≃ (supplied.take depth).Token :=
  match supplied with
  | .done _ => fun _ _ _ _ => Equiv.refl _
  | .call (family := family) (origin := origin) (continuation := continuation)
      annotation _ _ original actual _ next => by
      intro σ snapshot same depth
      cases depth with
      | zero => exact Equiv.refl _
      | succ depth =>
          let E := Scheduled.Site.substEquiv actual.raw σ.data.root.raw σ.data.image
          let lifted := σ.lift family origin annotation
          let sameCode := supplied_lifted_code σ family origin annotation continuation
          exact Equiv.sigmaCongr E.symm (fun site =>
            let child := next (E.symm site)
            let current := extendAt (σ.applyHas annotation) (actual.subst σ).formed snapshot site
            let related := supplied_prefix_relation annotation actual σ snapshot original same site
            (Supplied.castCodeCutToken sameCode (child.substAt lifted current related) depth).trans
              (child.cutPullEquivAt lifted current related depth))

theorem Supplied.cut_substitutionAt {target : Context} {code : Code} {formed : Formed target code}
    {original : LawfulPackets target} (supplied : Supplied formed original) :
    ∀ {source : Context} (σ : TypedSubst source target) (snapshot : LawfulPackets source)
      (same : pullSnapshot σ snapshot = original) (token : (supplied.substAt σ snapshot same).Token) (depth : Nat),
      supplied.cutPullEquivAt σ snapshot same depth ((supplied.substAt σ snapshot same).cut depth token) =
        supplied.cut depth (supplied.tokenPullEquivAt σ snapshot same token) := by
  induction supplied with
  | done => intros; rfl
  | @call target family origin code continuation annotation prescribed body original actual compatible next ih =>
      intro source σ snapshot same token depth
      cases depth with
      | zero => rfl
      | succ depth =>
          let E := Scheduled.Site.substEquiv actual.raw σ.data.root.raw σ.data.image
          let lifted := σ.lift family origin annotation
          let sameCode := supplied_lifted_code σ family origin annotation continuation
          let current := extendAt (σ.applyHas annotation) (actual.subst σ).formed snapshot token.1
          let related := supplied_prefix_relation annotation actual σ snapshot original same token.1
          change (⟨E.symm token.1,
            (next (E.symm token.1)).cutPullEquivAt lifted current related depth
              (Supplied.castCodeCutToken sameCode
                ((next (E.symm token.1)).substAt lifted current related) depth
                (((next (E.symm token.1)).substAt lifted current related).castCode sameCode |>.cut depth token.2))⟩ :
              Sigma fun site => ((next site).take depth).Token) = _
          rw [Supplied.castCode_cut, ih (E.symm token.1) lifted current related]
          rfl

private def suppliedFields : Code → Nat → Context
  | .done, _ => []
  | .call _ _ _ _, 0 => []
  | .call family origin _ body, depth + 1 => ⟨family, origin⟩ :: suppliedFields body depth

private theorem supplied_prefix_fields (ctx : Context) (code : Code) (depth : Nat) :
    code.prefixContext ctx depth = ctx ++ suppliedFields code depth := by
  induction code generalizing ctx depth with
  | done => simp [Code.prefixContext, suppliedFields]
  | call family origin producer body ih =>
      cases depth with
      | zero => simp [Code.prefixContext, suppliedFields]
      | succ depth =>
          rw [Code.prefixContext, ih]
          simp [suppliedFields, List.append_assoc]

/-- A private normal form over the existing packet-data carrier, not a new
semantic result: one actual whole fresh packet at each retained lexical call. -/
private def suppliedEmissions : {ctx : Context} → {code : Code} → {formed : Formed ctx code} →
    {snapshot : LawfulPackets ctx} → (supplied : Supplied formed snapshot) →
      supplied.Token → (depth : Nat) → PacketData (suppliedFields code depth)
  | _, _, _, _, .done _, _, _ => ()
  | _, _, _, _, .call _ _ _ _ _ _ _, _, 0 => ()
  | _, _, _, _, .call _ _ _ snapshot actual _ next, token, depth + 1 =>
      (Scheduled.evalSite actual.formed snapshot.env () token.1,
        suppliedEmissions (next token.1) token.2 depth)

private theorem suppliedEmissions_cast {ctx : Context} {code other : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (same : code = other) (supplied : Supplied formed snapshot)
    (token : (supplied.castCode same).Token) (depth : Nat) :
    HEq (suppliedEmissions (supplied.castCode same) token depth)
      (suppliedEmissions supplied (supplied.castCodeToken same token) depth) := by
  cases same
  rfl

private theorem supplied_pair_heq {A B C : Type} {first second : A} {tail : B} {other : C}
    (heads : first = second) (tails : HEq tail other) : HEq (first, tail) (second, other) := by
  cases heads
  cases tails
  rfl

private theorem suppliedEmissions_substitutionAt {target : Context} {code : Code} {formed : Formed target code}
    {original : LawfulPackets target} (supplied : Supplied formed original) :
    ∀ {source : Context} (σ : TypedSubst source target) (snapshot : LawfulPackets source)
      (same : pullSnapshot σ snapshot = original) (token : (supplied.substAt σ snapshot same).Token) (depth : Nat),
      HEq (suppliedEmissions (supplied.substAt σ snapshot same) token depth)
        (suppliedEmissions supplied (supplied.tokenPullEquivAt σ snapshot same token) depth) := by
  induction supplied with
  | done => intros; rfl
  | @call target family origin code continuation annotation prescribed body original actual compatible next ih =>
      intro source σ snapshot same token depth
      cases depth with
      | zero => rfl
      | succ depth =>
          let E := Scheduled.Site.substEquiv actual.raw σ.data.root.raw σ.data.image
          let lifted := σ.lift family origin annotation
          let sameCode := supplied_lifted_code σ family origin annotation continuation
          let current := extendAt (σ.applyHas annotation) (actual.subst σ).formed snapshot token.1
          let related := supplied_prefix_relation annotation actual σ snapshot original same token.1
          change HEq
            (Scheduled.evalSite (actual.subst σ).formed snapshot.env () token.1,
              suppliedEmissions (((next (E.symm token.1)).substAt lifted current related).castCode sameCode) token.2 depth)
            (Scheduled.evalSite actual.formed original.env () (E.symm token.1), _)
          have head := evalSite_snapshot_substitution annotation actual.formed σ snapshot (E.symm token.1)
          rw [show E (E.symm token.1) = token.1 from E.apply_symm_apply token.1, same] at head
          exact supplied_pair_heq head
            ((suppliedEmissions_cast sameCode _ token.2 depth).trans
              (ih (E.symm token.1) lifted current related _ depth))

private def suppliedAppendData : {ctx suffix : Context} → PacketData ctx → PacketData suffix →
    PacketData (ctx ++ suffix)
  | [], _, _, later => later
  | _ :: _, _, first, later => (first.1, suppliedAppendData first.2 later)

private theorem suppliedAppend_nil {ctx : Context} (first : PacketData ctx) :
    HEq (suppliedAppendData (ctx := ctx) (suffix := []) first ()) first := by
  induction ctx with
  | nil => cases first; rfl
  | cons declaration ctx ih =>
      exact supplied_pair_heq rfl (ih first.2)

private theorem suppliedAppend_snoc {ctx suffix : Context} (first : PacketData ctx)
    (declaration : FieldDecl) (packet : Packet declaration.family) (later : PacketData suffix) :
    HEq (suppliedAppendData (ctx := ctx ++ [declaration]) (suffix := suffix)
      (first.snoc declaration packet) later)
      (suppliedAppendData (ctx := ctx) (suffix := declaration :: suffix) first (packet, later)) := by
  induction ctx with
  | nil => rfl
  | cons head ctx ih => exact supplied_pair_heq rfl (ih first.2)

private theorem supplied_extend_packets {ctx : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} (annotation : Has ctx origin (.read family.domain))
    (producer : Scheduled.Formed ctx family origin code) (snapshot : LawfulPackets ctx)
    (site : Scheduled.Site code) :
    (extendAt annotation producer snapshot site).packets =
      snapshot.packets.snoc ⟨family, origin⟩ (Scheduled.evalSite producer snapshot.env () site) :=
  congrArg (snapshot.packets.snoc ⟨family, origin⟩) (whole_childAt annotation producer snapshot site)

private theorem supplied_prefix_data {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (token : supplied.Token) (depth : Nat) :
    HEq (supplied.prefixSnapshot token depth).packets
      (suppliedAppendData snapshot.packets (suppliedEmissions supplied token depth)) := by
  induction supplied generalizing depth with
  | done => exact (suppliedAppend_nil _).symm
  | call annotation prescribed body snapshot actual compatible next ih =>
      cases depth with
      | zero => exact (suppliedAppend_nil _).symm
      | succ depth =>
          exact (ih token.1 token.2 depth).trans
            ((heq_of_eq (congrArg (fun data => suppliedAppendData data
              (suppliedEmissions (next token.1) token.2 depth))
              (supplied_extend_packets annotation actual.formed snapshot token.1))).trans
                (suppliedAppend_snoc snapshot.packets ⟨_, _⟩
                  (Scheduled.evalSite actual.formed snapshot.env () token.1)
                  (suppliedEmissions (next token.1) token.2 depth)))

private theorem suppliedAppend_congr {ctx first second : Context} (contexts : first = second)
    (root : PacketData ctx) (before : PacketData first) (after : PacketData second)
    (same : HEq before after) :
    HEq (suppliedAppendData (ctx := ctx) (suffix := first) root before)
      (suppliedAppendData (ctx := ctx) (suffix := second) root after) := by
  cases contexts
  cases eq_of_heq same
  rfl

private theorem supplied_depth_subst (code : Code) : ∀ {source target : Nat} (σ : ScopedSubst source target),
    (code.subst σ).depth = code.depth := by
  induction code with
  | done => intros; rfl
  | call family origin producer body ih =>
      intro source target σ
      simp only [Code.subst, Code.depth, ih]

private theorem supplied_full_context (ctx : Context) (code : Code) (depth : Nat) (full : code.depth ≤ depth) :
    code.prefixContext ctx depth = code.finalContext ctx := by
  induction code generalizing ctx depth with
  | done => rfl
  | call family origin producer body ih =>
      cases depth with
      | zero => simp [Code.depth] at full
      | succ depth => exact ih (ctx ++ [⟨family, origin⟩]) depth (Nat.succ_le_succ_iff.mp full)

private theorem supplied_full_value {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot) (token : supplied.Token)
    (depth : Nat) (full : code.depth ≤ depth) :
    cast (congrArg LawfulPackets (supplied_full_context ctx code depth full))
      (supplied.prefixSnapshot token depth) = supplied.final token := by
  induction supplied generalizing depth with
  | done => rfl
  | call annotation prescribed body snapshot actual compatible next ih =>
      cases depth with
      | zero => simp [Code.depth] at full
      | succ depth => exact ih token.1 token.2 depth (Nat.succ_le_succ_iff.mp full)

private theorem supplied_data_of_cast {firstCtx secondCtx : Context} (contexts : firstCtx = secondCtx)
    (first : LawfulPackets firstCtx) (second : LawfulPackets secondCtx)
    (same : cast (congrArg LawfulPackets contexts) first = second) : HEq first.packets second.packets := by
  cases contexts
  cases same
  rfl

private theorem supplied_full_packets {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot) (token : supplied.Token)
    (depth : Nat) (full : code.depth ≤ depth) :
    HEq (supplied.prefixSnapshot token depth).packets (supplied.final token).packets :=
  supplied_data_of_cast (supplied_full_context ctx code depth full) _ _ (supplied_full_value supplied token depth full)

section SuppliedCoherence

variable {source middle target : Context} {code : Code} {formed : Formed target code}

def Supplied.substTwice (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets source)
    (supplied : Supplied formed (pullSnapshot τ (pullSnapshot σ snapshot))) :=
  (supplied.subst τ (pullSnapshot σ snapshot)).subst σ snapshot

def Supplied.substComposite (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets source)
    (supplied : Supplied formed (pullSnapshot τ (pullSnapshot σ snapshot))) :=
  supplied.substAt (σ.comp τ) snapshot (pullSnapshot_composition_eq σ τ snapshot)

/-- The common original source determines the comparison of every retained path. -/
def Supplied.substComparison (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets source)
    (supplied : Supplied formed (pullSnapshot τ (pullSnapshot σ snapshot))) :
    (supplied.substComposite σ τ snapshot).Token ≃ (supplied.substTwice σ τ snapshot).Token :=
  (supplied.tokenPullEquivAt (σ.comp τ) snapshot (pullSnapshot_composition_eq σ τ snapshot)).trans
    (((supplied.subst τ (pullSnapshot σ snapshot)).tokenPullEquiv σ snapshot).trans
      (supplied.tokenPullEquiv τ (pullSnapshot σ snapshot))).symm

theorem Supplied.substComparison_original (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets source)
    (supplied : Supplied formed (pullSnapshot τ (pullSnapshot σ snapshot)))
    (token : (supplied.substComposite σ τ snapshot).Token) :
    supplied.tokenPullEquiv τ (pullSnapshot σ snapshot)
        ((supplied.subst τ (pullSnapshot σ snapshot)).tokenPullEquiv σ snapshot
          (supplied.substComparison σ τ snapshot token)) =
      supplied.tokenPullEquivAt (σ.comp τ) snapshot (pullSnapshot_composition_eq σ τ snapshot) token := by
  exact (((supplied.subst τ (pullSnapshot σ snapshot)).tokenPullEquiv σ snapshot).trans
    (supplied.tokenPullEquiv τ (pullSnapshot σ snapshot))).apply_symm_apply _

private theorem supplied_map_equiv_inverse {A B : Type} (equivalence : A ≃ B) (bank : Bank A) :
    Bank.map equivalence.symm (Bank.map equivalence bank) = bank := by
  simp only [Bank.map, List.map_map, Function.comp_def, Equiv.symm_apply_apply]
  change List.map id bank = bank
  exact List.map_id _

theorem Supplied.substComparison_bank (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets source)
    (supplied : Supplied formed (pullSnapshot τ (pullSnapshot σ snapshot))) :
    Bank.map (supplied.substComparison σ τ snapshot) (supplied.substComposite σ τ snapshot).bank =
      (supplied.substTwice σ τ snapshot).bank := by
  let intermediate := supplied.subst τ (pullSnapshot σ snapshot)
  let successive := (intermediate.tokenPullEquiv σ snapshot).trans (supplied.tokenPullEquiv τ (pullSnapshot σ snapshot))
  have original : Bank.map successive (supplied.substTwice σ τ snapshot).bank = supplied.bank := by
    exact (Bank.map_map (intermediate.tokenPullEquiv σ snapshot)
      (supplied.tokenPullEquiv τ (pullSnapshot σ snapshot)) _).symm.trans
      ((congrArg (Bank.map (supplied.tokenPullEquiv τ (pullSnapshot σ snapshot)))
        (intermediate.bank_substitution σ snapshot)).trans
          (supplied.bank_substitution τ (pullSnapshot σ snapshot)))
  have direct := supplied.bank_substitutionAt (σ.comp τ) snapshot (pullSnapshot_composition_eq σ τ snapshot)
  exact (Bank.map_map
    (supplied.tokenPullEquivAt (σ.comp τ) snapshot (pullSnapshot_composition_eq σ τ snapshot))
    successive.symm _).symm.trans
      ((congrArg (Bank.map successive.symm) direct).trans
        ((congrArg (Bank.map successive.symm) original.symm).trans (supplied_map_equiv_inverse successive _)))

theorem Supplied.substComparison_query (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets source)
    (supplied : Supplied formed (pullSnapshot τ (pullSnapshot σ snapshot))) (endpoint : Nat) :
    ((supplied.substComposite σ τ snapshot).bank.query endpoint).map (supplied.substComparison σ τ snapshot) =
      (supplied.substTwice σ τ snapshot).bank.query endpoint := by
  rw [← Bank.query_map, Supplied.substComparison_bank]

theorem Supplied.substComparison_release (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets source)
    (supplied : Supplied formed (pullSnapshot τ (pullSnapshot σ snapshot)))
    (token : (supplied.substComposite σ τ snapshot).Token) :
    (supplied.substTwice σ τ snapshot).release (supplied.substComparison σ τ snapshot token) =
      (supplied.substComposite σ τ snapshot).release token := by
  have successive := (supplied.subst τ (pullSnapshot σ snapshot)).release_substitution σ snapshot
    (supplied.substComparison σ τ snapshot token)
  have original := supplied.release_substitution τ (pullSnapshot σ snapshot)
    ((supplied.subst τ (pullSnapshot σ snapshot)).tokenPullEquiv σ snapshot
      (supplied.substComparison σ τ snapshot token))
  have direct := supplied.release_substitutionAt (σ.comp τ) snapshot
    (pullSnapshot_composition_eq σ τ snapshot) token
  exact successive.trans (original.trans
    ((congrArg supplied.release (supplied.substComparison_original σ τ snapshot token)).trans direct.symm))

def Supplied.substCutComparison (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets source)
    (supplied : Supplied formed (pullSnapshot τ (pullSnapshot σ snapshot))) (depth : Nat) :
    ((supplied.substComposite σ τ snapshot).take depth).Token ≃
      ((supplied.substTwice σ τ snapshot).take depth).Token :=
  (supplied.cutPullEquivAt (σ.comp τ) snapshot (pullSnapshot_composition_eq σ τ snapshot) depth).trans
    (((supplied.subst τ (pullSnapshot σ snapshot)).cutPullEquivAt σ snapshot rfl depth).trans
      (supplied.cutPullEquivAt τ (pullSnapshot σ snapshot) rfl depth)).symm

theorem Supplied.substComparison_cut (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets source)
    (supplied : Supplied formed (pullSnapshot τ (pullSnapshot σ snapshot)))
    (token : (supplied.substComposite σ τ snapshot).Token) (depth : Nat) :
    supplied.substCutComparison σ τ snapshot depth ((supplied.substComposite σ τ snapshot).cut depth token) =
      (supplied.substTwice σ τ snapshot).cut depth (supplied.substComparison σ τ snapshot token) := by
  let intermediate := supplied.subst τ (pullSnapshot σ snapshot)
  let successive := (intermediate.cutPullEquivAt σ snapshot rfl depth).trans
    (supplied.cutPullEquivAt τ (pullSnapshot σ snapshot) rfl depth)
  let changed := supplied.substComparison σ τ snapshot token
  have first := intermediate.cut_substitutionAt σ snapshot rfl changed depth
  have second := supplied.cut_substitutionAt τ (pullSnapshot σ snapshot) rfl
    (intermediate.tokenPullEquiv σ snapshot changed) depth
  have successiveCut : successive ((supplied.substTwice σ τ snapshot).cut depth changed) =
      supplied.cut depth (supplied.tokenPullEquiv τ (pullSnapshot σ snapshot)
        (intermediate.tokenPullEquiv σ snapshot changed)) :=
    (congrArg (supplied.cutPullEquivAt τ (pullSnapshot σ snapshot) rfl depth) first).trans second
  have directCut := supplied.cut_substitutionAt (σ.comp τ) snapshot
    (pullSnapshot_composition_eq σ τ snapshot) token depth
  apply successive.injective
  change successive (successive.symm _) = _
  exact (successive.apply_symm_apply _).trans
    (directCut.trans ((congrArg (supplied.cut depth)
      (supplied.substComparison_original σ τ snapshot token).symm).trans successiveCut.symm))

theorem Supplied.prefix_context_comp (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (formed : Formed target code) (depth : Nat) :
    ((code.subst τ.data).subst σ.data).prefixContext source depth =
      (code.subst (σ.comp τ).data).prefixContext source depth :=
  congrArg (fun raw => raw.prefixContext source depth) (formed.subst_comp_raw σ τ)

/-- Before any pullback, direct and successive transport retain the same input
and every actual fresh whole packet at every lexical cut. -/
theorem Supplied.substComparison_prefix_data (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets source)
    (supplied : Supplied formed (pullSnapshot τ (pullSnapshot σ snapshot)))
    (token : (supplied.substComposite σ τ snapshot).Token) (depth : Nat) :
    ((supplied.substTwice σ τ snapshot).prefixSnapshot
        (supplied.substComparison σ τ snapshot token) depth).root =
      ((supplied.substComposite σ τ snapshot).prefixSnapshot token depth).root ∧
    HEq ((supplied.substTwice σ τ snapshot).prefixSnapshot
        (supplied.substComparison σ τ snapshot token) depth).packets
      ((supplied.substComposite σ τ snapshot).prefixSnapshot token depth).packets := by
  constructor
  · rw [Supplied.prefix_root, Supplied.prefix_root]
  · let intermediate := supplied.subst τ (pullSnapshot σ snapshot)
    let changed := supplied.substComparison σ τ snapshot token
    have first := suppliedEmissions_substitutionAt intermediate σ snapshot rfl changed depth
    have second := suppliedEmissions_substitutionAt supplied τ (pullSnapshot σ snapshot) rfl
      (intermediate.tokenPullEquiv σ snapshot changed) depth
    have direct := suppliedEmissions_substitutionAt supplied (σ.comp τ) snapshot
      (pullSnapshot_composition_eq σ τ snapshot) token depth
    have fresh : HEq (suppliedEmissions (supplied.substTwice σ τ snapshot) changed depth)
        (suppliedEmissions (supplied.substComposite σ τ snapshot) token depth) :=
      first.trans (second.trans
        ((heq_of_eq (congrArg (fun position => suppliedEmissions supplied position depth)
          (supplied.substComparison_original σ τ snapshot token))).trans direct.symm))
    exact (supplied_prefix_data _ changed depth).trans
      ((suppliedAppend_congr (congrArg (fun raw => suppliedFields raw depth) (formed.subst_comp_raw σ τ))
        snapshot.packets _ _ fresh).trans (supplied_prefix_data _ token depth).symm)

theorem Supplied.substComparison_final_data (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets source)
    (supplied : Supplied formed (pullSnapshot τ (pullSnapshot σ snapshot)))
    (token : (supplied.substComposite σ τ snapshot).Token) :
    ((supplied.substTwice σ τ snapshot).final (supplied.substComparison σ τ snapshot token)).root =
      ((supplied.substComposite σ τ snapshot).final token).root ∧
    HEq ((supplied.substTwice σ τ snapshot).final (supplied.substComparison σ τ snapshot token)).packets
      ((supplied.substComposite σ τ snapshot).final token).packets := by
  constructor
  · rw [Supplied.final_root, Supplied.final_root]
  · have direct := supplied_full_packets (supplied.substComposite σ τ snapshot) token code.depth
      (by rw [supplied_depth_subst])
    have successive := supplied_full_packets (supplied.substTwice σ τ snapshot)
      (supplied.substComparison σ τ snapshot token) code.depth
      (by rw [supplied_depth_subst, supplied_depth_subst])
    exact successive.symm.trans ((supplied.substComparison_prefix_data σ τ snapshot token code.depth).2.trans direct)

def Supplied.substIdentity (contextFormed : CtxOK target) (snapshot : LawfulPackets target)
    (supplied : Supplied formed snapshot) (aligned : snapshot.formed = contextFormed) :=
  supplied.substAt (TypedSubst.id contextFormed) snapshot ((pullSnapshot_identity_iff contextFormed snapshot).mpr aligned)

def Supplied.identityComparison (contextFormed : CtxOK target) (snapshot : LawfulPackets target)
    (supplied : Supplied formed snapshot) (aligned : snapshot.formed = contextFormed) :
    (supplied.substIdentity contextFormed snapshot aligned).Token ≃ supplied.Token :=
  supplied.tokenPullEquivAt (TypedSubst.id contextFormed) snapshot
    ((pullSnapshot_identity_iff contextFormed snapshot).mpr aligned)

theorem Supplied.identity_bank (contextFormed : CtxOK target) (snapshot : LawfulPackets target)
    (supplied : Supplied formed snapshot) (aligned : snapshot.formed = contextFormed) :
    Bank.map (supplied.identityComparison contextFormed snapshot aligned)
        (supplied.substIdentity contextFormed snapshot aligned).bank = supplied.bank :=
  supplied.bank_substitutionAt (TypedSubst.id contextFormed) snapshot
    ((pullSnapshot_identity_iff contextFormed snapshot).mpr aligned)

theorem Supplied.identity_query (contextFormed : CtxOK target) (snapshot : LawfulPackets target)
    (supplied : Supplied formed snapshot) (aligned : snapshot.formed = contextFormed) (endpoint : Nat) :
    ((supplied.substIdentity contextFormed snapshot aligned).bank.query endpoint).map
        (supplied.identityComparison contextFormed snapshot aligned) = supplied.bank.query endpoint := by
  rw [← Bank.query_map, Supplied.identity_bank]

theorem Supplied.identity_release (contextFormed : CtxOK target) (snapshot : LawfulPackets target)
    (supplied : Supplied formed snapshot) (aligned : snapshot.formed = contextFormed)
    (token : (supplied.substIdentity contextFormed snapshot aligned).Token) :
    (supplied.substIdentity contextFormed snapshot aligned).release token =
      supplied.release (supplied.identityComparison contextFormed snapshot aligned token) :=
  supplied.release_substitutionAt (TypedSubst.id contextFormed) snapshot
    ((pullSnapshot_identity_iff contextFormed snapshot).mpr aligned) token

theorem Supplied.identity_cut (contextFormed : CtxOK target) (snapshot : LawfulPackets target)
    (supplied : Supplied formed snapshot) (aligned : snapshot.formed = contextFormed)
    (token : (supplied.substIdentity contextFormed snapshot aligned).Token) (depth : Nat) :
    supplied.cutPullEquivAt (TypedSubst.id contextFormed) snapshot
        ((pullSnapshot_identity_iff contextFormed snapshot).mpr aligned) depth
        ((supplied.substIdentity contextFormed snapshot aligned).cut depth token) =
      supplied.cut depth (supplied.identityComparison contextFormed snapshot aligned token) :=
  supplied.cut_substitutionAt (TypedSubst.id contextFormed) snapshot
    ((pullSnapshot_identity_iff contextFormed snapshot).mpr aligned) token depth

theorem Supplied.prefix_context_id (contextFormed : CtxOK target) (formed : Formed target code) (depth : Nat) :
    (code.subst (TypedSubst.id contextFormed).data).prefixContext target depth =
      code.prefixContext target depth :=
  congrArg (fun raw => raw.prefixContext target depth) (formed.subst_id_raw contextFormed)

theorem Supplied.identity_prefix_data (contextFormed : CtxOK target) (snapshot : LawfulPackets target)
    (supplied : Supplied formed snapshot) (aligned : snapshot.formed = contextFormed)
    (token : (supplied.substIdentity contextFormed snapshot aligned).Token) (depth : Nat) :
    ((supplied.substIdentity contextFormed snapshot aligned).prefixSnapshot token depth).root =
      (supplied.prefixSnapshot (supplied.identityComparison contextFormed snapshot aligned token) depth).root ∧
    HEq ((supplied.substIdentity contextFormed snapshot aligned).prefixSnapshot token depth).packets
      (supplied.prefixSnapshot (supplied.identityComparison contextFormed snapshot aligned token) depth).packets := by
  constructor
  · rw [Supplied.prefix_root, Supplied.prefix_root]
  · have fresh := suppliedEmissions_substitutionAt supplied (TypedSubst.id contextFormed) snapshot
      ((pullSnapshot_identity_iff contextFormed snapshot).mpr aligned) token depth
    exact (supplied_prefix_data _ token depth).trans
      ((suppliedAppend_congr (congrArg (fun raw => suppliedFields raw depth) (formed.subst_id_raw contextFormed))
        snapshot.packets _ _ fresh).trans
          (supplied_prefix_data _ (supplied.identityComparison contextFormed snapshot aligned token) depth).symm)

theorem Supplied.identity_final_data (contextFormed : CtxOK target) (snapshot : LawfulPackets target)
    (supplied : Supplied formed snapshot) (aligned : snapshot.formed = contextFormed)
    (token : (supplied.substIdentity contextFormed snapshot aligned).Token) :
    ((supplied.substIdentity contextFormed snapshot aligned).final token).root =
      (supplied.final (supplied.identityComparison contextFormed snapshot aligned token)).root ∧
    HEq ((supplied.substIdentity contextFormed snapshot aligned).final token).packets
      (supplied.final (supplied.identityComparison contextFormed snapshot aligned token)).packets := by
  constructor
  · rw [Supplied.final_root, Supplied.final_root]
  · have changed := supplied_full_packets (supplied.substIdentity contextFormed snapshot aligned) token code.depth
      (by rw [supplied_depth_subst])
    have original := supplied_full_packets supplied (supplied.identityComparison contextFormed snapshot aligned token)
      code.depth (Nat.le_refl _)
    exact changed.symm.trans ((supplied.identity_prefix_data contextFormed snapshot aligned token code.depth).2.trans original)

private theorem supplied_snapshot_cast_eq {firstCtx secondCtx : Context} (contexts : firstCtx = secondCtx)
    (first : LawfulPackets firstCtx) (second : LawfulPackets secondCtx)
    (roots : first.root = second.root) (packets : HEq first.packets second.packets)
    (formed : HEq first.formed second.formed) : cast (congrArg LawfulPackets contexts) first = second := by
  cases contexts
  cases first
  cases second
  cases roots
  cases eq_of_heq packets
  cases eq_of_heq formed
  rfl

/-- Strict snapshot identity records the actual Type-valued formation alignment. -/
theorem Supplied.substComparison_prefix_eq (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets source)
    (supplied : Supplied formed (pullSnapshot τ (pullSnapshot σ snapshot)))
    (token : (supplied.substComposite σ τ snapshot).Token) (depth : Nat)
    (aligned : HEq ((supplied.substTwice σ τ snapshot).prefixSnapshot
        (supplied.substComparison σ τ snapshot token) depth).formed
      ((supplied.substComposite σ τ snapshot).prefixSnapshot token depth).formed) :
    cast (congrArg LawfulPackets (Supplied.prefix_context_comp σ τ formed depth))
      ((supplied.substTwice σ τ snapshot).prefixSnapshot (supplied.substComparison σ τ snapshot token) depth) =
        (supplied.substComposite σ τ snapshot).prefixSnapshot token depth :=
  supplied_snapshot_cast_eq (Supplied.prefix_context_comp σ τ formed depth) _ _
    (supplied.substComparison_prefix_data σ τ snapshot token depth).1
    (supplied.substComparison_prefix_data σ τ snapshot token depth).2 aligned

theorem Supplied.identity_prefix_eq (contextFormed : CtxOK target) (snapshot : LawfulPackets target)
    (supplied : Supplied formed snapshot) (aligned : snapshot.formed = contextFormed)
    (token : (supplied.substIdentity contextFormed snapshot aligned).Token) (depth : Nat)
    (certificates : HEq ((supplied.substIdentity contextFormed snapshot aligned).prefixSnapshot token depth).formed
      (supplied.prefixSnapshot (supplied.identityComparison contextFormed snapshot aligned token) depth).formed) :
    cast (congrArg LawfulPackets (Supplied.prefix_context_id contextFormed formed depth))
      ((supplied.substIdentity contextFormed snapshot aligned).prefixSnapshot token depth) =
        supplied.prefixSnapshot (supplied.identityComparison contextFormed snapshot aligned token) depth :=
  supplied_snapshot_cast_eq (Supplied.prefix_context_id contextFormed formed depth) _ _
    (supplied.identity_prefix_data contextFormed snapshot aligned token depth).1
    (supplied.identity_prefix_data contextFormed snapshot aligned token depth).2 certificates

theorem Supplied.final_context_comp (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (formed : Formed target code) :
    ((code.subst τ.data).subst σ.data).finalContext source = (code.subst (σ.comp τ).data).finalContext source :=
  congrArg (fun raw => raw.finalContext source) (formed.subst_comp_raw σ τ)

theorem Supplied.final_context_id (contextFormed : CtxOK target) (formed : Formed target code) :
    (code.subst (TypedSubst.id contextFormed).data).finalContext target = code.finalContext target :=
  congrArg (fun raw => raw.finalContext target) (formed.subst_id_raw contextFormed)

theorem Supplied.substComparison_final_eq (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets source)
    (supplied : Supplied formed (pullSnapshot τ (pullSnapshot σ snapshot)))
    (token : (supplied.substComposite σ τ snapshot).Token)
    (aligned : HEq ((supplied.substTwice σ τ snapshot).final (supplied.substComparison σ τ snapshot token)).formed
      ((supplied.substComposite σ τ snapshot).final token).formed) :
    cast (congrArg LawfulPackets (Supplied.final_context_comp σ τ formed))
      ((supplied.substTwice σ τ snapshot).final (supplied.substComparison σ τ snapshot token)) =
        (supplied.substComposite σ τ snapshot).final token :=
  supplied_snapshot_cast_eq (Supplied.final_context_comp σ τ formed) _ _
    (supplied.substComparison_final_data σ τ snapshot token).1
    (supplied.substComparison_final_data σ τ snapshot token).2 aligned

theorem Supplied.identity_final_eq (contextFormed : CtxOK target) (snapshot : LawfulPackets target)
    (supplied : Supplied formed snapshot) (aligned : snapshot.formed = contextFormed)
    (token : (supplied.substIdentity contextFormed snapshot aligned).Token)
    (certificates : HEq ((supplied.substIdentity contextFormed snapshot aligned).final token).formed
      (supplied.final (supplied.identityComparison contextFormed snapshot aligned token)).formed) :
    cast (congrArg LawfulPackets (Supplied.final_context_id contextFormed formed))
      ((supplied.substIdentity contextFormed snapshot aligned).final token) =
        supplied.final (supplied.identityComparison contextFormed snapshot aligned token) :=
  supplied_snapshot_cast_eq (Supplied.final_context_id contextFormed formed) _ _
    (supplied.identity_final_data contextFormed snapshot aligned token).1
    (supplied.identity_final_data contextFormed snapshot aligned token).2 certificates

end SuppliedCoherence

end Minerva.Affect.DependentCode.Nested


/-- info: 'Minerva.Affect.DependentCode.Nested.HeadCompatible.substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.HeadCompatible.substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.castCode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.castCode

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.substAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.substAt

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.subst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.subst

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.castCodeToken' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.castCodeToken

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.castCode_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.castCode_release

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.castCode_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.castCode_prefix

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.castCode_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.castCode_final

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.tokenPullEquivAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.tokenPullEquivAt

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.tokenPullEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.tokenPullEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.release_substitutionAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.release_substitutionAt

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.release_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.release_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.castCode_bank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.castCode_bank

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.bank_substitutionAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.bank_substitutionAt

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.bank_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.bank_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.query_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.query_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.prefixTable' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.prefixTable

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.prefix_substitutionAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.prefix_substitutionAt

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.prefix_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.prefix_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.final_substitutionAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.final_substitutionAt

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.final_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.final_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.castCodeCutToken' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.castCodeCutToken

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.castCode_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.castCode_cut

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.cutPullEquivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.cutPullEquivAt

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.cut_substitutionAt' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.cut_substitutionAt

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.substTwice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.substTwice

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.substComposite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.substComposite

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.substComparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.substComparison

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.substComparison_original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.substComparison_original

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.substComparison_bank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.substComparison_bank

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.substComparison_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.substComparison_query

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.substComparison_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.substComparison_release

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.substCutComparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.substCutComparison

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.substComparison_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.substComparison_cut

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.prefix_context_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.prefix_context_comp

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.substComparison_prefix_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.substComparison_prefix_data

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.substComparison_final_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.substComparison_final_data

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.substIdentity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.substIdentity

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.identityComparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.identityComparison

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.identity_bank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.identity_bank

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.identity_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.identity_query

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.identity_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.identity_release

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.identity_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.identity_cut

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.prefix_context_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.prefix_context_id

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.identity_prefix_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.identity_prefix_data

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.identity_final_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.identity_final_data

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.substComparison_prefix_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.substComparison_prefix_eq

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.identity_prefix_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.identity_prefix_eq

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.final_context_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.final_context_comp

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.final_context_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.final_context_id

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.substComparison_final_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.substComparison_final_eq

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.identity_final_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.identity_final_eq
