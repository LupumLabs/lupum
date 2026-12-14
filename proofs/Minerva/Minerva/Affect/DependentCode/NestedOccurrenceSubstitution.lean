import Minerva.Affect.DependentCode.NestedOccurrenceComposition
import Minerva.Affect.DependentCode.ScheduledOccurrenceSubstitution
import Minerva.Affect.DependentCode.NestedInterpretationSubstitution

/-! Typed transport follows the retained structural sites. Whole snapshots are
compared using the actual typed lifts and their formation certificates; no
injectivity of arbitrary snapshot pullback is assumed. -/

namespace Minerva.Affect.DependentCode.Nested

open Minerva.Affect.ScheduleBank
open scoped Classical

/-- A structural equivalence, including every lexical call and captured child index. -/
def Trace.substEquiv {source target : Nat} (code : Code) (σ : ScopedSubst source target) :
    Trace code ≃ Trace (code.subst σ) :=
  match code with
  | .done => Equiv.refl Unit
  | .call _ _ producer continuation =>
      Equiv.prodCongr (Scheduled.Site.substEquiv producer σ.root.raw σ.image)
        (Trace.substEquiv continuation σ.lift)

theorem Trace.release_substitution {source target : Nat} {code : Code}
    (σ : ScopedSubst source target) (trace : Trace code) :
    (Trace.substEquiv code σ trace).release = trace.release := by
  induction code generalizing source target with
  | done => rfl
  | call family origin producer continuation ih =>
      change max (Scheduled.Site.substEquiv producer σ.root.raw σ.image trace.1).release
        (Trace.substEquiv continuation σ.lift trace.2).release = max trace.1.release trace.2.release
      rw [Scheduled.Site.release_substitution, ih σ.lift trace.2]

theorem traces_substitution {source target : Nat} (code : Code) (σ : ScopedSubst source target) :
    (traces code).map (Trace.substEquiv code σ) = traces (code.subst σ) := by
  induction code generalizing source target with
  | done => rfl
  | call family origin producer continuation ih =>
      change List.map _ ((Scheduled.sites producer).flatMap _) = _
      rw [List.map_flatMap]
      change _ = (Scheduled.sites (producer.subst σ.root.raw σ.image)).flatMap _
      rw [← Scheduled.sites_substitution producer σ.root.raw σ.image, List.flatMap_map]
      apply List.flatMap_congr
      intro site _
      rw [List.map_map]
      change _ = List.map _ (traces (continuation.subst σ.lift))
      rw [← ih σ.lift, List.map_map]
      rfl

theorem traceBank_substitution {source target : Nat} (code : Code) (σ : ScopedSubst source target) :
    Bank.map (Trace.substEquiv code σ) (traceBank code) = traceBank (code.subst σ) := by
  unfold traceBank Bank.map
  rw [← traces_substitution code σ]
  simp only [List.map_map, Function.comp_def, Trace.release_substitution]

/-- Ordered erasure and the source-position bijection give the whole final
snapshot at the particular retained path, rather than merely its support. -/
theorem Trace.final_substitution {source target : Context} {code : Code}
    (formed : Formed target code) (σ : TypedSubst source target)
    (snapshot : LawfulPackets source) (trace : Trace code) :
    pullSnapshot (finalTable formed σ)
      (Trace.final (formed.subst σ) snapshot (Trace.substEquiv code σ.data trace)) =
        Trace.final formed (pullSnapshot σ snapshot) trace := by
  have aligned := queryDen_substitution formed σ snapshot trace.release
  rw [← query_traceBank (formed.subst σ), ← query_traceBank formed] at aligned
  rw [← traceBank_substitution code σ.data, Bank.query_map, List.map_map, List.map_map] at aligned
  exact List.map_inj_left.mp aligned trace (mem_query_traceBank trace)

/-- Cutting the actual source and substituting it preserve the same lexical cut. -/
theorem Code.prefix_substitution {source target : Nat} (code : Code)
    (σ : ScopedSubst source target) (depth : Nat) :
    (code.prefix depth).subst σ = (code.subst σ).prefix depth := by
  induction code generalizing source target depth with
  | done => rfl
  | call family origin producer continuation ih =>
      cases depth with
      | zero => rfl
      | succ depth => exact congrArg (Code.call _ _ _) (ih σ.lift depth)

/-- Every selected lexical prefix has a genuine lifted-table transport. The
actual prefix formation is retained; arbitrary formation records are not identified. -/
theorem Trace.prefix_substitution {source target : Context} {code : Code}
    (formed : Formed target code) (σ : TypedSubst source target)
    (snapshot : LawfulPackets source) (trace : Trace code) (depth : Nat) :
    cast (congrArg LawfulPackets (code.prefix_finalContext target depth))
      (pullSnapshot (finalTable (formed.prefix depth) σ)
        (Trace.final ((formed.prefix depth).subst σ) snapshot
          (Trace.substEquiv (code.prefix depth) σ.data (trace.prefix depth)))) =
        Trace.prefixSnapshot formed (pullSnapshot σ snapshot) trace depth := by
  rw [Trace.final_substitution]
  exact Trace.prefix_final formed (pullSnapshot σ snapshot) trace depth

theorem extendAt_substitution {source target : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} (annotation : Has target origin (.read family.domain))
    (producer : Scheduled.Formed target family origin code) (σ : TypedSubst source target)
    (snapshot : LawfulPackets source) (site : Scheduled.Site code) :
    pullSnapshot (σ.lift family origin annotation)
      (extendAt (σ.applyHas annotation) (producer.subst σ) snapshot
        (Scheduled.Site.substEquiv code σ.data.root.raw σ.data.image site)) =
      extendAt annotation producer (pullSnapshot σ snapshot) site := by
  exact Trace.final_substitution (.call annotation producer .done) σ snapshot ⟨site, ()⟩

theorem one_call_substitution {source target : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} (annotation : Has target origin (.read family.domain))
    (producer : Scheduled.Formed target family origin code) (σ : TypedSubst source target)
    (snapshot : LawfulPackets source) (endpoint : Nat) :
    (queryDen (.call (σ.applyHas annotation) (producer.subst σ) .done) snapshot endpoint).map
        (pullSnapshot (σ.lift family origin annotation)) =
      queryDen (.call annotation producer .done) (pullSnapshot σ snapshot) endpoint :=
  queryDen_substitution (.call annotation producer .done) σ snapshot endpoint

/-- Fresh-field recovery is local to this fixed common prefix and fixed lifted
annotation. It says nothing about injectivity of arbitrary snapshot pullback. -/
theorem pull_extend_same_prefix_injective {source target : Context} {family : Family} {origin : Expr}
    (σ : TypedSubst source target) (annotation : Has target origin (.read family.domain))
    (snapshot : LawfulPackets source) (first second : Child (σ.applyHas annotation) snapshot)
    (same : pullSnapshot (σ.lift family origin annotation) (extend (σ.applyHas annotation) snapshot first) =
      pullSnapshot (σ.lift family origin annotation) (extend (σ.applyHas annotation) snapshot second)) :
    extend (σ.applyHas annotation) snapshot first = extend (σ.applyHas annotation) snapshot second := by
  change pullSnapshot (σ.lift family origin annotation)
    (snapshot.snoc (σ.applyHas annotation) (whole (σ.applyHas annotation) snapshot first) rfl) =
    pullSnapshot (σ.lift family origin annotation)
      (snapshot.snoc (σ.applyHas annotation) (whole (σ.applyHas annotation) snapshot second) rfl) at same
  rw [pullSnapshot_lift_snoc, pullSnapshot_lift_snoc] at same
  have packets := congrArg (fun output : LawfulPackets (target ++ [⟨family, origin⟩]) =>
    output.lookup family target.length origin (by simp)) same
  rw [LawfulPackets.lookup_snoc_fresh, LawfulPackets.lookup_snoc_fresh] at packets
  have children : first = second := eq_of_heq (Sigma.mk.inj packets).2
  exact congrArg (extend (σ.applyHas annotation) snapshot) children

private theorem one_call_member {ctx : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} (annotation : Has ctx origin (.read family.domain))
    (producer : Scheduled.Formed ctx family origin code) (snapshot : LawfulPackets ctx)
    (endpoint : Nat) {answer : LawfulPackets (ctx ++ [⟨family, origin⟩])}
    (member : answer ∈ queryDen (.call annotation producer .done) snapshot endpoint) :
    ∃ child : Child annotation snapshot, answer = extend annotation snapshot child := by
  change answer ∈ (queryChildren annotation producer snapshot endpoint).flatMap
    (fun child => [extend annotation snapshot child]) at member
  obtain ⟨child, _, same⟩ := List.mem_flatMap.mp member
  exact ⟨child, List.mem_singleton.mp same⟩

private theorem reflect_one_call_member {source target : Context} {family : Family} {origin : Expr}
    {firstCode secondCode : Scheduled.Code} (σ : TypedSubst source target)
    (annotation : Has target origin (.read family.domain))
    (first : Scheduled.Formed source family (origin.subst σ.data.root.raw σ.data.image) firstCode)
    (second : Scheduled.Formed source family (origin.subst σ.data.root.raw σ.data.image) secondCode)
    (snapshot : LawfulPackets source) (endpoint : Nat)
    (same : ((queryDen (.call (σ.applyHas annotation) first .done) snapshot endpoint).map
        (pullSnapshot (σ.lift family origin annotation))).toFinset =
      ((queryDen (.call (σ.applyHas annotation) second .done) snapshot endpoint).map
        (pullSnapshot (σ.lift family origin annotation))).toFinset)
    {answer : LawfulPackets (source ++ [⟨family, origin.subst σ.data.root.raw σ.data.image⟩])}
    (member : answer ∈ queryDen (.call (σ.applyHas annotation) first .done) snapshot endpoint) :
    answer ∈ queryDen (.call (σ.applyHas annotation) second .done) snapshot endpoint := by
  have pulledMember := (List.toFinset.ext_iff.mp same _).mp
    (List.mem_map.mpr ⟨answer, member, rfl⟩)
  obtain ⟨other, otherMember, pulled⟩ := List.mem_map.mp pulledMember
  obtain ⟨firstChild, firstEq⟩ := one_call_member (σ.applyHas annotation) first snapshot endpoint member
  obtain ⟨secondChild, secondEq⟩ := one_call_member (σ.applyHas annotation) second snapshot endpoint otherMember
  rw [firstEq, secondEq] at pulled
  have recovered := pull_extend_same_prefix_injective σ annotation snapshot secondChild firstChild pulled
  rw [← firstEq, ← secondEq] at recovered
  exact recovered ▸ otherMember

/-- Only the freshly appended field is recovered. The common prefix and annotation
are fixed on both sides, so no cancellation of a noninjective substitution occurs. -/
theorem one_call_support_reflected {source target : Context} {family : Family} {origin : Expr}
    {firstCode secondCode : Scheduled.Code} (σ : TypedSubst source target)
    (annotation : Has target origin (.read family.domain))
    (first : Scheduled.Formed source family (origin.subst σ.data.root.raw σ.data.image) firstCode)
    (second : Scheduled.Formed source family (origin.subst σ.data.root.raw σ.data.image) secondCode)
    (snapshot : LawfulPackets source) (endpoint : Nat)
    (same : ((queryDen (.call (σ.applyHas annotation) first .done) snapshot endpoint).map
        (pullSnapshot (σ.lift family origin annotation))).toFinset =
      ((queryDen (.call (σ.applyHas annotation) second .done) snapshot endpoint).map
        (pullSnapshot (σ.lift family origin annotation))).toFinset) :
    (queryDen (.call (σ.applyHas annotation) first .done) snapshot endpoint).toFinset =
      (queryDen (.call (σ.applyHas annotation) second .done) snapshot endpoint).toFinset := by
  apply List.toFinset.ext
  intro answer
  exact ⟨reflect_one_call_member σ annotation first second snapshot endpoint same,
    reflect_one_call_member σ annotation second first snapshot endpoint same.symm⟩

/-- The chosen producer at every outer source position is transported by the
actual lifted typed table before any endpoint query. -/
def InnerTable.subst {source target : Context} {outerFamily innerFamily : Family}
    {outerOrigin innerOrigin : Expr} {outerCode innerCode : Scheduled.Code}
    (outerAnnotation : Has target outerOrigin (.read outerFamily.domain))
    (outerProducer : Scheduled.Formed target outerFamily outerOrigin outerCode)
    (innerAnnotation : Has (target ++ [⟨outerFamily, outerOrigin⟩]) innerOrigin (.read innerFamily.domain))
    (prescribed : Scheduled.Formed (target ++ [⟨outerFamily, outerOrigin⟩]) innerFamily innerOrigin innerCode)
    (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot σ snapshot)) :
    InnerTable (σ.applyHas outerAnnotation) (outerProducer.subst σ)
      ((σ.lift outerFamily outerOrigin outerAnnotation).applyHas innerAnnotation)
      (prescribed.subst (σ.lift outerFamily outerOrigin outerAnnotation)) snapshot where
  source site := (table.source ((Scheduled.Site.substEquiv outerCode σ.data.root.raw σ.data.image).symm site)).subst
    (σ.lift outerFamily outerOrigin outerAnnotation)
  compatible site endpoint := by
    let E := Scheduled.Site.substEquiv outerCode σ.data.root.raw σ.data.image
    let lifted := σ.lift outerFamily outerOrigin outerAnnotation
    have prefixEq : pullSnapshot lifted
        (extendAt (σ.applyHas outerAnnotation) (outerProducer.subst σ) snapshot site) =
      extendAt outerAnnotation outerProducer (pullSnapshot σ snapshot) (E.symm site) := by
      have transported := extendAt_substitution outerAnnotation outerProducer σ snapshot (E.symm site)
      rw [show E (E.symm site) = site from E.apply_symm_apply site] at transported
      exact transported
    apply one_call_support_reflected lifted innerAnnotation
    dsimp only [Scheduled.Program.subst]
    rw [one_call_substitution, one_call_substitution, prefixEq]
    exact table.compatible (E.symm site) endpoint

private theorem traces_cast {first second : Code} (same : first = second) :
    (traces first).map (Equiv.cast (congrArg Trace same)) = traces second := by
  cases same
  exact List.map_id _

/-- Identity is an ordered-position law, not merely an inverse law of the single-step equivalence. -/
theorem Trace.substEquiv_id {ctx : Context} {code : Code} (formed : Formed ctx code)
    (contextFormed : CtxOK ctx) (trace : Trace code) :
    Equiv.cast (congrArg Trace (formed.subst_id_raw contextFormed))
      (Trace.substEquiv code (TypedSubst.id contextFormed).data trace) = trace := by
  have enumeration := congrArg
    (List.map (Equiv.cast (congrArg Trace (formed.subst_id_raw contextFormed))))
    (traces_substitution code (TypedSubst.id contextFormed).data)
  rw [List.map_map, traces_cast (formed.subst_id_raw contextFormed)] at enumeration
  exact List.map_inj_left.mp (enumeration.trans (List.map_id _).symm) trace (mem_traces trace)

/-- Genuine substitution composition retains the same original structural path. -/
theorem Trace.substEquiv_comp {source middle target : Context} {code : Code}
    (σ : TypedSubst source middle) (τ : TypedSubst middle target) (formed : Formed target code)
    (trace : Trace code) :
    Equiv.cast (congrArg Trace (formed.subst_comp_raw σ τ))
      (Trace.substEquiv (code.subst τ.data) σ.data (Trace.substEquiv code τ.data trace)) =
        Trace.substEquiv code (σ.comp τ).data trace := by
  have enumeration := congrArg
    (List.map (Equiv.cast (congrArg Trace (formed.subst_comp_raw σ τ))))
    (traces_substitution (code.subst τ.data) σ.data)
  rw [← traces_substitution code τ.data, List.map_map, List.map_map] at enumeration
  rw [traces_cast (formed.subst_comp_raw σ τ),
    ← traces_substitution code (σ.comp τ).data] at enumeration
  exact List.map_inj_left.mp enumeration trace (mem_traces trace)

private theorem cast_call_trace {family : Family} {origin : Expr} {producer : Scheduled.Code}
    {first second : Code} (same : first = second) (site : Scheduled.Site producer) (trace : Trace first) :
    Equiv.cast (congrArg Trace (congrArg (Code.call family origin producer) same)) (site, trace) =
      (site, Equiv.cast (congrArg Trace same) trace) := by
  cases same
  rfl

/-- The transported full path has exactly the transported selected prefix. -/
theorem Trace.prefix_substEquiv {source target : Nat} {code : Code}
    (σ : ScopedSubst source target) (trace : Trace code) (depth : Nat) :
    Equiv.cast (congrArg Trace (code.prefix_substitution σ depth))
      (Trace.substEquiv (code.prefix depth) σ (trace.prefix depth)) =
        (Trace.substEquiv code σ trace).prefix depth := by
  induction code generalizing source target depth with
  | done => rfl
  | call family origin producer continuation ih =>
      cases depth with
      | zero => rfl
      | succ depth =>
          change Equiv.cast (congrArg Trace (congrArg (Code.call family
            (origin.subst σ.root.raw σ.image) (producer.subst σ.root.raw σ.image))
              (continuation.prefix_substitution σ.lift depth)))
            (Scheduled.Site.substEquiv producer σ.root.raw σ.image trace.1,
              Trace.substEquiv (continuation.prefix depth) σ.lift (trace.2.prefix depth)) =
            (Scheduled.Site.substEquiv producer σ.root.raw σ.image trace.1,
              (Trace.substEquiv continuation σ.lift trace.2).prefix depth)
          rw [cast_call_trace (continuation.prefix_substitution σ.lift depth)]
          exact congrArg (Prod.mk _) (ih σ.lift trace.2 depth)

section TableTransport

variable {source target : Context} {outerFamily innerFamily : Family}
  {outerOrigin innerOrigin : Expr} {outerCode innerCode : Scheduled.Code}
  {outerAnnotation : Has target outerOrigin (.read outerFamily.domain)}
  {outerProducer : Scheduled.Formed target outerFamily outerOrigin outerCode}
  {innerAnnotation : Has (target ++ [⟨outerFamily, outerOrigin⟩]) innerOrigin (.read innerFamily.domain)}
  {prescribed : Scheduled.Formed (target ++ [⟨outerFamily, outerOrigin⟩]) innerFamily innerOrigin innerCode}

/-- Pulling position names reverses the two actual structural equivalences. The
chosen per-position program remains the same supplied program under typed lift. -/
def InnerTable.tracePullEquiv (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot σ snapshot)) :
    (InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed σ snapshot table).Trace ≃ table.Trace :=
  (Equiv.sigmaCongrRight (fun site =>
    (Scheduled.Site.substEquiv
      (table.source ((Scheduled.Site.substEquiv outerCode σ.data.root.raw σ.data.image).symm site)).raw
      (σ.lift outerFamily outerOrigin outerAnnotation).data.root.raw
      (σ.lift outerFamily outerOrigin outerAnnotation).data.image).symm)).trans
    (Equiv.sigmaCongrLeft (β := fun site => Scheduled.Site (table.source site).raw)
      (Scheduled.Site.substEquiv outerCode σ.data.root.raw σ.data.image).symm)

theorem InnerTable.tracePull_parent (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot σ snapshot))
    (trace : (InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed σ snapshot table).Trace) :
    table.parent (InnerTable.tracePullEquiv σ snapshot table trace) =
      (Scheduled.Site.substEquiv outerCode σ.data.root.raw σ.data.image).symm trace.1 := rfl

theorem InnerTable.source_substitution (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot σ snapshot))
    (site : Scheduled.Site (outerCode.subst σ.data.root.raw σ.data.image)) :
    (InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed σ snapshot table).source site =
      (table.source ((Scheduled.Site.substEquiv outerCode σ.data.root.raw σ.data.image).symm site)).subst
        (σ.lift outerFamily outerOrigin outerAnnotation) := rfl

theorem InnerTable.prefix_substitution (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot σ snapshot))
    (trace : (InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed σ snapshot table).Trace) :
    pullSnapshot (σ.lift outerFamily outerOrigin outerAnnotation)
      (extendAt (σ.applyHas outerAnnotation) (outerProducer.subst σ) snapshot trace.1) =
      extendAt outerAnnotation outerProducer (pullSnapshot σ snapshot)
        (table.parent (InnerTable.tracePullEquiv σ snapshot table trace)) := by
  rw [InnerTable.tracePull_parent]
  have transported := extendAt_substitution outerAnnotation outerProducer σ snapshot
    ((Scheduled.Site.substEquiv outerCode σ.data.root.raw σ.data.image).symm trace.1)
  rw [Equiv.apply_symm_apply] at transported
  exact transported

theorem InnerTable.final_substitution (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot σ snapshot))
    (trace : (InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed σ snapshot table).Trace) :
    pullSnapshot ((σ.lift outerFamily outerOrigin outerAnnotation).lift innerFamily innerOrigin innerAnnotation)
      ((InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed σ snapshot table).final trace) =
        table.final (InnerTable.tracePullEquiv σ snapshot table trace) := by
  let E := Scheduled.Site.substEquiv outerCode σ.data.root.raw σ.data.image
  let lifted := σ.lift outerFamily outerOrigin outerAnnotation
  let chosen := table.source (E.symm trace.1)
  let innerE := Scheduled.Site.substEquiv chosen.raw lifted.data.root.raw lifted.data.image
  have transported := extendAt_substitution innerAnnotation chosen.formed lifted
    (extendAt (σ.applyHas outerAnnotation) (outerProducer.subst σ) snapshot trace.1) (innerE.symm trace.2)
  rw [show innerE (innerE.symm trace.2) = trace.2 from innerE.apply_symm_apply trace.2] at transported
  change _ = extendAt innerAnnotation chosen.formed
    (extendAt outerAnnotation outerProducer (pullSnapshot σ snapshot) (E.symm trace.1)) (innerE.symm trace.2)
  have prefixEq := InnerTable.prefix_substitution σ snapshot table trace
  change pullSnapshot lifted _ =
    extendAt outerAnnotation outerProducer (pullSnapshot σ snapshot) (E.symm trace.1) at prefixEq
  exact transported.trans (congrArg (fun prefixSnapshot =>
    extendAt innerAnnotation chosen.formed prefixSnapshot (innerE.symm trace.2)) prefixEq)

theorem InnerTable.release_substitution (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot σ snapshot))
    (trace : (InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed σ snapshot table).Trace) :
    table.release (InnerTable.tracePullEquiv σ snapshot table trace) =
      (InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed σ snapshot table).release trace := by
  let E := Scheduled.Site.substEquiv outerCode σ.data.root.raw σ.data.image
  let lifted := σ.lift outerFamily outerOrigin outerAnnotation
  let innerE := Scheduled.Site.substEquiv (table.source (E.symm trace.1)).raw lifted.data.root.raw lifted.data.image
  change max (E.symm trace.1).release (innerE.symm trace.2).release = max trace.1.release trace.2.release
  have outer := Scheduled.Site.release_substitution (E.symm trace.1) σ.data.root.raw σ.data.image
  have inner := Scheduled.Site.release_substitution (innerE.symm trace.2) lifted.data.root.raw lifted.data.image
  rw [show E (E.symm trace.1) = trace.1 from E.apply_symm_apply trace.1] at outer
  rw [show innerE (innerE.symm trace.2) = trace.2 from innerE.apply_symm_apply trace.2] at inner
  exact congrArg₂ max outer.symm inner.symm

private theorem siteBank_substitution (code : Scheduled.Code) (rootImage : Expr) (image : Nat → Expr) :
    Bank.map (Scheduled.Site.substEquiv code rootImage image) (siteBank code) =
      siteBank (code.subst rootImage image) := by
  unfold siteBank Bank.map
  rw [← Scheduled.sites_substitution code rootImage image]
  simp only [List.map_map, Function.comp_def, Scheduled.Site.release_substitution]

private theorem siteBank_substitution_inv (code : Scheduled.Code) (rootImage : Expr) (image : Nat → Expr) :
    Bank.map (Scheduled.Site.substEquiv code rootImage image).symm (siteBank (code.subst rootImage image)) =
      siteBank code := by
  rw [← siteBank_substitution code rootImage image]
  simp only [Bank.map, List.map_map, Function.comp_def, Equiv.symm_apply_apply]
  change List.map id (siteBank code) = siteBank code
  exact List.map_id _

private theorem map_table_flatten {A B : Type} (f : A → B) (outer : Bank (Bank A)) :
    Bank.map f (Bank.flatten outer) = Bank.flatten (Bank.map (Bank.map f) outer) := by
  simp only [Bank.map, Bank.flatten, Bank.raiseTime, List.map_flatMap, List.flatMap_map, List.map_map]
  rfl

/-- The complete ordered table bank commutes with the same position transport. -/
theorem InnerTable.bank_substitution (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot σ snapshot)) :
    Bank.map (InnerTable.tracePullEquiv σ snapshot table)
      (InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed σ snapshot table).bank =
        table.bank := by
  let E := Scheduled.Site.substEquiv outerCode σ.data.root.raw σ.data.image
  let lifted := σ.lift outerFamily outerOrigin outerAnnotation
  let changed := InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed σ snapshot table
  have each (site : Scheduled.Site (outerCode.subst σ.data.root.raw σ.data.image)) :
      Bank.map (InnerTable.tracePullEquiv σ snapshot table)
          (Bank.map (Sigma.mk site) (siteBank (changed.source site).raw)) =
        Bank.map (Sigma.mk (E.symm site)) (siteBank (table.source (E.symm site)).raw) := by
    calc
      _ = Bank.map (Sigma.mk (E.symm site))
          (Bank.map (Scheduled.Site.substEquiv (table.source (E.symm site)).raw
            lifted.data.root.raw lifted.data.image).symm (siteBank (changed.source site).raw)) := by
        simp only [Bank.map, List.map_map]
        rfl
      _ = _ := congrArg (Bank.map (Sigma.mk (E.symm site)))
        (siteBank_substitution_inv (table.source (E.symm site)).raw lifted.data.root.raw lifted.data.image)
  rw [InnerTable.bank, map_table_flatten, ← siteBank_substitution outerCode σ.data.root.raw σ.data.image]
  conv_rhs => unfold InnerTable.bank
  simp only [Bank.map, List.map_map, Function.comp_def]
  apply congrArg Bank.flatten
  apply List.map_inj_left.mpr
  intro event _
  apply congrArg (Event.mk event.release)
  have exactEq := each (E event.value)
  have finalEq := congrArg (fun site => Bank.map (Sigma.mk site) (siteBank (table.source site).raw))
    (E.symm_apply_apply event.value)
  have combined := exactEq.trans finalEq
  dsimp only [E, changed] at combined
  simp only [Bank.map, List.map_map, Function.comp_def] at combined
  convert combined using 1
  rfl

/-- Ordered endpoint queries preserve the chosen parent and inner position. -/
theorem InnerTable.query_substitution (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot σ snapshot))
    (endpoint : Nat) :
    ((InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed σ snapshot table).bank.query endpoint).map
      (InnerTable.tracePullEquiv σ snapshot table) = table.bank.query endpoint := by
  rw [← Bank.query_map, InnerTable.bank_substitution]

/-- Exact canonical program records recover the existing body when the selected
source formation certificate agrees. Without that alignment only data/erasure
laws are claimed, since CtxOK is Type-valued. -/
theorem InnerTable.canonical_substitution_source
    (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (aligned : snapshot.formed = σ.sourceFormed)
    (site : Scheduled.Site (outerCode.subst σ.data.root.raw σ.data.image)) :
    (InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed σ snapshot
      (InnerTable.canonical outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot σ snapshot))).source site =
    (InnerTable.canonical (σ.applyHas outerAnnotation) (outerProducer.subst σ)
      ((σ.lift outerFamily outerOrigin outerAnnotation).applyHas innerAnnotation)
      (prescribed.subst (σ.lift outerFamily outerOrigin outerAnnotation)) snapshot).source site := by
  change (⟨_, (σ.lift outerFamily outerOrigin outerAnnotation).sourceFormed, _, _⟩ :
    Scheduled.Program _ _ _) = ⟨_, (extendAt (σ.applyHas outerAnnotation) (outerProducer.subst σ) snapshot site).formed, _, _⟩
  exact congrArg (fun certificate => (⟨_, certificate, _, _⟩ : Scheduled.Program _ _ _))
    (congrArg (fun certificate => CtxOK.append certificate (σ.applyHas outerAnnotation)) aligned.symm)

end TableTransport

/-- Identity of evaluation uses the selected source certificate explicitly. -/
theorem Trace.final_substitution_id {ctx : Context} {code : Code} (formed : Formed ctx code)
    (contextFormed : CtxOK ctx) (snapshot : LawfulPackets ctx) (trace : Trace code)
    (aligned : snapshot.formed = contextFormed) :
    pullSnapshot (finalTable formed (TypedSubst.id contextFormed))
      (Trace.final (formed.subst (TypedSubst.id contextFormed)) snapshot
        (Trace.substEquiv code (TypedSubst.id contextFormed).data trace)) =
      Trace.final formed snapshot trace := by
  rw [Trace.final_substitution, (pullSnapshot_identity_iff contextFormed snapshot).mpr aligned]

/-- Composition evaluates the actual two substituted sources and uses the
composite of their actual final typed lifts. No formation-record cancellation is used. -/
theorem Trace.final_substitution_comp {source middle target : Context} {code : Code}
    (σ : TypedSubst source middle) (τ : TypedSubst middle target) (formed : Formed target code)
    (snapshot : LawfulPackets source) (trace : Trace code) :
    pullSnapshot ((finalTable (formed.subst τ) σ).comp (finalTable formed τ))
      (Trace.final ((formed.subst τ).subst σ) snapshot
        (Trace.substEquiv (code.subst τ.data) σ.data (Trace.substEquiv code τ.data trace))) =
      Trace.final formed (pullSnapshot (σ.comp τ) snapshot) trace := by
  rw [pullSnapshot_composition_eq, Trace.final_substitution, Trace.final_substitution,
    ← pullSnapshot_composition_eq]

/-- Two supplied-table transports compose through their actual final typed lifts.
This is equality of complete evaluated snapshots, not identity of arbitrary
Type-valued table or formation records. -/
theorem InnerTable.final_substitution_comp {source middle target : Context}
    {outerFamily innerFamily : Family} {outerOrigin innerOrigin : Expr}
    {outerCode innerCode : Scheduled.Code}
    (outerAnnotation : Has target outerOrigin (.read outerFamily.domain))
    (outerProducer : Scheduled.Formed target outerFamily outerOrigin outerCode)
    (innerAnnotation : Has (target ++ [⟨outerFamily, outerOrigin⟩]) innerOrigin (.read innerFamily.domain))
    (prescribed : Scheduled.Formed (target ++ [⟨outerFamily, outerOrigin⟩]) innerFamily innerOrigin innerCode)
    (σ : TypedSubst source middle) (τ : TypedSubst middle target) (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed
      (pullSnapshot τ (pullSnapshot σ snapshot))) :
    let firstLift := τ.lift outerFamily outerOrigin outerAnnotation
    let secondLift := σ.lift outerFamily (outerOrigin.subst τ.data.root.raw τ.data.image)
      (τ.applyHas outerAnnotation)
    let intermediate := InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed
      τ (pullSnapshot σ snapshot) table
    let latest := InnerTable.subst (τ.applyHas outerAnnotation) (outerProducer.subst τ)
      (firstLift.applyHas innerAnnotation) (prescribed.subst firstLift) σ snapshot intermediate
    ∀ trace : latest.Trace,
      pullSnapshot ((secondLift.lift innerFamily
          (innerOrigin.subst firstLift.data.root.raw firstLift.data.image)
          (firstLift.applyHas innerAnnotation)).comp
        (firstLift.lift innerFamily innerOrigin innerAnnotation)) (latest.final trace) =
        table.final (InnerTable.tracePullEquiv τ (pullSnapshot σ snapshot) table
          (InnerTable.tracePullEquiv σ snapshot intermediate trace)) := by
  dsimp only
  intro trace
  rw [pullSnapshot_composition_eq, InnerTable.final_substitution, InnerTable.final_substitution]

private theorem comp_heq {source middle target otherSource otherMiddle otherTarget : Nat}
    (first : ScopedSubst source middle) (second : ScopedSubst middle target)
    (otherFirst : ScopedSubst otherSource otherMiddle) (otherSecond : ScopedSubst otherMiddle otherTarget)
    (sources : source = otherSource) (middles : middle = otherMiddle) (targets : target = otherTarget)
    (firstEq : HEq first otherFirst) (secondEq : HEq second otherSecond) :
    HEq (first.comp second) (otherFirst.comp otherSecond) := by
  cases sources
  cases middles
  cases targets
  cases eq_of_heq firstEq
  cases eq_of_heq secondEq
  rfl

private theorem scheduled_subst_heq {source target otherSource otherTarget : Nat}
    (first : ScopedSubst source target) (second : ScopedSubst otherSource otherTarget)
    (sources : source = otherSource) (targets : target = otherTarget)
    (same : HEq first second) (code : Scheduled.Code) :
    code.subst first.root.raw first.image = code.subst second.root.raw second.image := by
  cases sources
  cases targets
  cases eq_of_heq same
  rfl

private theorem lifted_comp_data {source middle target : Context} {family : Family} {origin : Expr}
    (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (annotation : Has target origin (.read family.domain)) :
    HEq ((σ.comp τ).lift family origin annotation).data
      ((σ.lift family (origin.subst τ.data.root.raw τ.data.image) (τ.applyHas annotation)).comp
        (τ.lift family origin annotation)).data := by
  have sequential := comp_heq
    (σ.lift family (origin.subst τ.data.root.raw τ.data.image) (τ.applyHas annotation)).data
    (τ.lift family origin annotation).data σ.data.lift τ.data.lift
    (by simp only [List.length_append, List.length_singleton])
    (by simp only [List.length_append, List.length_singleton])
    (by simp only [List.length_append, List.length_singleton])
    (TypedSubst.lift_data σ family _ _) (TypedSubst.lift_data τ family origin annotation)
  exact (TypedSubst.lift_data (σ.comp τ) family origin annotation).trans
    ((sequential.trans (heq_of_eq (ScopedSubst.lift_comp σ.data τ.data))).symm)

private theorem lifted_code_comp {source middle target : Context} {family innerFamily : Family}
    {origin innerOrigin : Expr} {code : Scheduled.Code}
    (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (annotation : Has target origin (.read family.domain))
    (formed : Scheduled.Formed (target ++ [⟨family, origin⟩]) innerFamily innerOrigin code) :
    (code.subst (τ.lift family origin annotation).data.root.raw (τ.lift family origin annotation).data.image).subst
        (σ.lift family (origin.subst τ.data.root.raw τ.data.image) (τ.applyHas annotation)).data.root.raw
        (σ.lift family (origin.subst τ.data.root.raw τ.data.image) (τ.applyHas annotation)).data.image =
      code.subst ((σ.comp τ).lift family origin annotation).data.root.raw
        ((σ.comp τ).lift family origin annotation).data.image := by
  apply (formed.subst_comp_scoped
    (σ.lift family (origin.subst τ.data.root.raw τ.data.image) (τ.applyHas annotation)).data
    (τ.lift family origin annotation).data).trans
  exact scheduled_subst_heq _ _
    (by simp only [List.length_append, List.length_singleton]) rfl
    (lifted_comp_data σ τ annotation).symm code

private theorem id_heq_width {first second : Nat} (same : first = second) :
    HEq (ScopedSubst.id first) (ScopedSubst.id second) := by
  cases same
  rfl

private theorem lifted_code_id {ctx : Context} {family innerFamily : Family}
    {origin innerOrigin : Expr} {code : Scheduled.Code}
    (contextFormed : CtxOK ctx) (annotation : Has ctx origin (.read family.domain))
    (formed : Scheduled.Formed (ctx ++ [⟨family, origin⟩]) innerFamily innerOrigin code) :
    code.subst ((TypedSubst.id contextFormed).lift family origin annotation).data.root.raw
      ((TypedSubst.id contextFormed).lift family origin annotation).data.image = code := by
  have idData : HEq ((TypedSubst.id contextFormed).lift family origin annotation).data
      (ScopedSubst.id (ctx ++ [(⟨family, origin⟩ : FieldDecl)]).length) := by
    have width : ctx.length + 1 = (ctx ++ [(⟨family, origin⟩ : FieldDecl)]).length := by simp
    exact (TypedSubst.lift_data (TypedSubst.id contextFormed) family origin annotation).trans
      ((heq_of_eq (ScopedSubst.lift_id ctx.length)).trans (id_heq_width width))
  exact (scheduled_subst_heq _ _
    (by simp only [List.length_append, List.length_singleton]) rfl idData code).trans
    formed.subst_id_scoped

/-- Reindex only an established equality of actual root snapshots. The supplied
programs are retained definitionally, including their Type-valued certificates. -/
def InnerTable.reindexSnapshot {ctx : Context} {outerFamily innerFamily : Family}
    {outerOrigin innerOrigin : Expr} {outerCode innerCode : Scheduled.Code}
    {outerAnnotation : Has ctx outerOrigin (.read outerFamily.domain)}
    {outerProducer : Scheduled.Formed ctx outerFamily outerOrigin outerCode}
    {innerAnnotation : Has (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerOrigin (.read innerFamily.domain)}
    {prescribed : Scheduled.Formed (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerFamily innerOrigin innerCode}
    {first second : LawfulPackets ctx}
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed first) (same : first = second) :
    InnerTable outerAnnotation outerProducer innerAnnotation prescribed second where
  source := table.source
  compatible site endpoint := by cases same; exact table.compatible site endpoint

section TableValues

variable {ctx : Context} {outerFamily innerFamily : Family} {outerOrigin innerOrigin : Expr}
  {outerCode innerCode : Scheduled.Code}
  {outerAnnotation : Has ctx outerOrigin (.read outerFamily.domain)}
  {outerProducer : Scheduled.Formed ctx outerFamily outerOrigin outerCode}
  {innerAnnotation : Has (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerOrigin (.read innerFamily.domain)}
  {prescribed : Scheduled.Formed (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerFamily innerOrigin innerCode}
  {snapshot : LawfulPackets ctx}

def InnerTable.prefixSnapshot
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot) (trace : table.Trace) :=
  extendAt outerAnnotation outerProducer snapshot trace.1

def InnerTable.outerPacket
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot) (trace : table.Trace) : Packet outerFamily :=
  Scheduled.evalSite outerProducer snapshot.env () trace.1

def InnerTable.innerPacket
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot) (trace : table.Trace) : Packet innerFamily :=
  Scheduled.evalSite (table.source trace.1).formed (table.prefixSnapshot trace).env () trace.2

private theorem extendAt_packets {ctx : Context} {family : Family} {origin : Expr} {code : Scheduled.Code}
    (annotation : Has ctx origin (.read family.domain)) (producer : Scheduled.Formed ctx family origin code)
    (snapshot : LawfulPackets ctx) (site : Scheduled.Site code) :
    (extendAt annotation producer snapshot site).packets =
      snapshot.packets.snoc ⟨family, origin⟩ (Scheduled.evalSite producer snapshot.env () site) :=
  congrArg (snapshot.packets.snoc ⟨family, origin⟩) (whole_childAt annotation producer snapshot site)

private theorem InnerTable.prefix_packets
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot) (trace : table.Trace) :
    (table.prefixSnapshot trace).packets = snapshot.packets.snoc ⟨outerFamily, outerOrigin⟩ (table.outerPacket trace) :=
  extendAt_packets outerAnnotation outerProducer snapshot trace.1

private theorem InnerTable.final_packets
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot) (trace : table.Trace) :
    (table.final trace).packets =
      (snapshot.packets.snoc ⟨outerFamily, outerOrigin⟩ (table.outerPacket trace)).snoc
        ⟨innerFamily, innerOrigin⟩ (table.innerPacket trace) :=
  (extendAt_packets innerAnnotation (table.source trace.1).formed (table.prefixSnapshot trace) trace.2).trans
    (congrArg (fun data => data.snoc ⟨innerFamily, innerOrigin⟩ (table.innerPacket trace)) (table.prefix_packets trace))

end TableValues

/-- An actual typed lift keeps its fresh whole packet unchanged. This projects
only the fresh field of the actual snoc equation, not arbitrary pulled data. -/
theorem evalSite_snapshot_substitution {source target : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} (annotation : Has target origin (.read family.domain))
    (producer : Scheduled.Formed target family origin code) (σ : TypedSubst source target)
    (snapshot : LawfulPackets source) (site : Scheduled.Site code) :
    Scheduled.evalSite (producer.subst σ) snapshot.env ()
        (Scheduled.Site.substEquiv code σ.data.root.raw σ.data.image site) =
      Scheduled.evalSite producer (pullSnapshot σ snapshot).env () site := by
  have extended := extendAt_substitution annotation producer σ snapshot site
  change pullSnapshot (σ.lift family origin annotation)
    (snapshot.snoc (σ.applyHas annotation) _ rfl) = _ at extended
  rw [pullSnapshot_lift_snoc] at extended
  have fresh := congrArg (fun output : LawfulPackets (target ++ [⟨family, origin⟩]) =>
    output.lookup family target.length origin (by simp)) extended
  rw [LawfulPackets.lookup_snoc_fresh, extendAt_packet] at fresh
  exact (whole_childAt _ _ _ _).symm.trans fresh

section TablePacketTransport

variable {source target : Context} {outerFamily innerFamily : Family} {outerOrigin innerOrigin : Expr}
  {outerCode innerCode : Scheduled.Code}
  {outerAnnotation : Has target outerOrigin (.read outerFamily.domain)}
  {outerProducer : Scheduled.Formed target outerFamily outerOrigin outerCode}
  {innerAnnotation : Has (target ++ [⟨outerFamily, outerOrigin⟩]) innerOrigin (.read innerFamily.domain)}
  {prescribed : Scheduled.Formed (target ++ [⟨outerFamily, outerOrigin⟩]) innerFamily innerOrigin innerCode}

theorem InnerTable.outerPacket_substitution (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot σ snapshot))
    (trace : (InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed σ snapshot table).Trace) :
    (InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed σ snapshot table).outerPacket trace =
      table.outerPacket (InnerTable.tracePullEquiv σ snapshot table trace) := by
  have actual := evalSite_snapshot_substitution outerAnnotation outerProducer σ snapshot
    ((Scheduled.Site.substEquiv outerCode σ.data.root.raw σ.data.image).symm trace.1)
  rw [Equiv.apply_symm_apply] at actual
  exact actual

theorem InnerTable.innerPacket_substitution (σ : TypedSubst source target) (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot σ snapshot))
    (trace : (InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed σ snapshot table).Trace) :
    (InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed σ snapshot table).innerPacket trace =
      table.innerPacket (InnerTable.tracePullEquiv σ snapshot table trace) := by
  let E := Scheduled.Site.substEquiv outerCode σ.data.root.raw σ.data.image
  let chosen := table.source (E.symm trace.1)
  let lifted := σ.lift outerFamily outerOrigin outerAnnotation
  let innerE := Scheduled.Site.substEquiv chosen.raw lifted.data.root.raw lifted.data.image
  have actual := evalSite_snapshot_substitution innerAnnotation chosen.formed lifted
    (extendAt (σ.applyHas outerAnnotation) (outerProducer.subst σ) snapshot trace.1) (innerE.symm trace.2)
  rw [show innerE (innerE.symm trace.2) = trace.2 from innerE.apply_symm_apply trace.2] at actual
  have prefixEq := InnerTable.prefix_substitution σ snapshot table trace
  rw [prefixEq] at actual
  exact actual

end TablePacketTransport

section TableCoherence

variable {source middle target : Context} {outerFamily innerFamily : Family}
  {outerOrigin innerOrigin : Expr} {outerCode innerCode : Scheduled.Code}
  {outerAnnotation : Has target outerOrigin (.read outerFamily.domain)}
  {outerProducer : Scheduled.Formed target outerFamily outerOrigin outerCode}
  {innerAnnotation : Has (target ++ [⟨outerFamily, outerOrigin⟩]) innerOrigin (.read innerFamily.domain)}
  {prescribed : Scheduled.Formed (target ++ [⟨outerFamily, outerOrigin⟩]) innerFamily innerOrigin innerCode}

def InnerTable.substTwice (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot τ (pullSnapshot σ snapshot))) :=
  InnerTable.subst (τ.applyHas outerAnnotation) (outerProducer.subst τ)
    ((τ.lift outerFamily outerOrigin outerAnnotation).applyHas innerAnnotation)
    (prescribed.subst (τ.lift outerFamily outerOrigin outerAnnotation)) σ snapshot
    (InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed τ (pullSnapshot σ snapshot) table)

def InnerTable.substComposite (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot τ (pullSnapshot σ snapshot))) :=
  InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed (σ.comp τ) snapshot
    (table.reindexSnapshot (pullSnapshot_composition_eq σ τ snapshot).symm)

/-- Compare the full actual position pairs through their retained common source,
without equating differently presented context or formation records. -/
def InnerTable.substComparison (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot τ (pullSnapshot σ snapshot))) :
    (InnerTable.substComposite σ τ snapshot table).Trace ≃ (InnerTable.substTwice σ τ snapshot table).Trace :=
  let original := table.reindexSnapshot (pullSnapshot_composition_eq σ τ snapshot).symm
  let intermediate := InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed τ (pullSnapshot σ snapshot) table
  (InnerTable.tracePullEquiv (σ.comp τ) snapshot original).trans
    ((InnerTable.tracePullEquiv σ snapshot intermediate).trans
      (InnerTable.tracePullEquiv τ (pullSnapshot σ snapshot) table)).symm

/-- The comparison matches the entire chosen original pair, not merely the parent or value. -/
theorem InnerTable.substComparison_original (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot τ (pullSnapshot σ snapshot)))
    (trace : (InnerTable.substComposite σ τ snapshot table).Trace) :
    let original := table.reindexSnapshot (pullSnapshot_composition_eq σ τ snapshot).symm
    let intermediate := InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed τ (pullSnapshot σ snapshot) table
    InnerTable.tracePullEquiv τ (pullSnapshot σ snapshot) table
      (InnerTable.tracePullEquiv σ snapshot intermediate (InnerTable.substComparison σ τ snapshot table trace)) =
      InnerTable.tracePullEquiv (σ.comp τ) snapshot original trace := by
  let original := table.reindexSnapshot (pullSnapshot_composition_eq σ τ snapshot).symm
  let intermediate := InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed τ (pullSnapshot σ snapshot) table
  let first := InnerTable.tracePullEquiv σ snapshot intermediate
  let second := InnerTable.tracePullEquiv τ (pullSnapshot σ snapshot) table
  let direct := InnerTable.tracePullEquiv (σ.comp τ) snapshot original
  change (first.trans second) ((first.trans second).symm (direct trace)) = direct trace
  exact (first.trans second).apply_symm_apply (direct trace)

theorem InnerTable.substComparison_parent (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot τ (pullSnapshot σ snapshot)))
    (trace : (InnerTable.substComposite σ τ snapshot table).Trace) :
    Equiv.cast (congrArg Scheduled.Site (outerProducer.subst_comp_scoped σ.data τ.data))
      ((InnerTable.substTwice σ τ snapshot table).parent (InnerTable.substComparison σ τ snapshot table trace)) =
        (InnerTable.substComposite σ τ snapshot table).parent trace := by
  let Eσ := Scheduled.Site.substEquiv (outerCode.subst τ.data.root.raw τ.data.image) σ.data.root.raw σ.data.image
  let Eτ := Scheduled.Site.substEquiv outerCode τ.data.root.raw τ.data.image
  let E := Scheduled.Site.substEquiv outerCode (σ.comp τ).data.root.raw (σ.comp τ).data.image
  have originals : Eτ.symm (Eσ.symm (InnerTable.substComparison σ τ snapshot table trace).1) = E.symm trace.1 := by
    exact congrArg (fun original : table.Trace => original.1)
      (InnerTable.substComparison_original σ τ snapshot table trace)
  have parents := congrArg (fun site => Eσ (Eτ site)) originals
  simp only [Equiv.apply_symm_apply] at parents
  change Equiv.cast (congrArg Scheduled.Site (outerProducer.subst_comp_scoped σ.data τ.data))
    (InnerTable.substComparison σ τ snapshot table trace).1 = trace.1
  rw [parents]
  exact (Scheduled.Site.substEquiv_comp σ τ outerProducer (E.symm trace.1)).trans (E.apply_symm_apply trace.1)

theorem InnerTable.substComparison_source (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot τ (pullSnapshot σ snapshot)))
    (trace : (InnerTable.substComposite σ τ snapshot table).Trace) :
    ((InnerTable.substTwice σ τ snapshot table).source
      (InnerTable.substComparison σ τ snapshot table trace).1).raw =
        ((InnerTable.substComposite σ τ snapshot table).source trace.1).raw := by
  let Eσ := Scheduled.Site.substEquiv (outerCode.subst τ.data.root.raw τ.data.image) σ.data.root.raw σ.data.image
  let Eτ := Scheduled.Site.substEquiv outerCode τ.data.root.raw τ.data.image
  let E := Scheduled.Site.substEquiv outerCode (σ.comp τ).data.root.raw (σ.comp τ).data.image
  have originals : Eτ.symm (Eσ.symm (InnerTable.substComparison σ τ snapshot table trace).1) = E.symm trace.1 := by
    exact congrArg (fun original : table.Trace => original.1)
      (InnerTable.substComparison_original σ τ snapshot table trace)
  change (((table.source (Eτ.symm (Eσ.symm _))).raw.subst
    (τ.lift outerFamily outerOrigin outerAnnotation).data.root.raw
    (τ.lift outerFamily outerOrigin outerAnnotation).data.image).subst
    (σ.lift outerFamily (outerOrigin.subst τ.data.root.raw τ.data.image) (τ.applyHas outerAnnotation)).data.root.raw
    (σ.lift outerFamily (outerOrigin.subst τ.data.root.raw τ.data.image) (τ.applyHas outerAnnotation)).data.image) = _
  rw [originals]
  exact lifted_code_comp σ τ outerAnnotation (table.source (E.symm trace.1)).formed

private theorem bank_map_equiv_inv {A B : Type} (equivalence : A ≃ B) (bank : Bank A) :
    Bank.map equivalence.symm (Bank.map equivalence bank) = bank := by
  simp only [Bank.map, List.map_map, Function.comp_def, Equiv.symm_apply_apply]
  change List.map id bank = bank
  exact List.map_id _

theorem InnerTable.substComparison_bank (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot τ (pullSnapshot σ snapshot))) :
    Bank.map (InnerTable.substComparison σ τ snapshot table) (InnerTable.substComposite σ τ snapshot table).bank =
      (InnerTable.substTwice σ τ snapshot table).bank := by
  let original := table.reindexSnapshot (pullSnapshot_composition_eq σ τ snapshot).symm
  let intermediate := InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed τ (pullSnapshot σ snapshot) table
  let direct := InnerTable.tracePullEquiv (σ.comp τ) snapshot original
  let twice := (InnerTable.tracePullEquiv σ snapshot intermediate).trans
    (InnerTable.tracePullEquiv τ (pullSnapshot σ snapshot) table)
  have one : Bank.map direct (InnerTable.substComposite σ τ snapshot table).bank = table.bank :=
    InnerTable.bank_substitution (σ.comp τ) snapshot original
  have two : Bank.map twice (InnerTable.substTwice σ τ snapshot table).bank = table.bank := by
    have staged := (congrArg (Bank.map (InnerTable.tracePullEquiv τ (pullSnapshot σ snapshot) table))
      (InnerTable.bank_substitution σ snapshot intermediate)).trans
        (InnerTable.bank_substitution τ (pullSnapshot σ snapshot) table)
    simpa only [Bank.map, List.map_map, Function.comp_def, Equiv.trans_apply,
      InnerTable.substTwice, intermediate, twice] using staged

  calc
    _ = Bank.map twice.symm (Bank.map direct (InnerTable.substComposite σ τ snapshot table).bank) := by
      simp only [Bank.map, List.map_map]
      rfl
    _ = Bank.map twice.symm table.bank := congrArg (Bank.map twice.symm) one
    _ = Bank.map twice.symm (Bank.map twice (InnerTable.substTwice σ τ snapshot table).bank) :=
      congrArg (Bank.map twice.symm) two.symm
    _ = _ := bank_map_equiv_inv twice _

theorem InnerTable.substComparison_query (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot τ (pullSnapshot σ snapshot)))
    (endpoint : Nat) :
    ((InnerTable.substComposite σ τ snapshot table).bank.query endpoint).map
      (InnerTable.substComparison σ τ snapshot table) = (InnerTable.substTwice σ τ snapshot table).bank.query endpoint := by
  rw [← Bank.query_map, InnerTable.substComparison_bank]

theorem InnerTable.substComparison_release (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot τ (pullSnapshot σ snapshot)))
    (trace : (InnerTable.substComposite σ τ snapshot table).Trace) :
    (InnerTable.substTwice σ τ snapshot table).release (InnerTable.substComparison σ τ snapshot table trace) =
      (InnerTable.substComposite σ τ snapshot table).release trace := by
  let original := table.reindexSnapshot (pullSnapshot_composition_eq σ τ snapshot).symm
  let intermediate := InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed τ (pullSnapshot σ snapshot) table
  let changed := InnerTable.substComparison σ τ snapshot table trace
  have one := InnerTable.release_substitution σ snapshot intermediate changed
  have two := InnerTable.release_substitution τ (pullSnapshot σ snapshot) table
    (InnerTable.tracePullEquiv σ snapshot intermediate changed)
  have direct := InnerTable.release_substitution (σ.comp τ) snapshot original trace
  exact one.symm.trans (two.symm.trans
    ((congrArg table.release (InnerTable.substComparison_original σ τ snapshot table trace)).trans direct))

theorem InnerTable.reindexSnapshot_final {first second : LawfulPackets target}
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed first)
    (same : first = second) (trace : table.Trace) :
    (table.reindexSnapshot same).final trace = table.final trace := by
  cases same
  rfl

/-- Direct and successive transports evaluate the same complete original answer
through their actual final typed tables. Context certificates are retained by
those tables rather than identified by an unproved record equality. -/
theorem InnerTable.substComparison_final (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot τ (pullSnapshot σ snapshot)))
    (trace : (InnerTable.substComposite σ τ snapshot table).Trace) :
    let firstLift := τ.lift outerFamily outerOrigin outerAnnotation
    let secondLift := σ.lift outerFamily (outerOrigin.subst τ.data.root.raw τ.data.image) (τ.applyHas outerAnnotation)
    pullSnapshot (((σ.comp τ).lift outerFamily outerOrigin outerAnnotation).lift innerFamily innerOrigin innerAnnotation)
        ((InnerTable.substComposite σ τ snapshot table).final trace) =
      pullSnapshot ((secondLift.lift innerFamily
          (innerOrigin.subst firstLift.data.root.raw firstLift.data.image) (firstLift.applyHas innerAnnotation)).comp
        (firstLift.lift innerFamily innerOrigin innerAnnotation))
        ((InnerTable.substTwice σ τ snapshot table).final (InnerTable.substComparison σ τ snapshot table trace)) := by
  dsimp only
  let original := table.reindexSnapshot (pullSnapshot_composition_eq σ τ snapshot).symm
  let intermediate := InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed τ (pullSnapshot σ snapshot) table
  have direct := InnerTable.final_substitution (σ.comp τ) snapshot original trace
  have successive := InnerTable.final_substitution_comp outerAnnotation outerProducer innerAnnotation prescribed σ τ snapshot table
    (InnerTable.substComparison σ τ snapshot table trace)
  exact direct.trans ((InnerTable.reindexSnapshot_final table
    (pullSnapshot_composition_eq σ τ snapshot).symm _).trans
      ((congrArg table.final (InnerTable.substComparison_original σ τ snapshot table trace).symm).trans successive.symm))

/-- Identity transport is rooted in the selected formation certificate. -/
def InnerTable.substIdentity (contextFormed : CtxOK target) (snapshot : LawfulPackets target)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (aligned : snapshot.formed = contextFormed) :=
  InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed (TypedSubst.id contextFormed) snapshot
    (table.reindexSnapshot ((pullSnapshot_identity_iff contextFormed snapshot).mpr aligned).symm)

def InnerTable.identityComparison (contextFormed : CtxOK target) (snapshot : LawfulPackets target)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (aligned : snapshot.formed = contextFormed) :
    (InnerTable.substIdentity contextFormed snapshot table aligned).Trace ≃ table.Trace :=
  InnerTable.tracePullEquiv (TypedSubst.id contextFormed) snapshot
    (table.reindexSnapshot ((pullSnapshot_identity_iff contextFormed snapshot).mpr aligned).symm)

theorem InnerTable.identity_parent (contextFormed : CtxOK target) (snapshot : LawfulPackets target)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (aligned : snapshot.formed = contextFormed)
    (trace : (InnerTable.substIdentity contextFormed snapshot table aligned).Trace) :
    Equiv.cast (congrArg Scheduled.Site outerProducer.subst_id_scoped) trace.1 =
      (InnerTable.identityComparison contextFormed snapshot table aligned trace).1 := by
  let E := Scheduled.Site.substEquiv outerCode (TypedSubst.id contextFormed).data.root.raw
    (TypedSubst.id contextFormed).data.image
  have fixed := Scheduled.Site.substEquiv_id outerProducer contextFormed (E.symm trace.1)
  rw [show E (E.symm trace.1) = trace.1 from E.apply_symm_apply trace.1] at fixed
  exact fixed

theorem InnerTable.identity_source (contextFormed : CtxOK target) (snapshot : LawfulPackets target)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (aligned : snapshot.formed = contextFormed)
    (trace : (InnerTable.substIdentity contextFormed snapshot table aligned).Trace) :
    ((InnerTable.substIdentity contextFormed snapshot table aligned).source trace.1).raw =
      (table.source (InnerTable.identityComparison contextFormed snapshot table aligned trace).1).raw := by
  exact lifted_code_id contextFormed outerAnnotation (table.source
    ((Scheduled.Site.substEquiv outerCode (TypedSubst.id contextFormed).data.root.raw
      (TypedSubst.id contextFormed).data.image).symm trace.1)).formed

private theorem sites_cast {first second : Scheduled.Code} (same : first = second) :
    (Scheduled.sites first).map (Equiv.cast (congrArg Scheduled.Site same)) = Scheduled.sites second := by
  cases same
  exact List.map_id _

private theorem site_fixed (code : Scheduled.Code) (rootImage : Expr) (image : Nat → Expr)
    (same : code.subst rootImage image = code) (site : Scheduled.Site code) :
    Equiv.cast (congrArg Scheduled.Site same) (Scheduled.Site.substEquiv code rootImage image site) = site := by
  have enumeration := congrArg (List.map (Equiv.cast (congrArg Scheduled.Site same)))
    (Scheduled.sites_substitution code rootImage image)
  rw [List.map_map, sites_cast same] at enumeration
  exact List.map_inj_left.mp (enumeration.trans (List.map_id _).symm) site (Scheduled.mem_sites site)

/-- Identity also fixes the selected inner position after the actual source-code
cast, including duplicate equal captured children. -/
theorem InnerTable.identity_inner (contextFormed : CtxOK target) (snapshot : LawfulPackets target)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (aligned : snapshot.formed = contextFormed)
    (trace : (InnerTable.substIdentity contextFormed snapshot table aligned).Trace) :
    Equiv.cast (congrArg Scheduled.Site (InnerTable.identity_source contextFormed snapshot table aligned trace)) trace.2 =
      (InnerTable.identityComparison contextFormed snapshot table aligned trace).2 := by
  let E := Scheduled.Site.substEquiv outerCode (TypedSubst.id contextFormed).data.root.raw
    (TypedSubst.id contextFormed).data.image
  let chosen := table.source (E.symm trace.1)
  let lifted := (TypedSubst.id contextFormed).lift outerFamily outerOrigin outerAnnotation
  let innerE := Scheduled.Site.substEquiv chosen.raw lifted.data.root.raw lifted.data.image
  have fixed := site_fixed chosen.raw lifted.data.root.raw lifted.data.image
    (lifted_code_id contextFormed outerAnnotation chosen.formed) (innerE.symm trace.2)
  rw [show innerE (innerE.symm trace.2) = trace.2 from innerE.apply_symm_apply trace.2] at fixed
  exact fixed

theorem InnerTable.identity_release (contextFormed : CtxOK target) (snapshot : LawfulPackets target)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (aligned : snapshot.formed = contextFormed)
    (trace : (InnerTable.substIdentity contextFormed snapshot table aligned).Trace) :
    table.release (InnerTable.identityComparison contextFormed snapshot table aligned trace) =
      (InnerTable.substIdentity contextFormed snapshot table aligned).release trace :=
  InnerTable.release_substitution (TypedSubst.id contextFormed) snapshot
    (table.reindexSnapshot ((pullSnapshot_identity_iff contextFormed snapshot).mpr aligned).symm) trace

theorem InnerTable.identity_bank (contextFormed : CtxOK target) (snapshot : LawfulPackets target)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (aligned : snapshot.formed = contextFormed) :
    Bank.map (InnerTable.identityComparison contextFormed snapshot table aligned)
      (InnerTable.substIdentity contextFormed snapshot table aligned).bank = table.bank :=
  InnerTable.bank_substitution (TypedSubst.id contextFormed) snapshot
    (table.reindexSnapshot ((pullSnapshot_identity_iff contextFormed snapshot).mpr aligned).symm)

theorem InnerTable.identity_query (contextFormed : CtxOK target) (snapshot : LawfulPackets target)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (aligned : snapshot.formed = contextFormed) (endpoint : Nat) :
    ((InnerTable.substIdentity contextFormed snapshot table aligned).bank.query endpoint).map
      (InnerTable.identityComparison contextFormed snapshot table aligned) = table.bank.query endpoint := by
  rw [← Bank.query_map, InnerTable.identity_bank]

theorem InnerTable.identity_final (contextFormed : CtxOK target) (snapshot : LawfulPackets target)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (aligned : snapshot.formed = contextFormed)
    (trace : (InnerTable.substIdentity contextFormed snapshot table aligned).Trace) :
    pullSnapshot (((TypedSubst.id contextFormed).lift outerFamily outerOrigin outerAnnotation).lift
        innerFamily innerOrigin innerAnnotation)
      ((InnerTable.substIdentity contextFormed snapshot table aligned).final trace) =
        table.final (InnerTable.identityComparison contextFormed snapshot table aligned trace) :=
  (InnerTable.final_substitution (TypedSubst.id contextFormed) snapshot
    (table.reindexSnapshot ((pullSnapshot_identity_iff contextFormed snapshot).mpr aligned).symm) trace).trans
      (InnerTable.reindexSnapshot_final table ((pullSnapshot_identity_iff contextFormed snapshot).mpr aligned).symm _)

private theorem InnerTable.reindex_outerPacket {first second : LawfulPackets target}
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed first)
    (same : first = second) (trace : table.Trace) :
    (table.reindexSnapshot same).outerPacket trace = table.outerPacket trace := by cases same; rfl

private theorem InnerTable.reindex_innerPacket {first second : LawfulPackets target}
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed first)
    (same : first = second) (trace : table.Trace) :
    (table.reindexSnapshot same).innerPacket trace = table.innerPacket trace := by cases same; rfl

/-- The actual outer whole packets agree before any snapshot pullback. -/
theorem InnerTable.substComparison_outerPacket (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot τ (pullSnapshot σ snapshot)))
    (trace : (InnerTable.substComposite σ τ snapshot table).Trace) :
    (InnerTable.substTwice σ τ snapshot table).outerPacket (InnerTable.substComparison σ τ snapshot table trace) =
      (InnerTable.substComposite σ τ snapshot table).outerPacket trace := by
  let original := table.reindexSnapshot (pullSnapshot_composition_eq σ τ snapshot).symm
  let intermediate := InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed τ (pullSnapshot σ snapshot) table
  let changed := InnerTable.substComparison σ τ snapshot table trace
  have one := InnerTable.outerPacket_substitution σ snapshot intermediate changed
  have two := InnerTable.outerPacket_substitution τ (pullSnapshot σ snapshot) table
    (InnerTable.tracePullEquiv σ snapshot intermediate changed)
  have direct := InnerTable.outerPacket_substitution (σ.comp τ) snapshot original trace
  exact one.trans (two.trans
    ((congrArg table.outerPacket (InnerTable.substComparison_original σ τ snapshot table trace)).trans
      ((InnerTable.reindex_outerPacket table (pullSnapshot_composition_eq σ τ snapshot).symm _).symm.trans direct.symm)))

/-- The actual inner whole packets agree, including their complete dependent origins. -/
theorem InnerTable.substComparison_innerPacket (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot τ (pullSnapshot σ snapshot)))
    (trace : (InnerTable.substComposite σ τ snapshot table).Trace) :
    (InnerTable.substTwice σ τ snapshot table).innerPacket (InnerTable.substComparison σ τ snapshot table trace) =
      (InnerTable.substComposite σ τ snapshot table).innerPacket trace := by
  let original := table.reindexSnapshot (pullSnapshot_composition_eq σ τ snapshot).symm
  let intermediate := InnerTable.subst outerAnnotation outerProducer innerAnnotation prescribed τ (pullSnapshot σ snapshot) table
  let changed := InnerTable.substComparison σ τ snapshot table trace
  have one := InnerTable.innerPacket_substitution σ snapshot intermediate changed
  have two := InnerTable.innerPacket_substitution τ (pullSnapshot σ snapshot) table
    (InnerTable.tracePullEquiv σ snapshot intermediate changed)
  have direct := InnerTable.innerPacket_substitution (σ.comp τ) snapshot original trace
  exact one.trans (two.trans
    ((congrArg table.innerPacket (InnerTable.substComparison_original σ τ snapshot table trace)).trans
      ((InnerTable.reindex_innerPacket table (pullSnapshot_composition_eq σ τ snapshot).symm _).symm.trans direct.symm)))

theorem InnerTable.identity_outerPacket (contextFormed : CtxOK target) (snapshot : LawfulPackets target)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (aligned : snapshot.formed = contextFormed)
    (trace : (InnerTable.substIdentity contextFormed snapshot table aligned).Trace) :
    (InnerTable.substIdentity contextFormed snapshot table aligned).outerPacket trace =
      table.outerPacket (InnerTable.identityComparison contextFormed snapshot table aligned trace) :=
  (InnerTable.outerPacket_substitution (TypedSubst.id contextFormed) snapshot
    (table.reindexSnapshot ((pullSnapshot_identity_iff contextFormed snapshot).mpr aligned).symm) trace).trans
      (InnerTable.reindex_outerPacket table ((pullSnapshot_identity_iff contextFormed snapshot).mpr aligned).symm _)

theorem InnerTable.identity_innerPacket (contextFormed : CtxOK target) (snapshot : LawfulPackets target)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (aligned : snapshot.formed = contextFormed)
    (trace : (InnerTable.substIdentity contextFormed snapshot table aligned).Trace) :
    (InnerTable.substIdentity contextFormed snapshot table aligned).innerPacket trace =
      table.innerPacket (InnerTable.identityComparison contextFormed snapshot table aligned trace) :=
  (InnerTable.innerPacket_substitution (TypedSubst.id contextFormed) snapshot
    (table.reindexSnapshot ((pullSnapshot_identity_iff contextFormed snapshot).mpr aligned).symm) trace).trans
      (InnerTable.reindex_innerPacket table ((pullSnapshot_identity_iff contextFormed snapshot).mpr aligned).symm _)

private theorem expr_comp {source middle target : Nat} (σ : ScopedSubst source middle)
    (τ : ScopedSubst middle target) (expression : Expr) (bounded : expression.Scoped target) :
    (expression.subst τ.root.raw τ.image).subst σ.root.raw σ.image =
      expression.subst (σ.comp τ).root.raw (σ.comp τ).image :=
  (congrArg ScopedExpr.raw (ScopedSubst.applyExpr_comp σ τ ⟨expression, bounded⟩)).symm

private theorem expr_id {width : Nat} (expression : Expr) (bounded : expression.Scoped width) :
    expression.subst (ScopedSubst.id width).root.raw (ScopedSubst.id width).image = expression :=
  congrArg ScopedExpr.raw (ScopedSubst.applyExpr_id ⟨expression, bounded⟩)

private theorem expr_subst_heq {source target otherSource otherTarget : Nat}
    (first : ScopedSubst source target) (second : ScopedSubst otherSource otherTarget)
    (sources : source = otherSource) (targets : target = otherTarget)
    (same : HEq first second) (expression : Expr) :
    expression.subst first.root.raw first.image = expression.subst second.root.raw second.image := by
  cases sources
  cases targets
  cases eq_of_heq same
  rfl

private theorem lifted_expr_comp (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (expression : Expr) (bounded : expression.Scoped (target ++ [(⟨outerFamily, outerOrigin⟩ : FieldDecl)]).length) :
    (expression.subst (τ.lift outerFamily outerOrigin outerAnnotation).data.root.raw
      (τ.lift outerFamily outerOrigin outerAnnotation).data.image).subst
      (σ.lift outerFamily (outerOrigin.subst τ.data.root.raw τ.data.image) (τ.applyHas outerAnnotation)).data.root.raw
      (σ.lift outerFamily (outerOrigin.subst τ.data.root.raw τ.data.image) (τ.applyHas outerAnnotation)).data.image =
    expression.subst ((σ.comp τ).lift outerFamily outerOrigin outerAnnotation).data.root.raw
      ((σ.comp τ).lift outerFamily outerOrigin outerAnnotation).data.image :=
  (expr_comp _ _ expression bounded).trans (expr_subst_heq _ _
    (by simp only [List.length_append, List.length_singleton]) rfl
      (lifted_comp_data σ τ outerAnnotation).symm expression)

private theorem lifted_expr_id (contextFormed : CtxOK target) (expression : Expr)
    (bounded : expression.Scoped (target ++ [(⟨outerFamily, outerOrigin⟩ : FieldDecl)]).length) :
    expression.subst ((TypedSubst.id contextFormed).lift outerFamily outerOrigin outerAnnotation).data.root.raw
      ((TypedSubst.id contextFormed).lift outerFamily outerOrigin outerAnnotation).data.image = expression := by
  have width : target.length + 1 = (target ++ [(⟨outerFamily, outerOrigin⟩ : FieldDecl)]).length := by simp
  have same := (TypedSubst.lift_data (TypedSubst.id contextFormed) outerFamily outerOrigin outerAnnotation).trans
    ((heq_of_eq (ScopedSubst.lift_id target.length)).trans (id_heq_width width))
  exact (expr_subst_heq _ _
    (by simp only [List.length_append, List.length_singleton]) rfl same expression).trans (expr_id expression bounded)

/-- Actual inserted contexts agree by bounded origin composition. -/
theorem InnerTable.prefix_context_comp (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (annotation : Has target outerOrigin (.read outerFamily.domain)) :
    (source ++ [(⟨outerFamily, (outerOrigin.subst τ.data.root.raw τ.data.image).subst σ.data.root.raw σ.data.image⟩ : FieldDecl)]) =
      source ++ [⟨outerFamily, outerOrigin.subst (σ.comp τ).data.root.raw (σ.comp τ).data.image⟩] :=
  congrArg (fun expression => source ++ [(⟨outerFamily, expression⟩ : FieldDecl)])
    (expr_comp σ.data τ.data outerOrigin annotation.scoped)

theorem InnerTable.final_context_comp (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (annotation : Has target outerOrigin (.read outerFamily.domain))
    (nextAnnotation : Has (target ++ [⟨outerFamily, outerOrigin⟩]) innerOrigin (.read innerFamily.domain)) :
    let firstLift := τ.lift outerFamily outerOrigin annotation
    let secondLift := σ.lift outerFamily (outerOrigin.subst τ.data.root.raw τ.data.image) (τ.applyHas annotation)
    (source ++ [⟨outerFamily, (outerOrigin.subst τ.data.root.raw τ.data.image).subst σ.data.root.raw σ.data.image⟩]) ++
      [⟨innerFamily, (innerOrigin.subst firstLift.data.root.raw firstLift.data.image).subst
        secondLift.data.root.raw secondLift.data.image⟩] =
    (source ++ [⟨outerFamily, outerOrigin.subst (σ.comp τ).data.root.raw (σ.comp τ).data.image⟩]) ++
      [⟨innerFamily, innerOrigin.subst ((σ.comp τ).lift outerFamily outerOrigin annotation).data.root.raw
        ((σ.comp τ).lift outerFamily outerOrigin annotation).data.image⟩] := by
  dsimp only
  exact congrArg₂ List.append (InnerTable.prefix_context_comp σ τ annotation)
    (congrArg (fun expression => [(⟨innerFamily, expression⟩ : FieldDecl)])
      (lifted_expr_comp (outerAnnotation := annotation) σ τ innerOrigin nextAnnotation.scoped))

theorem InnerTable.prefix_context_id (contextFormed : CtxOK target)
    (annotation : Has target outerOrigin (.read outerFamily.domain)) :
    (target ++ [(⟨outerFamily, outerOrigin.subst (TypedSubst.id contextFormed).data.root.raw
      (TypedSubst.id contextFormed).data.image⟩ : FieldDecl)]) = target ++ [⟨outerFamily, outerOrigin⟩] :=
  congrArg (fun expression => target ++ [(⟨outerFamily, expression⟩ : FieldDecl)]) (expr_id outerOrigin annotation.scoped)

theorem InnerTable.final_context_id (contextFormed : CtxOK target)
    (annotation : Has target outerOrigin (.read outerFamily.domain))
    (nextAnnotation : Has (target ++ [⟨outerFamily, outerOrigin⟩]) innerOrigin (.read innerFamily.domain)) :
    (target ++ [⟨outerFamily, outerOrigin.subst (TypedSubst.id contextFormed).data.root.raw
      (TypedSubst.id contextFormed).data.image⟩]) ++
      [⟨innerFamily, innerOrigin.subst ((TypedSubst.id contextFormed).lift outerFamily outerOrigin annotation).data.root.raw
        ((TypedSubst.id contextFormed).lift outerFamily outerOrigin annotation).data.image⟩] =
      (target ++ [⟨outerFamily, outerOrigin⟩]) ++ [⟨innerFamily, innerOrigin⟩] :=
  congrArg₂ List.append (InnerTable.prefix_context_id contextFormed annotation)
    (congrArg (fun expression => [(⟨innerFamily, expression⟩ : FieldDecl)])
      (lifted_expr_id (outerAnnotation := annotation) contextFormed innerOrigin nextAnnotation.scoped))

private theorem snoc_data_heq {firstCtx secondCtx : Context} {family : Family} {firstOrigin secondOrigin : Expr}
    (contexts : firstCtx = secondCtx) (origins : firstOrigin = secondOrigin)
    (first : PacketData firstCtx) (second : PacketData secondCtx) (same : HEq first second)
    (firstPacket secondPacket : Packet family) (packets : firstPacket = secondPacket) :
    HEq (first.snoc ⟨family, firstOrigin⟩ firstPacket) (second.snoc ⟨family, secondOrigin⟩ secondPacket) := by
  cases contexts
  cases origins
  cases eq_of_heq same
  cases packets
  rfl

/-- Actual outer-prefix root and complete packet data, before pullback. Both
prefixes extend the same input snapshot with the equal whole outer packet. -/
theorem InnerTable.substComparison_prefix_data (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot τ (pullSnapshot σ snapshot)))
    (trace : (InnerTable.substComposite σ τ snapshot table).Trace) :
    ((InnerTable.substTwice σ τ snapshot table).prefixSnapshot (InnerTable.substComparison σ τ snapshot table trace)).root =
        ((InnerTable.substComposite σ τ snapshot table).prefixSnapshot trace).root ∧
      HEq ((InnerTable.substTwice σ τ snapshot table).prefixSnapshot (InnerTable.substComparison σ τ snapshot table trace)).packets
        ((InnerTable.substComposite σ τ snapshot table).prefixSnapshot trace).packets := by
  constructor
  · rfl
  · rw [InnerTable.prefix_packets, InnerTable.prefix_packets]
    exact snoc_data_heq rfl (expr_comp σ.data τ.data outerOrigin outerAnnotation.scoped)
      _ _ HEq.rfl _ _ (InnerTable.substComparison_outerPacket σ τ snapshot table trace)

/-- Actual final root and ALL complete retained packet fields agree. Only the
fresh whole packets are recovered; no arbitrary snapshot pullback is cancelled. -/
theorem InnerTable.substComparison_final_data (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot τ (pullSnapshot σ snapshot)))
    (trace : (InnerTable.substComposite σ τ snapshot table).Trace) :
    ((InnerTable.substTwice σ τ snapshot table).final (InnerTable.substComparison σ τ snapshot table trace)).root =
        ((InnerTable.substComposite σ τ snapshot table).final trace).root ∧
      HEq ((InnerTable.substTwice σ τ snapshot table).final (InnerTable.substComparison σ τ snapshot table trace)).packets
        ((InnerTable.substComposite σ τ snapshot table).final trace).packets := by
  constructor
  · rfl
  · rw [InnerTable.final_packets, InnerTable.final_packets]
    exact snoc_data_heq (InnerTable.prefix_context_comp σ τ outerAnnotation)
      (lifted_expr_comp (outerAnnotation := outerAnnotation) σ τ innerOrigin innerAnnotation.scoped) _ _
      (snoc_data_heq rfl (expr_comp σ.data τ.data outerOrigin outerAnnotation.scoped) _ _ HEq.rfl _ _
        (InnerTable.substComparison_outerPacket σ τ snapshot table trace)) _ _
      (InnerTable.substComparison_innerPacket σ τ snapshot table trace)

theorem InnerTable.identity_prefix_data (contextFormed : CtxOK target) (snapshot : LawfulPackets target)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (aligned : snapshot.formed = contextFormed)
    (trace : (InnerTable.substIdentity contextFormed snapshot table aligned).Trace) :
    ((InnerTable.substIdentity contextFormed snapshot table aligned).prefixSnapshot trace).root =
        (table.prefixSnapshot (InnerTable.identityComparison contextFormed snapshot table aligned trace)).root ∧
      HEq ((InnerTable.substIdentity contextFormed snapshot table aligned).prefixSnapshot trace).packets
        (table.prefixSnapshot (InnerTable.identityComparison contextFormed snapshot table aligned trace)).packets := by
  constructor
  · rfl
  · rw [InnerTable.prefix_packets, InnerTable.prefix_packets]
    exact snoc_data_heq rfl (expr_id outerOrigin outerAnnotation.scoped) _ _ HEq.rfl _ _
      (InnerTable.identity_outerPacket contextFormed snapshot table aligned trace)

theorem InnerTable.identity_final_data (contextFormed : CtxOK target) (snapshot : LawfulPackets target)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (aligned : snapshot.formed = contextFormed)
    (trace : (InnerTable.substIdentity contextFormed snapshot table aligned).Trace) :
    ((InnerTable.substIdentity contextFormed snapshot table aligned).final trace).root =
        (table.final (InnerTable.identityComparison contextFormed snapshot table aligned trace)).root ∧
      HEq ((InnerTable.substIdentity contextFormed snapshot table aligned).final trace).packets
        (table.final (InnerTable.identityComparison contextFormed snapshot table aligned trace)).packets := by
  constructor
  · rfl
  · rw [InnerTable.final_packets, InnerTable.final_packets]
    exact snoc_data_heq (InnerTable.prefix_context_id contextFormed outerAnnotation)
      (lifted_expr_id (outerAnnotation := outerAnnotation) contextFormed innerOrigin innerAnnotation.scoped) _ _
      (snoc_data_heq rfl (expr_id outerOrigin outerAnnotation.scoped) _ _ HEq.rfl _ _
        (InnerTable.identity_outerPacket contextFormed snapshot table aligned trace)) _ _
      (InnerTable.identity_innerPacket contextFormed snapshot table aligned trace)

private theorem snapshot_cast_eq {firstCtx secondCtx : Context} (contexts : firstCtx = secondCtx)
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

/-- Strict record equality additionally records the transported Type-valued
formation-certificate alignment; it is not inferred from root and packet data. -/
theorem InnerTable.substComparison_final_eq (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (snapshot : LawfulPackets source)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed (pullSnapshot τ (pullSnapshot σ snapshot)))
    (trace : (InnerTable.substComposite σ τ snapshot table).Trace)
    (formed : HEq ((InnerTable.substTwice σ τ snapshot table).final (InnerTable.substComparison σ τ snapshot table trace)).formed
      ((InnerTable.substComposite σ τ snapshot table).final trace).formed) :
    cast (congrArg LawfulPackets (InnerTable.final_context_comp σ τ outerAnnotation innerAnnotation))
      ((InnerTable.substTwice σ τ snapshot table).final (InnerTable.substComparison σ τ snapshot table trace)) =
        (InnerTable.substComposite σ τ snapshot table).final trace :=
  snapshot_cast_eq (InnerTable.final_context_comp σ τ outerAnnotation innerAnnotation) _ _ (InnerTable.substComparison_final_data σ τ snapshot table trace).1
    (InnerTable.substComparison_final_data σ τ snapshot table trace).2 formed

theorem InnerTable.identity_final_eq (contextFormed : CtxOK target) (snapshot : LawfulPackets target)
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (aligned : snapshot.formed = contextFormed)
    (trace : (InnerTable.substIdentity contextFormed snapshot table aligned).Trace)
    (formed : HEq ((InnerTable.substIdentity contextFormed snapshot table aligned).final trace).formed
      (table.final (InnerTable.identityComparison contextFormed snapshot table aligned trace)).formed) :
    cast (congrArg LawfulPackets (InnerTable.final_context_id contextFormed outerAnnotation innerAnnotation))
      ((InnerTable.substIdentity contextFormed snapshot table aligned).final trace) =
        table.final (InnerTable.identityComparison contextFormed snapshot table aligned trace) :=
  snapshot_cast_eq (InnerTable.final_context_id contextFormed outerAnnotation innerAnnotation) _ _ (InnerTable.identity_final_data contextFormed snapshot table aligned trace).1
    (InnerTable.identity_final_data contextFormed snapshot table aligned trace).2 formed

end TableCoherence

end Minerva.Affect.DependentCode.Nested







/-- info: 'Minerva.Affect.DependentCode.Nested.Trace.substEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Trace.substEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.Trace.release_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Trace.release_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.traces_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.traces_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.traceBank_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.traceBank_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.Trace.final_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Trace.final_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.Code.prefix_substitution' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Code.prefix_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.Trace.prefix_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Trace.prefix_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.extendAt_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.extendAt_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.one_call_substitution' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.one_call_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.pull_extend_same_prefix_injective' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.pull_extend_same_prefix_injective

/-- info: 'Minerva.Affect.DependentCode.Nested.one_call_support_reflected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.one_call_support_reflected

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.subst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.subst

/-- info: 'Minerva.Affect.DependentCode.Nested.Trace.substEquiv_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Trace.substEquiv_id

/-- info: 'Minerva.Affect.DependentCode.Nested.Trace.substEquiv_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Trace.substEquiv_comp

/-- info: 'Minerva.Affect.DependentCode.Nested.Trace.prefix_substEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Trace.prefix_substEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.tracePullEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.tracePullEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.tracePull_parent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.tracePull_parent

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.source_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.source_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.prefix_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.prefix_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.final_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.final_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.release_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.release_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.bank_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.bank_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.query_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.query_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.canonical_substitution_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.canonical_substitution_source

/-- info: 'Minerva.Affect.DependentCode.Nested.Trace.final_substitution_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Trace.final_substitution_id

/-- info: 'Minerva.Affect.DependentCode.Nested.Trace.final_substitution_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Trace.final_substitution_comp

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.final_substitution_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.final_substitution_comp

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.reindexSnapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.reindexSnapshot

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.prefixSnapshot' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.prefixSnapshot

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.outerPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.outerPacket

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.innerPacket' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.innerPacket

/-- info: 'Minerva.Affect.DependentCode.Nested.evalSite_snapshot_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.evalSite_snapshot_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.outerPacket_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.outerPacket_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.innerPacket_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.innerPacket_substitution

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.substTwice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.substTwice

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.substComposite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.substComposite

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.substComparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.substComparison

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.substComparison_original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.substComparison_original

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.substComparison_parent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.substComparison_parent

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.substComparison_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.substComparison_source

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.substComparison_bank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.substComparison_bank

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.substComparison_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.substComparison_query

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.substComparison_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.substComparison_release

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.reindexSnapshot_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.reindexSnapshot_final

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.substComparison_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.substComparison_final

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.substIdentity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.substIdentity

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.identityComparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.identityComparison

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.identity_parent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.identity_parent

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.identity_source' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.identity_source

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.identity_inner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.identity_inner

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.identity_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.identity_release

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.identity_bank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.identity_bank

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.identity_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.identity_query

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.identity_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.identity_final

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.substComparison_outerPacket' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.substComparison_outerPacket

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.substComparison_innerPacket' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.substComparison_innerPacket

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.identity_outerPacket' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.identity_outerPacket

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.identity_innerPacket' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.identity_innerPacket

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.prefix_context_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.prefix_context_comp

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.final_context_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.final_context_comp

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.prefix_context_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.prefix_context_id

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.final_context_id' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.final_context_id

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.substComparison_prefix_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.substComparison_prefix_data

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.substComparison_final_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.substComparison_final_data

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.identity_prefix_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.identity_prefix_data

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.identity_final_data' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.identity_final_data

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.substComparison_final_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.substComparison_final_eq

/-- info: 'Minerva.Affect.DependentCode.Nested.InnerTable.identity_final_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.InnerTable.identity_final_eq
