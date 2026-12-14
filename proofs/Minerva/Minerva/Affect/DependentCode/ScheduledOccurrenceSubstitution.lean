import Minerva.Affect.DependentCode.ScheduledOccurrences
import Minerva.Affect.DependentCode.ScheduledSubstitution

/-! Genuine typed substitution transports source positions without merging
captured indices, even when distinct stored expressions become identical. -/

namespace Minerva.Affect.DependentCode.Scheduled

open Minerva.Affect.ScheduleBank

private def captureIndex (rootImage : Expr) (image : Nat → Expr) (children : List (Nat × Code))
    (index : Fin children.length) : Fin (children.map (fun child =>
      (child.1, child.2.subst rootImage image))).length :=
  ⟨index.val, by simpa only [List.length_map] using index.isLt⟩

private theorem captureCode (rootImage : Expr) (image : Nat → Expr) (children : List (Nat × Code))
    (index : Fin children.length) :
    ((children.map (fun child => (child.1, child.2.subst rootImage image))).get
      (captureIndex rootImage image children index)).2 = (children.get index).2.subst rootImage image := by
  simp only [captureIndex, List.get_eq_getElem, List.getElem_map]

private def captureImage (rootImage : Expr) (image : Nat → Expr) (children : List (Nat × Code))
    (index : Fin children.length) (inner : Site ((children.get index).2.subst rootImage image)) :
    Site (.joinCaptured (children.map (fun child => (child.1, child.2.subst rootImage image)))) :=
  .captured (captureIndex rootImage image children index)
    ((Equiv.cast (congrArg Site (captureCode rootImage image children index))).symm inner)

private def substSite (rootImage : Expr) (image : Nat → Expr) {code : Code}
    (site : Site code) : Site (code.subst rootImage image) := by
  cases site with
  | emit => rw [Code.subst_emit]; exact .emit
  | left inner => rw [Code.subst_choice]; exact .left (substSite rootImage image inner)
  | right inner => rw [Code.subst_choice]; exact .right (substSite rootImage image inner)
  | gate inner => rw [Code.subst_gate]; exact .gate (substSite rootImage image inner)
  | @captured children index inner =>
      rw [Code.subst_joinCaptured]
      exact captureImage rootImage image children index (substSite rootImage image inner)
termination_by structural site

private theorem finRange_cast {first second : Nat} (same : first = second) :
    (List.finRange first).map (Fin.cast same) = List.finRange second := by
  cases same
  simp

private theorem sites_cast {first second : Code} (same : first = second) :
    (sites first).map (Equiv.cast (congrArg Site same)) = sites second := by
  cases same
  exact List.map_id _

private theorem cast_mpr {α β : Type} (forward backward : α = β) (value : β) :
    cast forward (backward.mpr value) = value := by
  cases forward
  rfl

private theorem subst_left (rootImage : Expr) (image : Nat → Expr) (first second : Code)
    (inner : Site first) :
    (Equiv.cast (congrArg Site (Code.subst_choice first second rootImage image)))
      (substSite rootImage image inner.left) = Site.left (substSite rootImage image inner) := by
  rw [substSite]
  simp only [Equiv.cast_apply]
  exact cast_mpr _ _ _

private theorem subst_right (rootImage : Expr) (image : Nat → Expr) (first second : Code)
    (inner : Site second) :
    (Equiv.cast (congrArg Site (Code.subst_choice first second rootImage image)))
      (substSite rootImage image inner.right) = Site.right (substSite rootImage image inner) := by
  rw [substSite]
  simp only [Equiv.cast_apply]
  exact cast_mpr _ _ _

private theorem subst_gate (rootImage : Expr) (image : Nat → Expr) (release : Nat) (child : Code)
    (inner : Site child) :
    (Equiv.cast (congrArg Site (Code.subst_gate release child rootImage image)))
      (substSite rootImage image (Site.gate (release := release) inner)) =
        Site.gate (substSite rootImage image inner) := by
  rw [substSite]
  simp only [Equiv.cast_apply]
  exact cast_mpr _ _ _

private theorem subst_captured (rootImage : Expr) (image : Nat → Expr)
    (children : List (Nat × Code)) (index : Fin children.length) (inner : Site (children.get index).2) :
    (Equiv.cast (congrArg Site (Code.subst_joinCaptured children rootImage image)))
      (substSite rootImage image (Site.captured index inner)) =
        captureImage rootImage image children index (substSite rootImage image inner) := by
  rw [substSite]
  simp only [Equiv.cast_apply]
  exact cast_mpr _ _ _

private theorem captureImage_sites (rootImage : Expr) (image : Nat → Expr)
    (children : List (Nat × Code)) (index : Fin children.length) :
    (sites ((children.get index).2.subst rootImage image)).map (captureImage rootImage image children index) =
      (sites ((children.map (fun child => (child.1, child.2.subst rootImage image))).get
        (captureIndex rootImage image children index)).2).map
          (Site.captured (captureIndex rootImage image children index)) := by
  rw [← sites_cast (captureCode rootImage image children index).symm, List.map_map]
  rfl

private theorem subst_sites (code : Code) (rootImage : Expr) (image : Nat → Expr) :
    (sites code).map (substSite rootImage image) = sites (code.subst rootImage image) := by
  cases code with
  | empty =>
      apply (List.map_injective_iff.mpr (Equiv.cast (congrArg Site (Code.subst_empty rootImage image))).injective)
      rw [sites_cast (Code.subst_empty rootImage image)]
      simp only [sites, List.map_nil]
  | emit release expression =>
      apply (List.map_injective_iff.mpr (Equiv.cast (congrArg Site (Code.subst_emit release expression rootImage image))).injective)
      rw [sites_cast (Code.subst_emit release expression rootImage image)]
      simp only [sites, List.map_cons, List.map_nil, List.cons.injEq, and_true]
      rw [substSite]
      simp only [Equiv.cast_apply]
      exact cast_mpr _ _ _
  | choice first second =>
      apply (List.map_injective_iff.mpr (Equiv.cast (congrArg Site (Code.subst_choice first second rootImage image))).injective)
      rw [sites_cast (Code.subst_choice first second rootImage image)]
      simp only [sites, List.map_append, List.map_map]
      simp only [Function.comp_def, subst_left, subst_right]
      congr 1
      · simpa only [List.map_map, Function.comp_def] using
          congrArg (List.map Site.left) (subst_sites first rootImage image)
      · simpa only [List.map_map, Function.comp_def] using
          congrArg (List.map Site.right) (subst_sites second rootImage image)
  | gate release child =>
      apply (List.map_injective_iff.mpr (Equiv.cast (congrArg Site (Code.subst_gate release child rootImage image))).injective)
      rw [sites_cast (Code.subst_gate release child rootImage image)]
      simp only [sites, List.map_map]
      simpa only [List.map_map, Function.comp_def, subst_gate] using
        congrArg (List.map Site.gate) (subst_sites child rootImage image)
  | joinCaptured children =>
      apply (List.map_injective_iff.mpr (Equiv.cast (congrArg Site (Code.subst_joinCaptured children rootImage image))).injective)
      rw [sites_cast (Code.subst_joinCaptured children rootImage image)]
      simp only [sites, List.map_flatMap, List.map_map]
      let mapped := children.map (fun child => (child.1, child.2.subst rootImage image))
      let indexMap : Fin children.length → Fin mapped.length := captureIndex rootImage image children
      have indices : (List.finRange children.length).map indexMap = List.finRange mapped.length := by
        exact finRange_cast (List.length_map (f := fun child : Nat × Code =>
          (child.1, child.2.subst rootImage image)) (as := children)).symm
      rw [← indices, List.flatMap_map]
      apply List.flatMap_congr
      intro index _
      have child := subst_sites (children.get index).2 rootImage image
      simp only [Function.comp_def, subst_captured]
      trans (sites ((children.get index).2.subst rootImage image)).map
        (captureImage rootImage image children index)
      · simpa only [List.map_map, Function.comp_def] using
          congrArg (List.map (captureImage rootImage image children index)) child
      · exact captureImage_sites rootImage image children index
termination_by sizeOf code
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | have childBound := List.sizeOf_lt_of_mem (List.get_mem children index)
      have pairBound : sizeOf (children.get index).2 < sizeOf (children.get index) := by
        cases children.get index
        simp
        omega
      have nestedBound : sizeOf children[index.val].2 < sizeOf children :=
        Nat.lt_trans pairBound childBound
      omega

private def uncaptureIndex (rootImage : Expr) (image : Nat → Expr) (children : List (Nat × Code))
    (index : Fin (children.map (fun child => (child.1, child.2.subst rootImage image))).length) :
    Fin children.length :=
  ⟨index.val, by simpa only [List.length_map] using index.isLt⟩

private def uncapture (rootImage : Expr) (image : Nat → Expr) (children : List (Nat × Code))
    (action : (index : Fin children.length) → Site ((children.get index).2.subst rootImage image) →
      Site (children.get index).2)
    (site : Site (.joinCaptured (children.map (fun child => (child.1, child.2.subst rootImage image))))) :
    Site (.joinCaptured children) :=
  match site with
  | .captured index inner =>
      .captured (uncaptureIndex rootImage image children index)
        (action (uncaptureIndex rootImage image children index)
          ((Equiv.cast (congrArg Site (captureCode rootImage image children
            (uncaptureIndex rootImage image children index)))) inner))

private theorem uncapture_captureImage (rootImage : Expr) (image : Nat → Expr)
    (children : List (Nat × Code))
    (action : (index : Fin children.length) → Site ((children.get index).2.subst rootImage image) →
      Site (children.get index).2)
    (index : Fin children.length) (inner : Site ((children.get index).2.subst rootImage image)) :
    uncapture rootImage image children action (captureImage rootImage image children index inner) =
      .captured index (action index inner) := by
  simp only [uncapture, captureImage]
  change Site.captured index (action index
    ((Equiv.cast (congrArg Site (captureCode rootImage image children index)))
      ((Equiv.cast (congrArg Site (captureCode rootImage image children index))).symm inner))) = _
  rw [Equiv.apply_symm_apply]

private def unsubstSite (rootImage : Expr) (image : Nat → Expr) (code : Code) :
    Site (code.subst rootImage image) → Site code :=
  match code with
  | .empty => fun site => by
      have normalized := (Equiv.cast (congrArg Site (Code.subst_empty rootImage image))) site
      cases normalized
  | .emit _ _ => fun _ => .emit
  | .choice first second => fun site =>
      match (Equiv.cast (congrArg Site (Code.subst_choice first second rootImage image))) site with
      | .left inner => .left (unsubstSite rootImage image first inner)
      | .right inner => .right (unsubstSite rootImage image second inner)
  | .gate release child => fun site =>
      match (Equiv.cast (congrArg Site (Code.subst_gate release child rootImage image))) site with
      | .gate inner => .gate (unsubstSite rootImage image child inner)
  | .joinCaptured children => fun site =>
      uncapture rootImage image children
        (fun index inner => unsubstSite rootImage image (children.get index).2 inner)
        ((Equiv.cast (congrArg Site (Code.subst_joinCaptured children rootImage image))) site)
termination_by sizeOf code
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | have childBound := List.sizeOf_lt_of_mem (List.get_mem children index)
      have pairBound : sizeOf (children.get index).2 < sizeOf (children.get index) := by
        cases children.get index
        simp
        omega
      have nestedBound : sizeOf children[index.val].2 < sizeOf children :=
        Nat.lt_trans pairBound childBound
      omega

private theorem unsubst_subst (rootImage : Expr) (image : Nat → Expr) {code : Code}
    (site : Site code) : unsubstSite rootImage image code (substSite rootImage image site) = site := by
  induction site with
  | emit => rw [unsubstSite]
  | left inner ih => rw [unsubstSite]; dsimp only; rw [subst_left]; exact congrArg Site.left ih
  | right inner ih => rw [unsubstSite]; dsimp only; rw [subst_right]; exact congrArg Site.right ih
  | gate inner ih => rw [unsubstSite]; dsimp only; rw [subst_gate]; exact congrArg Site.gate ih
  | captured index inner ih =>
      rw [unsubstSite]
      dsimp only
      rw [subst_captured, uncapture_captureImage]
      exact congrArg (Site.captured index) ih

private def sitePath : {code : Code} → Site code → List Nat
  | _, .emit => []
  | _, .left inner => 0 :: sitePath inner
  | _, .right inner => 1 :: sitePath inner
  | _, .gate inner => 0 :: sitePath inner
  | _, .captured index inner => index.val :: sitePath inner

private theorem sitePath_injective {code : Code} : Function.Injective (@sitePath code) := by
  intro first second same
  induction first with
  | emit => cases second; rfl
  | left inner ih =>
      cases second with
      | left other => exact congrArg Site.left (ih (List.cons.inj same).2)
      | right other => simp only [sitePath, List.cons.injEq, reduceCtorEq, false_and] at same
  | right inner ih =>
      cases second with
      | left other => simp only [sitePath, List.cons.injEq, reduceCtorEq, false_and] at same
      | right other => exact congrArg Site.right (ih (List.cons.inj same).2)
  | gate inner ih =>
      cases second with
      | gate other => exact congrArg Site.gate (ih (List.cons.inj same).2)
  | captured index inner ih =>
      cases second with
      | captured otherIndex other =>
          have indices := Fin.ext (List.cons.inj same).1
          cases indices
          exact congrArg (Site.captured index) (ih (List.cons.inj same).2)

private theorem path_cast {first second : Code} (same : first = second) (site : Site first) :
    sitePath ((Equiv.cast (congrArg Site same)) site) = sitePath site := by
  cases same
  rfl

private theorem path_symm_cast {first second : Code} (same : first = second) (site : Site second) :
    sitePath ((Equiv.cast (congrArg Site same)).symm site) = sitePath site := by
  cases same
  rfl

private theorem subst_path (rootImage : Expr) (image : Nat → Expr) {code : Code}
    (site : Site code) : sitePath (substSite rootImage image site) = sitePath site := by
  induction site with
  | @emit release expression =>
      rw [substSite]
      exact path_symm_cast (Code.subst_emit release expression rootImage image) Site.emit
  | @left first second inner ih =>
      rw [← path_cast (Code.subst_choice first second rootImage image)
        (substSite rootImage image inner.left), subst_left]
      exact congrArg (List.cons 0) ih
  | @right first second inner ih =>
      rw [← path_cast (Code.subst_choice first second rootImage image)
        (substSite rootImage image inner.right), subst_right]
      exact congrArg (List.cons 1) ih
  | @gate release child inner ih =>
      rw [← path_cast (Code.subst_gate release child rootImage image)
        (substSite rootImage image (Site.gate (release := release) inner)), subst_gate]
      exact congrArg (List.cons 0) ih
  | @captured children index inner ih =>
      rw [← path_cast (Code.subst_joinCaptured children rootImage image)
        (substSite rootImage image (Site.captured index inner)), subst_captured]
      simp only [captureImage, sitePath]
      rw [path_symm_cast (captureCode rootImage image children index)]
      exact congrArg (List.cons index.val) ih

/-- Structural source-position transport; its inverse follows the same path and child index. -/
def Site.substEquiv (code : Code) (rootImage : Expr) (image : Nat → Expr) :
    Site code ≃ Site (code.subst rootImage image) where
  toFun := substSite rootImage image
  invFun := unsubstSite rootImage image code
  left_inv := unsubst_subst rootImage image
  right_inv := by
    intro site
    obtain ⟨original, _, same⟩ := List.mem_map.mp
      ((subst_sites code rootImage image).symm ▸ mem_sites site)
    subst site
    rw [unsubst_subst]

/-- Retained capture positions, in traversal order. Full identity remains the Site. -/
def Site.captureIndices : {code : Code} → Site code → List Nat
  | _, .emit => []
  | _, .left inner => inner.captureIndices
  | _, .right inner => inner.captureIndices
  | _, .gate inner => inner.captureIndices
  | _, .captured index inner => index.val :: inner.captureIndices

private theorem captureIndices_cast {first second : Code} (same : first = second) (site : Site first) :
    ((Equiv.cast (congrArg Site same)) site).captureIndices = site.captureIndices := by
  cases same
  rfl

private theorem captureIndices_symm_cast {first second : Code} (same : first = second) (site : Site second) :
    ((Equiv.cast (congrArg Site same)).symm site).captureIndices = site.captureIndices := by
  cases same
  rfl

/-- Typed expression collisions cannot alter any selected captured-list index. -/
theorem Site.captureIndices_substitution {code : Code} (site : Site code)
    (rootImage : Expr) (image : Nat → Expr) :
    (Site.substEquiv code rootImage image site).captureIndices = site.captureIndices := by
  change (substSite rootImage image site).captureIndices = site.captureIndices
  induction site with
  | @emit release expression =>
      rw [substSite]
      exact captureIndices_symm_cast (Code.subst_emit release expression rootImage image) Site.emit
  | @left first second inner ih =>
      rw [← captureIndices_cast (Code.subst_choice first second rootImage image)
        (substSite rootImage image inner.left), subst_left]
      exact ih
  | @right first second inner ih =>
      rw [← captureIndices_cast (Code.subst_choice first second rootImage image)
        (substSite rootImage image inner.right), subst_right]
      exact ih
  | @gate release child inner ih =>
      rw [← captureIndices_cast (Code.subst_gate release child rootImage image)
        (substSite rootImage image (Site.gate (release := release) inner)), subst_gate]
      exact ih
  | @captured children index inner ih =>
      rw [← captureIndices_cast (Code.subst_joinCaptured children rootImage image)
        (substSite rootImage image (Site.captured index inner)), subst_captured]
      simp only [captureImage, Site.captureIndices]
      rw [captureIndices_symm_cast (captureCode rootImage image children index)]
      exact congrArg (List.cons index.val) ih

/-- Substitution preserves the complete source-order position list. -/
theorem sites_substitution (code : Code) (rootImage : Expr) (image : Nat → Expr) :
    (sites code).map (Site.substEquiv code rootImage image) = sites (code.subst rootImage image) :=
  subst_sites code rootImage image

/-- The genuine typed identity preserves the same source token after raw-code transport. -/
theorem Site.substEquiv_id {ctx : Context} {family : Family} {origin : Expr} {code : Code}
    (formed : Formed ctx family origin code) (contextFormed : CtxOK ctx) (site : Site code) :
    (Equiv.cast (congrArg Site formed.subst_id_scoped))
      (Site.substEquiv code (TypedSubst.id contextFormed).data.root.raw
        (TypedSubst.id contextFormed).data.image site) = site := by
  apply sitePath_injective
  rw [path_cast formed.subst_id_scoped]
  exact subst_path _ _ site

/-- Successive genuine typed substitutions use the same token as their composite. -/
theorem Site.substEquiv_comp {source middle target : Context} {family : Family}
    {origin : Expr} {code : Code} (σ : TypedSubst source middle) (τ : TypedSubst middle target)
    (formed : Formed target family origin code) (site : Site code) :
    (Equiv.cast (congrArg Site (formed.subst_comp_scoped σ.data τ.data)))
      (Site.substEquiv (code.subst τ.data.root.raw τ.data.image) σ.data.root.raw σ.data.image
        (Site.substEquiv code τ.data.root.raw τ.data.image site)) =
      Site.substEquiv code (σ.comp τ).data.root.raw (σ.comp τ).data.image site := by
  apply sitePath_injective
  rw [path_cast (formed.subst_comp_scoped σ.data τ.data)]
  change sitePath (substSite _ _ (substSite _ _ site)) = sitePath (substSite _ _ site)
  rw [subst_path, subst_path, subst_path]

private theorem release_cast {first second : Code} (same : first = second) (site : Site first) :
    ((Equiv.cast (congrArg Site same)) site).release = site.release := by
  cases same
  rfl

private theorem release_symm_cast {first second : Code} (same : first = second) (site : Site second) :
    ((Equiv.cast (congrArg Site same)).symm site).release = site.release := by
  cases same
  rfl

private theorem subst_release (rootImage : Expr) (image : Nat → Expr) {code : Code}
    (site : Site code) : (substSite rootImage image site).release = site.release := by
  induction site with
  | @emit release expression =>
      rw [substSite]
      have same := Code.subst_emit release expression rootImage image
      exact release_symm_cast same Site.emit
  | @left first second inner ih =>
      rw [← release_cast (Code.subst_choice first second rootImage image)
        (substSite rootImage image inner.left), subst_left]
      exact ih
  | @right first second inner ih =>
      rw [← release_cast (Code.subst_choice first second rootImage image)
        (substSite rootImage image inner.right), subst_right]
      exact ih
  | @gate release child inner ih =>
      rw [← release_cast (Code.subst_gate release child rootImage image)
        (substSite rootImage image (Site.gate (release := release) inner)), subst_gate]
      exact congrArg (max release) ih
  | @captured children index inner ih =>
      rw [← release_cast (Code.subst_joinCaptured children rootImage image)
        (substSite rootImage image (Site.captured index inner)), subst_captured]
      simp only [captureImage, Site.release]
      rw [release_symm_cast (captureCode rootImage image children index)]
      simpa only [captureIndex, List.get_eq_getElem, List.getElem_map] using
        congrArg (max (children.get index).1) ih

/-- Static birth times are unchanged by full raw-expression substitution. -/
@[simp] theorem Site.release_substitution {code : Code} (site : Site code)
    (rootImage : Expr) (image : Nat → Expr) :
    (Site.substEquiv code rootImage image site).release = site.release :=
  subst_release rootImage image site

/-- Every transported position retains the whole original packet under environment pullback. -/
theorem evalSite_substitution {source target : Context} {family : Family} {origin : Expr} {code : Code}
    {carrier : Type} (σ : TypedSubst source target) (formed : Formed target family origin code)
    (env : BareEnv source carrier) (state : carrier) (site : Site code) :
    evalSite (Formed.subst σ formed) env state
      (Site.substEquiv code σ.data.root.raw σ.data.image site) =
        evalSite formed (σ.pullEnv env) state site := by
  have aligned := compile_substitution σ formed env state
  rw [← erase_occurrences (Formed.subst σ formed), ← erase_occurrences formed] at aligned
  simp only [Bank.map, occurrences, List.map_map, Function.comp_def] at aligned
  rw [← sites_substitution code σ.data.root.raw σ.data.image] at aligned
  simp only [List.map_map, Function.comp_def, Site.release_substitution] at aligned
  exact congrArg Event.value (List.map_inj_left.mp aligned site (mem_sites site))

/-- Transporting position names commutes with the complete whole-packet bank. -/
theorem occurrences_substitution {source target : Context} {family : Family} {origin : Expr} {code : Code}
    {carrier : Type} (σ : TypedSubst source target) (formed : Formed target family origin code)
    (env : BareEnv source carrier) (state : carrier) :
    Bank.map (fun row => (Site.substEquiv code σ.data.root.raw σ.data.image row.1, row.2))
      (occurrences formed (σ.pullEnv env) state) = occurrences (Formed.subst σ formed) env state := by
  unfold Bank.map occurrences
  rw [← sites_substitution code σ.data.root.raw σ.data.image]
  simp only [List.map_map, Function.comp_def]
  apply List.map_inj_left.mpr
  intro site _
  simp only [Site.release_substitution, evalSite_substitution]

/-- The same commutation holds for every ordered released whole-packet prefix. -/
theorem query_occurrences_substitution {source target : Context} {family : Family} {origin : Expr}
    {code : Code} {carrier : Type} (σ : TypedSubst source target)
    (formed : Formed target family origin code) (env : BareEnv source carrier) (state : carrier)
    (endpoint : Nat) :
    (Bank.query (occurrences formed (σ.pullEnv env) state) endpoint).map
      (fun row => (Site.substEquiv code σ.data.root.raw σ.data.image row.1, row.2)) =
        Bank.query (occurrences (Formed.subst σ formed) env state) endpoint := by
  rw [← Bank.query_map, occurrences_substitution]

/-- The optional release clock uses the same explicit position equivalence at each endpoint. -/
def ActiveSite.substEquiv (code : Code) (rootImage : Expr) (image : Nat → Expr) (endpoint : Nat) :
    ActiveSite code endpoint ≃ ActiveSite (code.subst rootImage image) endpoint where
  toFun site := ⟨Site.substEquiv code rootImage image site.val, by
    rw [Site.release_substitution]
    exact site.property⟩
  invFun site := ⟨(Site.substEquiv code rootImage image).symm site.val, by
    have same := Site.release_substitution ((Site.substEquiv code rootImage image).symm site.val)
      rootImage image
    rw [Equiv.apply_symm_apply] at same
    exact same ▸ site.property⟩
  left_inv site := Subtype.ext ((Site.substEquiv code rootImage image).left_inv site.val)
  right_inv site := Subtype.ext ((Site.substEquiv code rootImage image).right_inv site.val)

/-- Clock inclusion and typed position transport retain the identical source row. -/
theorem ActiveSite.substEquiv_include {code : Code} (rootImage : Expr) (image : Nat → Expr)
    {first second : Nat} (later : first ≤ second) (site : ActiveSite code first) :
    ActiveSite.substEquiv code rootImage image second (site.include later) =
      (ActiveSite.substEquiv code rootImage image first site).include later := rfl

end Minerva.Affect.DependentCode.Scheduled

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Site.substEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Site.substEquiv

/-- info: 'Minerva.Affect.DependentCode.Scheduled.sites_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.sites_substitution

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Site.release_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Site.release_substitution

/-- info: 'Minerva.Affect.DependentCode.Scheduled.evalSite_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.evalSite_substitution

/-- info: 'Minerva.Affect.DependentCode.Scheduled.occurrences_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.occurrences_substitution

/-- info: 'Minerva.Affect.DependentCode.Scheduled.query_occurrences_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.query_occurrences_substitution

/-- info: 'Minerva.Affect.DependentCode.Scheduled.ActiveSite.substEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.ActiveSite.substEquiv

/-- info: 'Minerva.Affect.DependentCode.Scheduled.ActiveSite.substEquiv_include' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.ActiveSite.substEquiv_include

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Site.substEquiv_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Site.substEquiv_id

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Site.substEquiv_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Site.substEquiv_comp

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Site.captureIndices' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Site.captureIndices

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Site.captureIndices_substitution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Site.captureIndices_substitution
