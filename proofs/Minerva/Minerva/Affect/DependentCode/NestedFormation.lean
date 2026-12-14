import Minerva.Affect.DependentCode.NestedSource
import Minerva.Affect.DependentCode.CompletedContext
import Minerva.Affect.DependentCode.ScheduledCompiler
import Minerva.Affect.StableAppend.NestedAssignment

/-! Ordered finite interpretation for recursive signed construction.
Every call keeps the whole logical snapshot; its new assignment is formed over
the actual retained element base. Logical answers are not native completions. -/

namespace Minerva.Affect.DependentCode.Nested

open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension
open Minerva.Affect.ScheduleBank
open scoped Classical

variable {ctx : Context} {family : Family} {origin : Expr}

/-- The current whole snapshot, rather than a displayed width, determines the fibre. -/
abbrev Child (annotation : Has ctx origin (.read family.domain)) (snapshot : LawfulPackets ctx) :=
  Family.Child family (cast (domain_interpret family) (snapshot.eval annotation))

def whole (annotation : Has ctx origin (.read family.domain)) (snapshot : LawfulPackets ctx)
    (child : Child annotation snapshot) : Packet family :=
  ⟨cast (domain_interpret family) (snapshot.eval annotation), child⟩

def extend (annotation : Has ctx origin (.read family.domain)) (snapshot : LawfulPackets ctx)
    (child : Child annotation snapshot) : LawfulPackets (ctx ++ [⟨family, origin⟩]) :=
  snapshot.snoc annotation (whole annotation snapshot child) rfl

private def childOf (annotation : Has ctx origin (.read family.domain))
    (snapshot : LawfulPackets ctx) (packet : Packet family)
    (agrees : packet.1 = cast (domain_interpret family) (snapshot.eval annotation)) :
    Child annotation snapshot := cast (congrArg (Family.Child family) agrees) packet.2

private theorem whole_childOf (annotation : Has ctx origin (.read family.domain))
    (snapshot : LawfulPackets ctx) (packet : Packet family)
    (agrees : packet.1 = cast (domain_interpret family) (snapshot.eval annotation)) :
    whole annotation snapshot (childOf annotation snapshot packet agrees) = packet :=
  Sigma.ext agrees.symm (cast_heq _ _)

private theorem whole_injective (annotation : Has ctx origin (.read family.domain))
    (snapshot : LawfulPackets ctx) : Function.Injective (whole annotation snapshot) := by
  intro first second same
  exact eq_of_heq (Sigma.mk.inj same).2

private theorem list_map_injective {A B : Type} (f : A → B) (injective : Function.Injective f) :
    Function.Injective (List.map f) := by
  intro first second same
  induction first generalizing second with
  | nil => cases second with
      | nil => rfl
      | cons _ _ => cases same
  | cons value rest ih =>
      cases second with
      | nil => cases same
      | cons other tail =>
          exact congrArg₂ List.cons (injective (List.cons.inj same).1) (ih (List.cons.inj same).2)

private def refineEvent {source : Scheduled.Code}
    (annotation : Has ctx origin (.read family.domain))
    (producer : Scheduled.Formed ctx family origin source) (snapshot : LawfulPackets ctx)
    (event : {event // event ∈ Scheduled.compile producer snapshot.env ()}) :
    Event (Child annotation snapshot) :=
  ⟨event.val.release, childOf annotation snapshot event.val.value
    (Scheduled.compile_origin producer annotation snapshot.env snapshot.env_laws () event.property)⟩

/-- Refinement retains all actual compiler occurrences and their absolute releases. -/
def producerBank {source : Scheduled.Code} (annotation : Has ctx origin (.read family.domain))
    (producer : Scheduled.Formed ctx family origin source) (snapshot : LawfulPackets ctx) :
    Bank (Child annotation snapshot) :=
  (Scheduled.compile producer snapshot.env ()).attach.map (refineEvent annotation producer snapshot)

theorem producerBank_whole {source : Scheduled.Code}
    (annotation : Has ctx origin (.read family.domain))
    (producer : Scheduled.Formed ctx family origin source) (snapshot : LawfulPackets ctx) :
    Bank.map (whole annotation snapshot) (producerBank annotation producer snapshot) =
      Scheduled.compile producer snapshot.env () := by
  unfold producerBank Bank.map
  rw [List.map_map]
  have same : (fun event : {event // event ∈ Scheduled.compile producer snapshot.env ()} =>
      (⟨(refineEvent annotation producer snapshot event).release,
        whole annotation snapshot (refineEvent annotation producer snapshot event).value⟩ :
          Event (Packet family))) = (fun event => event.val) := by
    funext event
    change (⟨event.val.release, _⟩ : Event (Packet family)) = event.val
    exact congrArg (Event.mk event.val.release) (whole_childOf annotation snapshot event.val.value
      (Scheduled.compile_origin producer annotation snapshot.env snapshot.env_laws () event.property))
  exact (congrArg (fun f => (Scheduled.compile producer snapshot.env ()).attach.map f) same).trans
    ((List.attach_map_val (l := Scheduled.compile producer snapshot.env ()) (f := id)).trans
      (List.map_id _))

/-- Direct answers use the existing source denotation, independently of its compiler bank. -/
def queryChildren {source : Scheduled.Code} (annotation : Has ctx origin (.read family.domain))
    (producer : Scheduled.Formed ctx family origin source) (snapshot : LawfulPackets ctx)
    (endpoint : Nat) : List (Child annotation snapshot) :=
  (Scheduled.queryDen producer snapshot.env () endpoint).attach.map fun value =>
    childOf annotation snapshot value.val
      (Scheduled.queryDen_origin producer annotation snapshot.env snapshot.env_laws () endpoint value.property)

theorem queryChildren_whole {source : Scheduled.Code}
    (annotation : Has ctx origin (.read family.domain))
    (producer : Scheduled.Formed ctx family origin source) (snapshot : LawfulPackets ctx)
    (endpoint : Nat) :
    (queryChildren annotation producer snapshot endpoint).map (whole annotation snapshot) =
      Scheduled.queryDen producer snapshot.env () endpoint := by
  unfold queryChildren
  rw [List.map_map]
  have same : (fun value : {value // value ∈ Scheduled.queryDen producer snapshot.env () endpoint} =>
      whole annotation snapshot (childOf annotation snapshot value.val
        (Scheduled.queryDen_origin producer annotation snapshot.env snapshot.env_laws () endpoint
          value.property))) = (fun value => value.val) := by
    funext value
    exact whole_childOf annotation snapshot value.val _
  exact (congrArg (fun f => (Scheduled.queryDen producer snapshot.env () endpoint).attach.map f)
    same).trans ((List.attach_map_val (l := Scheduled.queryDen producer snapshot.env () endpoint)
      (f := id)).trans (List.map_id _))

theorem producerBank_query {source : Scheduled.Code}
    (annotation : Has ctx origin (.read family.domain))
    (producer : Scheduled.Formed ctx family origin source) (snapshot : LawfulPackets ctx)
    (endpoint : Nat) :
    (producerBank annotation producer snapshot).query endpoint =
      queryChildren annotation producer snapshot endpoint := by
  have same := congrArg (fun bank : Bank (Packet family) => bank.query endpoint)
    (producerBank_whole annotation producer snapshot)
  rw [Bank.query_map, Scheduled.compile_correct] at same
  exact list_map_injective (whole annotation snapshot) (whole_injective annotation snapshot)
    (same.trans (queryChildren_whole annotation producer snapshot endpoint).symm)

/-- Done keeps the complete snapshot; each call appends the selected whole logical packet. -/
def queryDen : {ctx : Context} → {code : Code} → (formed : Formed ctx code) →
    LawfulPackets ctx → Nat → List (LawfulPackets (code.finalContext ctx))
  | _, _, .done, snapshot, _ => [snapshot]
  | _, _, @Formed.call current calledFamily calledOrigin source continuation annotation producer body,
      snapshot, endpoint =>
      (queryChildren annotation producer snapshot endpoint).flatMap fun child =>
        queryDen (ctx := current ++ [⟨calledFamily, calledOrigin⟩]) (code := continuation)
          body (extend annotation snapshot child) endpoint

/-- Flattening uses maximum release times and retains order and repeated occurrences. -/
def compile : {ctx : Context} → {code : Code} → (formed : Formed ctx code) →
    LawfulPackets ctx → Bank (LawfulPackets (code.finalContext ctx))
  | _, _, .done, snapshot => [⟨0, snapshot⟩]
  | _, _, @Formed.call current calledFamily calledOrigin source continuation annotation producer body,
      snapshot =>
      Bank.flatten (Bank.map (fun child => compile
          (ctx := current ++ [⟨calledFamily, calledOrigin⟩]) (code := continuation)
          body (extend annotation snapshot child))
        (producerBank annotation producer snapshot))

/-- Equality of complete endpoint lists precedes any finite-set observation. -/
theorem compile_correct {ctx : Context} {code : Code} (formed : Formed ctx code) :
    ∀ (snapshot : LawfulPackets ctx) (endpoint : Nat),
      (compile formed snapshot).query endpoint = queryDen formed snapshot endpoint := by
  induction formed with
  | done =>
      intro snapshot endpoint
      simp only [compile, queryDen, Bank.query_cons, Nat.zero_le, if_pos, Bank.query_nil]
  | call annotation producer body ih =>
      intro snapshot endpoint
      rw [compile, Bank.query_flatten, Bank.query_map, List.flatMap_map,
        producerBank_query]
      change _ = (queryChildren annotation producer snapshot endpoint).flatMap _
      congr 1
      funext child
      exact ih (extend annotation snapshot child) endpoint

@[simp] theorem extend_root (annotation : Has ctx origin (.read family.domain))
    (snapshot : LawfulPackets ctx) (child : Child annotation snapshot) :
    (extend annotation snapshot child).root = snapshot.root := rfl

/-- Each earlier lookup retains its entire packet, independent of this child. -/
theorem extend_lookup_old (annotation : Has ctx origin (.read family.domain))
    (snapshot : LawfulPackets ctx) (child : Child annotation snapshot)
    {oldFamily : Family} {level : Nat} {oldOrigin : Expr}
    (found : ctx[level]? = some ⟨oldFamily, oldOrigin⟩) :
    (extend annotation snapshot child).lookup oldFamily level oldOrigin
      (Context.inclusion_append ctx [⟨family, origin⟩] level ⟨oldFamily, oldOrigin⟩ found) =
        snapshot.lookup oldFamily level oldOrigin found :=
  snapshot.lookup_snoc_old annotation (whole annotation snapshot child) rfl found

theorem extend_lookup_fresh (annotation : Has ctx origin (.read family.domain))
    (snapshot : LawfulPackets ctx) (child : Child annotation snapshot)
    (found : (ctx ++ [⟨family, origin⟩])[ctx.length]? = some ⟨family, origin⟩) :
    (extend annotation snapshot child).lookup family ctx.length origin found =
      whole annotation snapshot child :=
  snapshot.lookup_snoc_fresh annotation (whole annotation snapshot child) rfl found

section Signed

variable {C : Type} [Category C] {A : C ⥤ Type}

abbrev snapshotValues (context : Context) (outer : Formation.Tail A) :
    (totalFunctor outer.context).Elements ⥤ Type :=
  CategoryOfElements.π (totalFunctor outer.context) ⋙
    Minerva.Affect.StableAppend.NestedAssignment.history (D := LawfulPackets context)

def snapshotFamily (context : Context) (outer : Formation.Tail A) :
    PositiveValueFamily outer.negative (snapshotValues context outer) :=
  PositiveValueFamily.constant outer.negative
    (Minerva.Affect.StableAppend.NestedAssignment.history (D := LawfulPackets context))

open Minerva.Affect.StableAppend in
private def insertSnapshot (outer : Formation.Tail A) (snapshot : LawfulPackets ctx) :
    totalFunctor outer.context ⟶ NestedAssignment.retainedContext (D := LawfulPackets ctx) outer where
  app _ := ↾fun parent => ⟨parent.1, ⟨parent.2, snapshot⟩⟩
  naturality _ _ _ := rfl

open Minerva.Affect.StableAppend in
/-- Entry creates the new live assignment on the retained whole-snapshot base. -/
noncomputable def enter {source : Scheduled.Code}
    (annotation : Has ctx origin (.read family.domain))
    (producer : Scheduled.Formed ctx family origin source) (outer : Formation.Tail A)
    (snapshot : LawfulPackets ctx) :
    (totalFunctor outer.context).Elements ⥤
      (totalFunctor (NestedAssignment.localTail (Child annotation) outer).context).Elements :=
  CategoryOfElements.map (insertSnapshot outer snapshot) ⋙
    NestedAssignment.localPoint (Child annotation) outer (producerBank annotation producer)

open Minerva.Affect.StableAppend in
/-- Drop only the newly live boundary and its independent retained-snapshot coordinate. -/
def previous (annotation : Has ctx origin (.read family.domain)) (outer : Formation.Tail A) :
    (totalFunctor (NestedAssignment.localTail (Child annotation) outer).context).Elements ⥤
      (totalFunctor outer.context).Elements :=
  CategoryOfElements.π (totalFunctor (NestedAssignment.localTail (Child annotation) outer).context) ⋙
    CategoryOfElements.map (totalNatTrans
      (Formation.Substitution.fst outer
        (.constant (NestedAssignment.history (D := LawfulPackets ctx)))).interpret.map)

/-- The recursive call consumes literally the earlier profile and dictionary, on arrows too. -/
theorem enter_previous {source : Scheduled.Code}
    (annotation : Has ctx origin (.read family.domain))
    (producer : Scheduled.Formed ctx family origin source) (outer : Formation.Tail A)
    (snapshot : LawfulPackets ctx) :
    enter annotation producer outer snapshot ⋙ previous annotation outer =
      𝟭 (totalFunctor outer.context).Elements := rfl

private theorem extend_transport (annotation : Has ctx origin (.read family.domain))
    {first second : LawfulPackets ctx} (same : first = second) (child : Child annotation first) :
    extend annotation second (cast (congrArg (Child annotation) same) child) =
      extend annotation first child := by
  cases same
  rfl

open Minerva.Affect.StableAppend in
private def appendSnapshot (annotation : Has ctx origin (.read family.domain))
    (outer : Formation.Tail A) :
    reindex (NestedAssignment.historyMap (D := LawfulPackets ctx) outer)
        (NestedAssignment.valueDiagram (Child annotation)) ⟶
      CategoryOfElements.π (NestedAssignment.retainedContext (D := LawfulPackets ctx) outer) ⋙
        NestedAssignment.history (D := LawfulPackets (ctx ++ [⟨family, origin⟩])) where
  app x := ↾fun child => extend annotation x.2.2.2 child
  naturality x y f := by
    ext child
    exact extend_transport annotation
      ((CategoryOfElements.map (NestedAssignment.historyMap (D := LawfulPackets ctx) outer)).map f).property child

open Minerva.Affect.StableAppend in
private abbrev appendAtCall (annotation : Has ctx origin (.read family.domain))
    (outer : Formation.Tail A) :=
  Functor.whiskerLeft
    (CategoryOfElements.π (totalFunctor (NestedAssignment.localTail (Child annotation) outer).context))
    (appendSnapshot annotation outer)

private theorem extend_future {context result : Context} (outer : Formation.Tail A)
    (h : PositiveValueMap (snapshotFamily context outer) (snapshotFamily result outer).free.toValue)
    {x y : (totalFunctor outer.context).Elements} (f : x ⟶ y)
    (R : Behavior (snapshotValues context outer) x) :
    (h.extend.map.f.app x R).app f =
      (R.app f).biUnion (fun snapshot => (h.map.app y snapshot).app (𝟙 y)) := by
  have action := Algebra.homEquiv_symm_apply (snapshotValues context outer)
    (monad.free.obj (snapshotValues result outer)) h.map
  change (((Algebra.homEquiv _ _).symm h.map).f.app x R).app f = _
  rw [action]
  change ((R.app f).image (fun snapshot => h.map.app y snapshot)).biUnion
    (fun profile : Behavior (snapshotValues result outer) y => profile.app (𝟙 y)) = _
  apply Finset.ext
  intro value
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨_, ⟨snapshot, member, rfl⟩, answer⟩
    exact ⟨snapshot, member, answer⟩
  · rintro ⟨snapshot, member, answer⟩
    exact ⟨h.map.app y snapshot, ⟨snapshot, member, rfl⟩, answer⟩

open Minerva.Affect.StableAppend in
private theorem entered_inner {source : Scheduled.Code}
    (annotation : Has ctx origin (.read family.domain))
    (producer : Scheduled.Formed ctx family origin source) (clock : C ⥤ Nat)
    (outer : Formation.Tail A) (snapshot : LawfulPackets ctx)
    {x y : (totalFunctor outer.context).Elements} (f : x ⟶ y) :
    ((NestedAssignment.localInner clock (Child annotation) outer).app
        ((enter annotation producer outer snapshot).obj x) PUnit.unit).app
      ((enter annotation producer outer snapshot).map f) =
        ((producerBank annotation producer snapshot).query (clock.obj y.1)).toFinset :=
  NestedAssignment.localEvaluate_app clock (Child annotation) outer (producerBank annotation producer)
    ((CategoryOfElements.map (insertSnapshot outer snapshot)).map f)

open Minerva.Affect.StableAppend in
/-- Actual inner extension, whole-packet append, recursive free map, then concrete entry pullback. -/
noncomputable def callProfile {source : Scheduled.Code} {continuation : Code}
    (annotation : Has ctx origin (.read family.domain))
    (producer : Scheduled.Formed ctx family origin source)
    (_body : Formed (ctx ++ [⟨family, origin⟩]) continuation)
    (clock : C ⥤ Nat) (outer : Formation.Tail A)
    (suffix : PositiveValueMap
      (snapshotFamily (ctx ++ [⟨family, origin⟩]) (NestedAssignment.localTail (Child annotation) outer))
      (snapshotFamily (continuation.finalContext (ctx ++ [⟨family, origin⟩]))
        (NestedAssignment.localTail (Child annotation) outer)).free.toValue)
    (x : (totalFunctor outer.context).Elements) (snapshot : LawfulPackets ctx) :
    Behavior (snapshotValues (continuation.finalContext (ctx ++ [⟨family, origin⟩])) outer) x :=
  (suffix.extend.map.f.app ((enter annotation producer outer snapshot).obj x)
    (((NestedAssignment.localInner clock (Child annotation) outer).app
      ((enter annotation producer outer snapshot).obj x) PUnit.unit).map
        (appendAtCall annotation outer))).precompose (enter annotation producer outer snapshot)

open Minerva.Affect.StableAppend in
private theorem callProfile_future {currentContext : Context} {calledFamily : Family}
    {calledOrigin : Expr} {source : Scheduled.Code} {continuation : Code}
    (annotation : Has currentContext calledOrigin (.read calledFamily.domain))
    (producer : Scheduled.Formed currentContext calledFamily calledOrigin source)
    (body : Formed (currentContext ++ [FieldDecl.mk calledFamily calledOrigin]) continuation)
    (clock : C ⥤ Nat) (outer : Formation.Tail A)
    (suffix : PositiveValueMap
      (snapshotFamily (currentContext ++ [FieldDecl.mk calledFamily calledOrigin])
        (NestedAssignment.localTail (Child (family := calledFamily) annotation) outer))
      (snapshotFamily (continuation.finalContext (currentContext ++ [FieldDecl.mk calledFamily calledOrigin]))
        (NestedAssignment.localTail (Child (family := calledFamily) annotation) outer)).free.toValue)
    (correct : ∀ {x y :
        (totalFunctor (NestedAssignment.localTail (Child (family := calledFamily) annotation) outer).context).Elements}
      (f : x ⟶ y)
      (snapshot : LawfulPackets (currentContext ++ [FieldDecl.mk calledFamily calledOrigin])),
      (suffix.map.app x snapshot).app f =
        (queryDen body snapshot (clock.obj y.1.1)).toFinset)
    {x y : (totalFunctor outer.context).Elements} (f : x ⟶ y)
    (snapshot : LawfulPackets currentContext) :
    (callProfile (family := calledFamily) annotation producer body clock outer suffix x snapshot).app f =
      (queryDen (Formed.call (family := calledFamily) annotation producer body) snapshot
        (clock.obj y.1)).toFinset := by
  unfold callProfile
  change (suffix.extend.map.f.app _ _).app ((enter annotation producer outer snapshot).map f) = _
  rw [extend_future]
  change ((((NestedAssignment.localInner clock (Child (family := calledFamily) annotation) outer).app
      ((enter annotation producer outer snapshot).obj x) PUnit.unit).app
      ((enter annotation producer outer snapshot).map f)).image
        ((appendAtCall annotation outer).app ((enter annotation producer outer snapshot).obj y))).biUnion
      (fun next => (suffix.map.app _ next).app (𝟙 _)) = _
  rw [entered_inner, producerBank_query]
  change _ = ((queryChildren annotation producer snapshot (clock.obj y.1)).flatMap
    (fun child => queryDen body (extend annotation snapshot child) (clock.obj y.1))).toFinset
  apply Finset.ext
  intro result
  constructor
  · intro member
    obtain ⟨_, chosen, answer⟩ := Finset.mem_biUnion.mp member
    obtain ⟨child, member, rfl⟩ := Finset.mem_image.mp chosen
    rw [correct] at answer
    exact List.mem_toFinset.mpr (List.mem_flatMap.mpr
      ⟨child, List.mem_toFinset.mp member, List.mem_toFinset.mp answer⟩)
  · intro member
    obtain ⟨child, member, answer⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp member)
    refine Finset.mem_biUnion.mpr ⟨extend annotation snapshot child,
      Finset.mem_image.mpr ⟨child, List.mem_toFinset.mpr member, rfl⟩, ?_⟩
    rw [correct]
    exact List.mem_toFinset.mpr answer

private noncomputable def construct {ctx : Context} {code : Code} (formed : Formed ctx code) :
    ∀ {C : Type} [Category C] (clock : C ⥤ Nat) {A : C ⥤ Type} (outer : Formation.Tail A),
      {h : PositiveValueMap (snapshotFamily ctx outer)
          (snapshotFamily (code.finalContext ctx) outer).free.toValue //
        ∀ {x y : (totalFunctor outer.context).Elements} (f : x ⟶ y) (snapshot : LawfulPackets ctx),
          (h.map.app x snapshot).app f = (queryDen formed snapshot (clock.obj y.1)).toFinset} := by
  induction formed with
  | done =>
      intro C category clock A outer
      exact ⟨(snapshotFamily _ outer).freeUnit, fun {_ _} _ _ => rfl⟩
  | @call current calledFamily calledOrigin source continuation annotation producer body ih =>
      intro C category clock A outer
      let next := ih
        (CategoryOfElements.π
          (Minerva.Affect.StableAppend.NestedAssignment.retainedContext
            (D := LawfulPackets current) outer) ⋙ clock)
        (Minerva.Affect.StableAppend.NestedAssignment.localTail
          (Child (family := calledFamily) annotation) outer)
      let resultContext : Context :=
        continuation.finalContext (current ++ [FieldDecl.mk calledFamily calledOrigin])
      let resultFamily : PositiveValueFamily outer.negative (snapshotValues resultContext outer) :=
        snapshotFamily resultContext outer
      let profile (x : (totalFunctor outer.context).Elements) (snapshot : LawfulPackets current) :
          Behavior (snapshotValues resultContext outer) x :=
        callProfile (family := calledFamily) annotation producer body clock outer next.val x snapshot
      have future : ∀ {x y : (totalFunctor outer.context).Elements} (f : x ⟶ y)
          (snapshot : LawfulPackets current),
          (profile x snapshot).app f =
            (queryDen (Formed.call annotation producer body) snapshot (clock.obj y.1)).toFinset :=
        fun {_ _} f snapshot =>
          callProfile_future annotation producer body clock outer next.val next.property f snapshot
      refine ⟨{ map := { app x := ↾fun snapshot => profile x snapshot
                         naturality := ?_ }
                preserves := ?_ }, ?_⟩
      · intro x y f
        ext snapshot
        apply Behavior.ext
        intro z g
        change (profile y snapshot).app g = (profile x snapshot).app (f ≫ g)
        rw [future, future]
      · ext x snapshot
        let lower := CategoryOfElements.map (smallerTail outer.context outer.negative)
        let upper := CategoryOfElements.map (largerTail outer.context)
        have same :
            ((profile (lower.obj x) snapshot).precompose lower).map resultFamily.transport =
              (profile (upper.obj x) snapshot).precompose upper := by
          apply Behavior.ext
          intro y f
          change ((profile (lower.obj x) snapshot).app (lower.map f)).image id =
            (profile (upper.obj x) snapshot).app (upper.map f)
          rw [future, future]
          exact Finset.image_id
        change (((profile (lower.obj x) snapshot).precompose lower).map
            resultFamily.transport).extendContext (largerTail outer.context) =
          profile (upper.obj x) snapshot
        rw [same, Behavior.extendContext_precompose]
      · exact future

/-- Constructors supply every recursive compatibility proof; admission accepts none as input. -/
noncomputable def signed {ctx : Context} {code : Code} (formed : Formed ctx code)
    (clock : C ⥤ Nat) (outer : Formation.Tail A) :
    PositiveValueMap (snapshotFamily ctx outer) (snapshotFamily (code.finalContext ctx) outer).free.toValue :=
  (construct formed clock outer).val

theorem signed_future {ctx : Context} {code : Code} (formed : Formed ctx code)
    (clock : C ⥤ Nat) (outer : Formation.Tail A)
    {x y : (totalFunctor outer.context).Elements} (f : x ⟶ y) (snapshot : LawfulPackets ctx) :
    ((signed formed clock outer).map.app x snapshot).app f =
      (queryDen formed snapshot (clock.obj y.1)).toFinset :=
  (construct formed clock outer).property f snapshot

open Minerva.Affect.StableAppend in
/-- The suffix is the recursively constructed map on the new live base with its inherited clock. -/
theorem signed_call {source : Scheduled.Code} {continuation : Code}
    (annotation : Has ctx origin (.read family.domain))
    (producer : Scheduled.Formed ctx family origin source)
    (body : Formed (ctx ++ [⟨family, origin⟩]) continuation)
    (clock : C ⥤ Nat) (outer : Formation.Tail A)
    (x : (totalFunctor outer.context).Elements) (snapshot : LawfulPackets ctx) :
    (signed (.call annotation producer body) clock outer).map.app x snapshot =
      callProfile annotation producer body clock outer
        (signed body
          (CategoryOfElements.π (NestedAssignment.retainedContext (D := LawfulPackets ctx) outer) ⋙ clock)
          (NestedAssignment.localTail (Child annotation) outer)) x snapshot := rfl

noncomputable def free {ctx : Context} {code : Code} (formed : Formed ctx code)
    (clock : C ⥤ Nat) (outer : Formation.Tail A) :
    PositiveMap (snapshotFamily ctx outer).free (snapshotFamily (code.finalContext ctx) outer).free :=
  (signed formed clock outer).extend

theorem free_pure {ctx : Context} {code : Code} (formed : Formed ctx code)
    (clock : C ⥤ Nat) (outer : Formation.Tail A)
    (x : (totalFunctor outer.context).Elements) (snapshot : LawfulPackets ctx) :
    (free formed clock outer).map.f.app x (Behavior.pure snapshot) =
      (signed formed clock outer).map.app x snapshot :=
  (signed formed clock outer).extend_pure x snapshot

/-- The complete remaining call spine preserves any chosen boundary at its actual current prefix. -/
theorem preserves_extension {ctx : Context} {code : Code} (formed : Formed ctx code)
    (clock : C ⥤ Nat) (outer : Formation.Tail A)
    (boundary : Body (monad.free.obj (snapshotValues ctx outer))) :
    DependentExtension.extend (snapshotFamily ctx outer).free boundary ≫ (free formed clock outer).map.f =
      DependentExtension.extend (snapshotFamily (code.finalContext ctx) outer).free
        (mapBody (free formed clock outer).map boundary) :=
  AlgebraicSection.extend_map_of_algebraic (free formed clock outer) boundary

/-- Signed support is the observation of the independently proved complete occurrence list. -/
theorem signed_occurrences {ctx : Context} {code : Code} (formed : Formed ctx code)
    (clock : C ⥤ Nat) (outer : Formation.Tail A)
    {x y : (totalFunctor outer.context).Elements} (f : x ⟶ y) (snapshot : LawfulPackets ctx) :
    ((signed formed clock outer).map.app x snapshot).app f =
      ((compile formed snapshot).query (clock.obj y.1)).toFinset := by
  rw [signed_future, compile_correct]

end Signed

end Minerva.Affect.DependentCode.Nested

/-- info: 'Minerva.Affect.DependentCode.Nested.Child' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Child

/-- info: 'Minerva.Affect.DependentCode.Nested.whole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.whole

/-- info: 'Minerva.Affect.DependentCode.Nested.extend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.extend

/-- info: 'Minerva.Affect.DependentCode.Nested.producerBank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.producerBank

/-- info: 'Minerva.Affect.DependentCode.Nested.producerBank_whole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.producerBank_whole

/-- info: 'Minerva.Affect.DependentCode.Nested.queryChildren' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.queryChildren

/-- info: 'Minerva.Affect.DependentCode.Nested.queryChildren_whole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.queryChildren_whole

/-- info: 'Minerva.Affect.DependentCode.Nested.producerBank_query' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.producerBank_query

/-- info: 'Minerva.Affect.DependentCode.Nested.queryDen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.queryDen

/-- info: 'Minerva.Affect.DependentCode.Nested.compile' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.compile

/-- info: 'Minerva.Affect.DependentCode.Nested.compile_correct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.compile_correct

/-- info: 'Minerva.Affect.DependentCode.Nested.extend_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.extend_root

/-- info: 'Minerva.Affect.DependentCode.Nested.extend_lookup_old' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.extend_lookup_old

/-- info: 'Minerva.Affect.DependentCode.Nested.extend_lookup_fresh' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.extend_lookup_fresh

/-- info: 'Minerva.Affect.DependentCode.Nested.snapshotValues' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.snapshotValues

/-- info: 'Minerva.Affect.DependentCode.Nested.snapshotFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.snapshotFamily

/-- info: 'Minerva.Affect.DependentCode.Nested.enter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.enter

/-- info: 'Minerva.Affect.DependentCode.Nested.previous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.previous

/-- info: 'Minerva.Affect.DependentCode.Nested.enter_previous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.enter_previous

/-- info: 'Minerva.Affect.DependentCode.Nested.callProfile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.callProfile

/-- info: 'Minerva.Affect.DependentCode.Nested.signed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.signed

/-- info: 'Minerva.Affect.DependentCode.Nested.signed_future' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.signed_future

/-- info: 'Minerva.Affect.DependentCode.Nested.signed_call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.signed_call

/-- info: 'Minerva.Affect.DependentCode.Nested.free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.free

/-- info: 'Minerva.Affect.DependentCode.Nested.free_pure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.free_pure

/-- info: 'Minerva.Affect.DependentCode.Nested.preserves_extension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.preserves_extension

/-- info: 'Minerva.Affect.DependentCode.Nested.signed_occurrences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.signed_occurrences
