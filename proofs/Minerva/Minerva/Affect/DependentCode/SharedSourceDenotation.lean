import Minerva.Affect.DependentCode.SharedSourceFormation

/-! Actual site histories select immutable plans before evaluating dependent tails. -/

namespace Minerva.Affect.DependentCode.SharedSource

open Nested

set_option backward.isDefEq.respectTransparency false

variable {width : Nat}

def siteWord : {code : Scheduled.Code} → Scheduled.Site code → List SiteTag
  | _, .emit => [.emit]
  | _, .left inner => .left :: siteWord inner
  | _, .right inner => .right :: siteWord inner
  | _, .gate inner => .gate :: siteWord inner
  | _, .captured index inner => .capture index.val :: siteWord inner

private theorem mapped_child {terms : List Term} (children : List (Nat × Shape terms.length))
    (index : Fin (children.map fun child => (child.1, child.2.code terms)).length) :
    ((children.map fun child => (child.1, child.2.code terms)).get index).2 =
      (children.get ⟨index.val, by simpa using index.isLt⟩).2.code terms := by
  simp [List.get_eq_getElem]

private theorem siteWord_cast {first second : Scheduled.Code} (same : first = second)
    (site : Scheduled.Site first) :
    siteWord (cast (congrArg Scheduled.Site same) site) = siteWord site := by
  cases same
  rfl

theorem Shape.parse_siteWord {terms : List Term} (shape : Shape terms.length)
    (site : Scheduled.Site (shape.code terms)) : (shape.parse (siteWord site)).isSome := by
  cases shape with
  | empty =>
      have same : Shape.code terms .empty = .empty := by rw [Shape.code]
      have absent := cast (congrArg Scheduled.Site same) site
      cases absent
  | emit release slot =>
      have same : Shape.code terms (.emit release slot) =
          .emit release (terms.get slot).expression := by rw [Shape.code]
      let actual := cast (congrArg Scheduled.Site same) site
      rw [← siteWord_cast same site]
      change ((Shape.emit release slot).parse (siteWord actual)).isSome
      cases actual
      simp [siteWord, Shape.parse]
  | choice first second =>
      have same : Shape.code terms (.choice first second) =
          .choice (first.code terms) (second.code terms) := by rw [Shape.code]
      let actual := cast (congrArg Scheduled.Site same) site
      rw [← siteWord_cast same site]
      change ((first.choice second).parse (siteWord actual)).isSome
      cases actual with
      | left inner => simpa [siteWord, Shape.parse] using first.parse_siteWord inner
      | right inner => simpa [siteWord, Shape.parse] using second.parse_siteWord inner
  | gate release child =>
      have same : Shape.code terms (.gate release child) =
          .gate release (child.code terms) := by rw [Shape.code]
      let actual := cast (congrArg Scheduled.Site same) site
      rw [← siteWord_cast same site]
      change ((Shape.gate release child).parse (siteWord actual)).isSome
      cases actual with
      | gate inner => simpa [siteWord, Shape.parse] using child.parse_siteWord inner
  | captured children =>
      have same : Shape.code terms (.captured children) =
          .joinCaptured (children.map fun child => (child.1, child.2.code terms)) := by rw [Shape.code]
      let actual := cast (congrArg Scheduled.Site same) site
      rw [← siteWord_cast same site]
      change ((Shape.captured children).parse (siteWord actual)).isSome
      cases actual with
      | captured index inner =>
          let original : Fin children.length := ⟨index.val, by simpa using index.isLt⟩
          let retained := cast (congrArg Scheduled.Site (mapped_child children index)) inner
          have ih := (children.get original).2.parse_siteWord retained
          have word : siteWord retained = siteWord inner := siteWord_cast (mapped_child children index) inner
          have lookup : children[index.val]? = some (children.get original) := by
            simp [original]
          simpa only [siteWord, Shape.parse, lookup, word] using ih
termination_by sizeOf shape
decreasing_by
  all_goals subst shape
  all_goals simp_wf
  all_goals first
    | omega
    | have outer := List.sizeOf_lt_of_mem (List.get_mem children original)
      have inner : sizeOf (children.get original).2 < sizeOf (children.get original) := by
        cases children.get original
        simp
      simp only [List.get_eq_getElem, original] at outer inner
      omega

def Shape.slot {terms : List Term} (shape : Shape terms.length)
    (site : Scheduled.Site (shape.code terms)) : Fin terms.length :=
  (shape.parse (siteWord site)).get (shape.parse_siteWord site)

theorem Shape.parse_slot {terms : List Term} (shape : Shape terms.length)
    (site : Scheduled.Site (shape.code terms)) :
    shape.parse (siteWord site) = some (shape.slot site) := by
  simp [Shape.slot]

structure Cursor (source : Source) (index : Nat) where
  plan : Nat
  position : source.planAt index plan
  history : List SiteKey
  length : history.length = index

def Cursor.initial (source : Source) (valid : source.Valid) : Cursor source 0 :=
  ⟨source.rootPlan, valid.root, [], rfl⟩

structure Closure (source : Source) (index : Nat) where
  cursor : Cursor source index
  snapshot : LawfulPackets (source.contextAt index)

def Source.planRecord (source : Source) (index plan : Nat)
    (located : source.planAt index plan) : Plan :=
  (source.plans[plan]?).get (by obtain ⟨entry, lookup, _⟩ := located; simp [lookup])

theorem Source.planRecord_lookup (source : Source) (index plan : Nat)
    (located : source.planAt index plan) :
    source.plans[plan]? = some (source.planRecord index plan located) := by
  simp [Source.planRecord]

theorem Source.planRecord_level (source : Source) (index plan : Nat)
    (located : source.planAt index plan) : (source.planRecord index plan located).level = index := by
  obtain ⟨entry, lookup, level⟩ := located
  simpa [Source.planRecord, lookup] using level

private theorem member_of_lookup {α : Type} (items : List α) (index : Nat) (entry : α)
    (lookup : items[index]? = some entry) : entry ∈ items := by
  induction items generalizing index with
  | nil => simp at lookup
  | cons first rest ih =>
      cases index with
      | zero => simp at lookup; subst entry; exact List.mem_cons_self
      | succ index => exact List.mem_cons_of_mem _ (ih index (by simpa using lookup))

theorem Source.planRecord_valid (source : Source) (valid : source.Valid)
    (index plan : Nat) (located : source.planAt index plan) :
    (source.planRecord index plan located).Valid source :=
  valid.plans _ (member_of_lookup _ _ _ (source.planRecord_lookup index plan located))

private theorem find_member {α : Type} (predicate : α → Bool) (items : List α) (entry : α)
    (found : items.find? predicate = some entry) : entry ∈ items := by
  induction items with
  | nil => simp at found
  | cons first rest ih =>
      by_cases selected : predicate first = true
      · simp [List.find?, selected] at found
        subst entry
        exact List.mem_cons_self
      · simp [List.find?, selected] at found
        exact List.mem_cons_of_mem _ (ih found)

theorem Route.eval_target {source : Source} (route : Route) (valid : route.Valid source)
    (history : List SiteKey) : source.planAt (route.ownerCall + 1) (route.eval history) := by
  obtain ⟨_, target⟩ := valid
  cases kind : route.kind with
  | closed next => simpa [Route.Valid, kind, Route.eval] using target
  | select prior cases otherwise =>
      simp only [kind] at target
      rcases target with ⟨_, _, fallback, casesValid⟩
      simp only [Route.eval, kind]
      cases chosen : history[prior]? with
      | none => exact fallback
      | some key =>
          cases found : cases.find? (fun arm => decide (arm.key = key)) with
          | none => simpa only [found] using fallback
          | some arm => simpa only [found] using (casesValid arm (find_member _ _ _ found)).2

private def fallbackLevel : Level := ⟨.ordinalRoot, [], [.empty], [], 0⟩

def Source.levelRecord (source : Source) (index : Nat) : Level :=
  (source.levels[index]?).getD fallbackLevel

theorem Source.levelRecord_lookup (source : Source) (index : Nat)
    (bound : index < source.levels.length) :
    source.levels[index]? = some (source.levelRecord index) := by
  simp [Source.levelRecord, bound]

def Source.codeFrom (source : Source) : Nat → Nat → Nested.Code
  | 0, _ => .done
  | fuel + 1, index =>
      let level := source.levelRecord index
      .call level.declaration.family level.declaration.origin level.baseCode
        (source.codeFrom fuel (index + 1))

noncomputable def Source.formedFrom (source : Source) (valid : source.Valid) :
    (fuel index : Nat) → index + fuel = source.levels.length →
    (ctx : Context) → ctx = source.contextAt index →
    Nested.Formed ctx (source.codeFrom fuel index)
  | 0, _, _, _, _ => .done
  | fuel + 1, index, bound, ctx, same => by
      have live : index < source.levels.length := by omega
      let level := source.levelRecord index
      have lookup := source.levelRecord_lookup index live
      have levelValid : level.Valid ctx := same ▸ valid.levels index level lookup
      exact .call (level.declaration.originFormed levelValid.declaration)
        (level.baseFormed levelValid)
        (source.formedFrom valid fuel (index + 1) (by omega)
          (ctx ++ [level.declaration.field])
          (by rw [same, source.contextAt_succ index level lookup]))

structure CallData (source : Source) (index : Nat) (cursor : Cursor source index) where
  menu : Menu
  routes : List Nat
  kind : (source.planRecord index cursor.plan cursor.position).kind = .call menu routes

def Cursor.callData {source : Source} (valid : source.Valid) {index : Nat}
    (cursor : Cursor source index) (bound : index < source.levels.length) :
    CallData source index cursor := by
  let plan := source.planRecord index cursor.plan cursor.position
  have levelEq := source.planRecord_level index cursor.plan cursor.position
  have formed := source.planRecord_valid valid index cursor.plan cursor.position
  change plan.level = index at levelEq
  change plan.Valid source at formed
  cases kind : plan.kind with
  | done =>
      have terminal : plan.level = source.levels.length := by
        simpa [Plan.Valid, kind] using formed
      omega
  | call menu routes => exact ⟨menu, routes, kind⟩

theorem Cursor.callData_routes {source : Source} (valid : source.Valid) {index : Nat}
    (cursor : Cursor source index) (bound : index < source.levels.length) :
    let data := cursor.callData valid bound
    data.routes.length = (source.levelRecord index).emissions.length ∧
    ∀ route ∈ data.routes, ∃ entry, source.routes[route]? = some entry ∧ entry.ownerCall = index := by
  let plan := source.planRecord index cursor.plan cursor.position
  have formed := source.planRecord_valid valid index cursor.plan cursor.position
  have levelEq := source.planRecord_level index cursor.plan cursor.position
  have lookup := source.levelRecord_lookup index bound
  have kind := (cursor.callData valid bound).kind
  simp only [Plan.Valid, kind] at formed
  obtain ⟨level, levelLookup, _, length, retained⟩ := formed
  have equal : level = source.levelRecord index := by
    rw [levelEq] at levelLookup
    exact Option.some.inj (levelLookup.symm.trans lookup)
  subst level
  constructor
  · exact length
  · intro route member
    obtain ⟨entry, retained, owner⟩ := retained route member
    exact ⟨entry, retained, owner.trans levelEq⟩

def Cursor.routeId {source : Source} (valid : source.Valid) {index : Nat}
    (cursor : Cursor source index) (bound : index < source.levels.length)
    (slot : Fin (source.levelRecord index).emissions.length) : Nat :=
  (cursor.callData valid bound).routes[slot.val]'(by
    rw [(cursor.callData_routes valid bound).1]
    exact slot.isLt)

def Cursor.route {source : Source} (valid : source.Valid) {index : Nat}
    (cursor : Cursor source index) (bound : index < source.levels.length)
    (slot : Fin (source.levelRecord index).emissions.length) : Route :=
  (source.routes[cursor.routeId valid bound slot]?).get (by
    obtain ⟨entry, lookup, _⟩ := (cursor.callData_routes valid bound).2
      (cursor.routeId valid bound slot) (List.getElem_mem _)
    simp [lookup])

theorem Cursor.route_lookup {source : Source} (valid : source.Valid) {index : Nat}
    (cursor : Cursor source index) (bound : index < source.levels.length)
    (slot : Fin (source.levelRecord index).emissions.length) :
    source.routes[cursor.routeId valid bound slot]? = some (cursor.route valid bound slot) := by
  simp [Cursor.route]

theorem Cursor.route_owner {source : Source} (valid : source.Valid) {index : Nat}
    (cursor : Cursor source index) (bound : index < source.levels.length)
    (slot : Fin (source.levelRecord index).emissions.length) :
    (cursor.route valid bound slot).ownerCall = index := by
  obtain ⟨entry, lookup, owner⟩ := (cursor.callData_routes valid bound).2
    (cursor.routeId valid bound slot) (List.getElem_mem _)
  simpa [Cursor.route, lookup] using owner

def Cursor.advance {source : Source} (valid : source.Valid) {index : Nat}
    (cursor : Cursor source index) (bound : index < source.levels.length)
    (site : Scheduled.Site ((source.levelRecord index).actualCode
      (cursor.callData valid bound).menu)) : Cursor source (index + 1) := by
  let shape := (source.levelRecord index).actualShape (cursor.callData valid bound).menu
  let key : SiteKey := ⟨cursor.plan, siteWord site⟩
  let history := cursor.history ++ [key]
  let route := cursor.route valid bound (shape.slot site)
  refine ⟨route.eval history, ?_, history, ?_⟩
  · have formed := valid.routes route (member_of_lookup _ _ _
      (cursor.route_lookup valid bound (shape.slot site)))
    have target := route.eval_target formed history
    rw [cursor.route_owner valid bound (shape.slot site)] at target
    exact target
  · simp [history, cursor.length]

noncomputable def Source.denoteFrom (source : Source) (valid : source.Valid) :
    (fuel index : Nat) → (bound : index + fuel = source.levels.length) →
    (ctx : Context) → (same : ctx = source.contextAt index) →
    (cursor : Cursor source index) → (snapshot : LawfulPackets ctx) →
    Nested.Supplied (source.formedFrom valid fuel index bound ctx same) snapshot
  | 0, _, _, _, _, _, snapshot => .done snapshot
  | fuel + 1, index, bound, ctx, same, cursor, snapshot => by
      have live : index < source.levels.length := by omega
      let level := source.levelRecord index
      have lookup := source.levelRecord_lookup index live
      have levelValid : level.Valid ctx := same ▸ valid.levels index level lookup
      let data := cursor.callData valid live
      refine .call (level.declaration.originFormed levelValid.declaration)
        (level.baseFormed levelValid) _ snapshot
        (level.program levelValid snapshot.formed data.menu)
        (level.menuCompatible levelValid snapshot data.menu) ?_
      intro site
      exact source.denoteFrom valid fuel (index + 1) (by omega)
        (ctx ++ [level.declaration.field])
        (by rw [same, source.contextAt_succ index level lookup])
        (cursor.advance valid live site)
        (Nested.extendAt (level.declaration.originFormed levelValid.declaration)
          (level.actualFormed levelValid data.menu) snapshot site)

noncomputable def Source.formed (source : Source) (valid : source.Valid) :
    Nested.Formed initialContext (source.codeFrom source.levels.length 0) :=
  source.formedFrom valid source.levels.length 0 (by omega) initialContext rfl

noncomputable def Source.denote (source : Source) (valid : source.Valid) :
    Nested.Supplied (source.formed valid) (source.seed.snapshot valid.seed) :=
  source.denoteFrom valid source.levels.length 0 (by omega) initialContext rfl
    (Cursor.initial source valid) (source.seed.snapshot valid.seed)

end Minerva.Affect.DependentCode.SharedSource

/- Exact public declaration axiom guards. -/

/-- info: 'Minerva.Affect.DependentCode.SharedSource.siteWord' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.siteWord

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.parse_siteWord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.parse_siteWord

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.slot

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.parse_slot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.parse_slot

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Cursor' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Cursor

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Cursor.initial' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Cursor.initial

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Closure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Closure

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.planRecord' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.planRecord

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.planRecord_lookup' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.planRecord_lookup

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.planRecord_level' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.planRecord_level

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.planRecord_valid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.planRecord_valid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Route.eval_target' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Route.eval_target

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.levelRecord' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.levelRecord

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.levelRecord_lookup' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.levelRecord_lookup

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.codeFrom' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.codeFrom

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.formedFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.formedFrom

/-- info: 'Minerva.Affect.DependentCode.SharedSource.CallData' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.CallData

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Cursor.callData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Cursor.callData

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Cursor.callData_routes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Cursor.callData_routes

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Cursor.routeId' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Cursor.routeId

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Cursor.route' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Cursor.route

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Cursor.route_lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Cursor.route_lookup

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Cursor.route_owner' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Cursor.route_owner

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Cursor.advance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Cursor.advance

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.denoteFrom' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.denoteFrom

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.formed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.formed

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.denote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.denote
