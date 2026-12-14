import Minerva.Affect.DependentCode.SharedSourceSyntax
import Minerva.Affect.DependentCode.NestedCompatibility
import Minerva.Affect.DependentCode.NestedSuppliedHeadRewrites

/-! Admission invariants construct the existing packet and source formation. -/

namespace Minerva.Affect.DependentCode.SharedSource

open Nested
open scoped Classical

set_option backward.isDefEq.respectTransparency false

def Seed.Valid (seed : Seed) : Prop :=
  seed.ordinal.descriptor = seed.root ∧ seed.ordinal.child < seed.root.width

def Ordinal.Valid (ordinal : Ordinal) : Prop := ordinal.child < ordinal.descriptor.width

def Ordinal.packet (ordinal : Ordinal) (valid : ordinal.Valid) : Packet .ordinal :=
  ⟨ordinal.descriptor.interpret, ⟨ordinal.child, by
    cases chosen : ordinal.descriptor <;>
      simpa [Ordinal.Valid, chosen, Tri.width, Tri.interpret] using valid⟩⟩

def Seed.packet (seed : Seed) (valid : seed.Valid) : Packet .ordinal :=
  seed.ordinal.packet (by unfold Ordinal.Valid; rw [valid.1]; exact valid.2)

def Seed.snapshot (seed : Seed) (valid : seed.Valid) : LawfulPackets initialContext :=
  (LawfulPackets.nil seed.root.interpret).snoc .root (seed.packet valid)
    (congrArg Tri.interpret valid.1)

theorem Seed.snapshot_root (seed : Seed) (valid : seed.Valid) :
    (seed.snapshot valid).root = seed.root.interpret := rfl

theorem Seed.snapshot_ordinal (seed : Seed) (valid : seed.Valid) :
    (seed.snapshot valid).lookup .ordinal 0 .root rfl = seed.packet valid := rfl

def Decl.Valid (ctx : Context) : Decl → Prop
  | .ordinalRoot => True
  | .bitsAt level => ctx[level]? = some ⟨.ordinal, .root⟩

def Decl.originFormed {ctx : Context} (declaration : Decl) (valid : declaration.Valid ctx) :
    Has ctx declaration.origin (.read declaration.family.domain) :=
  match declaration with
  | .ordinalRoot => .root
  | .bitsAt _ => .pack .root (.field valid .root)

def Term.Valid (ctx : Context) (declaration : Decl) : Term → Prop
  | .ordinalZero | .ordinalLast => declaration = .ordinalRoot
  | .ordinalField level => declaration = .ordinalRoot ∧ ctx[level]? = some ⟨.ordinal, .root⟩
  | .bitsFill level _ | .bitsPattern level _ _ =>
      declaration = .bitsAt level ∧ ctx[level]? = some ⟨.ordinal, .root⟩

def Term.formed {ctx : Context} {declaration : Decl} (term : Term)
    (valid : term.Valid ctx declaration) :
    Has ctx term.expression (.value declaration.family declaration.origin) := by
  cases term with
  | ordinalZero => cases valid; exact .ordinalZero .root
  | ordinalLast => cases valid; exact .ordinalLast .root
  | ordinalField level =>
      rcases valid with ⟨rfl, lookup⟩
      exact .field lookup .root
  | bitsFill level bit =>
      rcases valid with ⟨rfl, lookup⟩
      exact .bitsFill (.pack .root (.field lookup .root)) (.bit bit)
  | bitsPattern level head rest =>
      rcases valid with ⟨rfl, lookup⟩
      exact .bitsPattern (.pack .root (.field lookup .root)) (.bit head) (.bit rest)

def Node.Valid (level : Level) (index : Nat) : Node → Prop
  | .empty => True
  | .emit _ slot => slot < level.emissions.length
  | .choice first second => first < index ∧ second < index
  | .gate _ child => child < index
  | .captured entries => ∀ entry ∈ entries,
      ∃ capture, level.captures[entry]? = some capture ∧ capture.child < index

structure Level.Valid (ctx : Context) (level : Level) : Prop where
  declaration : level.declaration.Valid ctx
  emissions : ∀ term ∈ level.emissions, term.Valid ctx level.declaration
  base : level.base < level.nodes.length
  nodes : ∀ (index : Nat) (node : Node), level.nodes[index]? = some node → node.Valid level index
  captures : ∀ capture ∈ level.captures, capture.child < level.nodes.length

def Menu.Valid (level : Level) : Menu → Prop
  | .original => True
  | .headAssoc => ∃ first second third inner,
      level.nodes[level.base]? = some (.choice inner third) ∧
      level.nodes[inner]? = some (.choice first second)
  | .swapCapturedPair => ∃ first second,
      level.nodes[level.base]? = some (.captured [first, second])

def Plan.Valid (source : Source) (plan : Plan) : Prop :=
  match plan.kind with
  | .done => plan.level = source.levels.length
  | .call menu routes =>
      ∃ level, source.levels[plan.level]? = some level ∧ menu.Valid level ∧
        routes.length = level.emissions.length ∧
        ∀ index ∈ routes, ∃ route,
          source.routes[index]? = some route ∧ route.ownerCall = plan.level

def Source.siteKeyAt (source : Source) (expected : Nat) (key : SiteKey) : Prop :=
  ∃ plan level menu routes,
    source.plans[key.plan]? = some plan ∧ plan.level = expected ∧
    plan.kind = .call menu routes ∧ source.levels[expected]? = some level ∧
    ((level.actualShape menu).parse key.word).isSome

def Route.Valid (source : Source) (route : Route) : Prop :=
  route.ownerCall < source.levels.length ∧
    match route.kind with
    | .closed next => source.planAt (route.ownerCall + 1) next
    | .select prior cases otherwise =>
        prior ≤ route.ownerCall ∧ (cases.map SiteCase.key).Nodup ∧
        source.planAt (route.ownerCall + 1) otherwise ∧
        ∀ arm ∈ cases, source.siteKeyAt prior arm.key ∧
          source.planAt (route.ownerCall + 1) arm.next

structure Source.Valid (source : Source) : Prop where
  seed : source.seed.Valid
  levels : ∀ (index : Nat) (level : Level), source.levels[index]? = some level →
    level.Valid (source.contextAt index)
  plans : ∀ plan ∈ source.plans, plan.Valid source
  routes : ∀ route ∈ source.routes, route.Valid source
  root : source.planAt 0 source.rootPlan
  head : source.levels ≠ [] → ∃ plan level routes,
    source.plans[source.rootPlan]? = some plan ∧ plan.level = 0 ∧
    plan.kind = .call .original routes ∧ source.levels[0]? = some level ∧
    Menu.Valid level .headAssoc

noncomputable def Shape.formed {ctx : Context} {declaration : Decl} {terms : List Term}
    (typed : ∀ term ∈ terms, term.Valid ctx declaration) :
    (shape : Shape terms.length) →
      Scheduled.Formed ctx declaration.family declaration.origin (shape.code terms)
  | .empty => by simpa only [Shape.code] using (Scheduled.Formed.empty (ctx := ctx)
      (family := declaration.family) (origin := declaration.origin))
  | .emit release slot => by
      simpa only [Shape.code] using
        (Scheduled.Formed.emit (release := release) ((terms.get slot).formed (typed _ (List.get_mem _ _))))
  | .choice first second => by
      simpa only [Shape.code] using Scheduled.Formed.choice (first.formed typed) (second.formed typed)
  | .gate release child => by
      simpa only [Shape.code] using Scheduled.Formed.gate (release := release) (child.formed typed)
  | .captured children => by
      simp only [Shape.code]
      refine .joinCaptured ?_
      intro child member
      apply Classical.choice
      obtain ⟨original, retained, rfl⟩ := List.mem_map.mp member
      exact ⟨original.2.formed typed⟩
termination_by shape => sizeOf shape
decreasing_by
  all_goals simp_wf
  all_goals first
    | omega
    | have outer : sizeOf original < sizeOf children := List.sizeOf_lt_of_mem retained
      have inner : sizeOf original.2 < sizeOf original := by cases original; simp
      omega

noncomputable def Level.baseFormed {ctx : Context} (level : Level) (valid : level.Valid ctx) :
    Scheduled.Formed ctx level.declaration.family level.declaration.origin level.baseCode :=
  level.shape.formed valid.emissions

noncomputable def Level.actualFormed {ctx : Context} (level : Level) (valid : level.Valid ctx) (menu : Menu) :
    Scheduled.Formed ctx level.declaration.family level.declaration.origin (level.actualCode menu) :=
  (level.actualShape menu).formed valid.emissions

private theorem take_succ_lookup {α : Type} (items : List α) (index : Nat) (entry : α)
    (lookup : items[index]? = some entry) :
    items.take (index + 1) = items.take index ++ [entry] := by
  induction items generalizing index with
  | nil => simp at lookup
  | cons head tail ih =>
      cases index with
      | zero => simp at lookup; subst entry; rfl
      | succ index =>
          have inner : tail[index]? = some entry := by simpa using lookup
          simpa using congrArg (List.cons head) (ih index inner)

theorem Source.contextAt_succ (source : Source) (index : Nat) (level : Level)
    (lookup : source.levels[index]? = some level) :
    source.contextAt (index + 1) = source.contextAt index ++ [level.declaration.field] := by
  simp only [Source.contextAt, take_succ_lookup _ _ _ lookup, List.map_append,
    List.map_cons, List.map_nil, List.append_assoc]

def Source.contextFormed (source : Source) (valid : source.Valid) :
    (index : Nat) → index ≤ source.levels.length → CtxOK (source.contextAt index)
  | 0, _ => .append .nil .root
  | index + 1, bound => by
      have previous : index < source.levels.length := by omega
      let level := source.levels[index]
      have lookup : source.levels[index]? = some level := by simp [level, previous]
      rw [source.contextAt_succ index level lookup]
      exact .append (source.contextFormed valid index (by omega))
        (level.declaration.originFormed (valid.levels index level lookup).declaration)

def swapCode : Scheduled.Code → Scheduled.Code
  | .joinCaptured [first, second] => .joinCaptured [second, first]
  | code => code

theorem Shape.reassociate_code {terms : List Term} (shape : Shape terms.length) :
    shape.reassociate.code terms = (shape.code terms).reassociate := by
  cases shape with
  | choice first third => cases first <;> simp [Shape.reassociate, Shape.code, Scheduled.Code.reassociate]
  | empty | emit _ _ | gate _ _ | captured _ =>
      simp [Shape.reassociate, Shape.code, Scheduled.Code.reassociate]

theorem Shape.swapPair_code {terms : List Term} (shape : Shape terms.length) :
    shape.swapPair.code terms = swapCode (shape.code terms) := by
  cases shape with
  | empty | emit _ _ | choice _ _ | gate _ _ => simp [Shape.swapPair, Shape.code, swapCode]
  | captured children =>
      cases children with
      | nil => simp [Shape.swapPair, Shape.code, swapCode]
      | cons first rest =>
          cases rest with
          | nil => simp [Shape.swapPair, Shape.code, swapCode]
          | cons second rest =>
              cases rest <;> simp [Shape.swapPair, Shape.code, swapCode]

private theorem query_cast {ctx : Context} {family : Family} {origin : Expr}
    {first second : Scheduled.Code} (same : first = second)
    (formed : Scheduled.Formed ctx family origin first) {carrier : Type}
    (env : BareEnv ctx carrier) (point : carrier) (endpoint : Nat) :
    Scheduled.queryDen (cast (congrArg (Scheduled.Formed ctx family origin) same) formed)
        env point endpoint = Scheduled.queryDen formed env point endpoint := by
  cases same
  rfl

private theorem query_sites {ctx : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} (formed : Scheduled.Formed ctx family origin code) {carrier : Type}
    (env : BareEnv ctx carrier) (point : carrier) (endpoint : Nat) :
    Scheduled.queryDen formed env point endpoint =
      ((siteBank code).query endpoint).map (Scheduled.evalSite formed env point) := by
  rw [← Scheduled.query_occurrences formed env point endpoint]
  have bank : Scheduled.occurrences formed env point =
      Minerva.Affect.ScheduleBank.Bank.map (fun site => (site, Scheduled.evalSite formed env point site))
        (siteBank code) := by
    simp [Scheduled.occurrences, siteBank, Minerva.Affect.ScheduleBank.Bank.map, List.map_map]
  rw [bank, Minerva.Affect.ScheduleBank.Bank.query_map, List.map_map]
  rfl

theorem reassociate_query {ctx : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} (formed : Scheduled.Formed ctx family origin code)
    (actual : Scheduled.Formed ctx family origin code.reassociate) {carrier : Type}
    (env : BareEnv ctx carrier) (point : carrier) (endpoint : Nat) :
    Scheduled.queryDen actual env point endpoint = Scheduled.queryDen formed env point endpoint := by
  rw [query_sites, query_sites, ← code.reassociate_bank,
    Minerva.Affect.ScheduleBank.Bank.query_map, List.map_map]
  apply List.map_congr_left
  intro site _
  exact (Scheduled.evalSite_coherent actual formed.reassociate env point _).trans
    (formed.reassociate_packet env point site)

theorem swapCode_support {ctx : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} (formed : Scheduled.Formed ctx family origin code)
    (actual : Scheduled.Formed ctx family origin (swapCode code)) {carrier : Type}
    (env : BareEnv ctx carrier) (point : carrier) (endpoint : Nat) :
    (Scheduled.queryDen actual env point endpoint).toFinset =
      (Scheduled.queryDen formed env point endpoint).toFinset := by
  cases code with
  | empty | emit _ _ | choice _ _ | gate _ _ =>
      exact congrArg List.toFinset (Scheduled.queryDen_coherent actual formed env point endpoint)
  | joinCaptured children =>
      cases children with
      | nil => exact congrArg List.toFinset (Scheduled.queryDen_coherent actual formed env point endpoint)
      | cons first rest =>
          cases rest with
          | nil => exact congrArg List.toFinset (Scheduled.queryDen_coherent actual formed env point endpoint)
          | cons second rest =>
              cases rest with
              | cons third rest =>
                  exact congrArg List.toFinset (Scheduled.queryDen_coherent actual formed env point endpoint)
              | nil =>
                  cases formed with
                  | joinCaptured original =>
                      cases actual with
                      | joinCaptured changed =>
                          change (Scheduled.queryDen (code := .joinCaptured [second, first])
                            (.joinCaptured changed) env point endpoint).toFinset =
                              (Scheduled.queryDen (code := .joinCaptured [first, second])
                                (.joinCaptured original) env point endpoint).toFinset
                          have firstSame := Scheduled.queryDen_coherent
                            (changed first (by simp))
                            (original first (by simp)) env point endpoint
                          have secondSame := Scheduled.queryDen_coherent
                            (changed second (by simp))
                            (original second (by simp)) env point endpoint
                          rcases first with ⟨firstRelease, firstCode⟩
                          rcases second with ⟨secondRelease, secondCode⟩
                          simp only [Scheduled.queryDen_joinCaptured, Scheduled.queryCaptured_cons,
                            Scheduled.queryCaptured_nil, List.append_nil]
                          rw [firstSame, secondSame]
                          rw [List.toFinset_append, List.toFinset_append]
                          exact Finset.union_comm _ _

theorem Shape.present_support {ctx : Context} {declaration : Decl} {terms : List Term}
    (typed : ∀ term ∈ terms, term.Valid ctx declaration)
    (shape : Shape terms.length) (menu : Menu) {carrier : Type}
    (env : BareEnv ctx carrier) (point : carrier) (endpoint : Nat) :
    (Scheduled.queryDen ((shape.present menu).formed typed) env point endpoint).toFinset =
      (Scheduled.queryDen (shape.formed typed) env point endpoint).toFinset := by
  cases menu with
  | original => rfl
  | headAssoc =>
      have same := shape.reassociate_code (terms := terms)
      let actual := cast (congrArg (Scheduled.Formed ctx declaration.family declaration.origin) same)
        (shape.reassociate.formed typed)
      exact (congrArg List.toFinset (query_cast same _ env point endpoint)).symm.trans
        (congrArg List.toFinset (reassociate_query (shape.formed typed) actual env point endpoint))
  | swapCapturedPair =>
      have same := shape.swapPair_code (terms := terms)
      let actual := cast (congrArg (Scheduled.Formed ctx declaration.family declaration.origin) same)
        (shape.swapPair.formed typed)
      exact (congrArg List.toFinset (query_cast same _ env point endpoint)).symm.trans
        (swapCode_support (shape.formed typed) actual env point endpoint)

noncomputable def Level.program {ctx : Context} (level : Level) (valid : level.Valid ctx)
    (formed : CtxOK ctx) (menu : Menu) :
    Scheduled.Program ctx level.declaration.family level.declaration.origin :=
  ⟨level.actualCode menu, formed, level.declaration.originFormed valid.declaration,
    level.actualFormed valid menu⟩

theorem Level.menuCompatible {ctx : Context} (level : Level) (valid : level.Valid ctx)
    (snapshot : LawfulPackets ctx) (menu : Menu) :
    HeadCompatible (level.declaration.originFormed valid.declaration)
      (level.baseFormed valid) snapshot (level.program valid snapshot.formed menu) := by
  intro endpoint
  apply (Compatibility.one_call_support_iff_packets _ _ _ _ _).mpr
  exact Shape.present_support valid.emissions level.shape menu snapshot.env () endpoint

end Minerva.Affect.DependentCode.SharedSource

/- Exact public declaration axiom guards. -/

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Seed.Valid' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Seed.Valid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Ordinal.Valid' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Ordinal.Valid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Ordinal.packet' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Ordinal.packet

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Seed.packet' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Seed.packet

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Seed.snapshot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Seed.snapshot

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Seed.snapshot_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Seed.snapshot_root

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Seed.snapshot_ordinal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Seed.snapshot_ordinal

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Decl.Valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Decl.Valid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Decl.originFormed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Decl.originFormed

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Term.Valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Term.Valid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Term.formed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Term.formed

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Node.Valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Node.Valid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Level.Valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Level.Valid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Menu.Valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Menu.Valid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Plan.Valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Plan.Valid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.siteKeyAt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.siteKeyAt

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Route.Valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Route.Valid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.Valid' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.Valid

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.formed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.formed

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Level.baseFormed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Level.baseFormed

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Level.actualFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Level.actualFormed

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.contextAt_succ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.contextAt_succ

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Source.contextFormed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Source.contextFormed

/-- info: 'Minerva.Affect.DependentCode.SharedSource.swapCode' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.swapCode

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.reassociate_code' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.reassociate_code

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.swapPair_code' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.swapPair_code

/-- info: 'Minerva.Affect.DependentCode.SharedSource.reassociate_query' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.reassociate_query

/-- info: 'Minerva.Affect.DependentCode.SharedSource.swapCode_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.swapCode_support

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Shape.present_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Shape.present_support

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Level.program' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Level.program

/-- info: 'Minerva.Affect.DependentCode.SharedSource.Level.menuCompatible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.SharedSource.Level.menuCompatible
