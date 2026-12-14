import Minerva.Affect.DependentCode.NestedFormation
import Minerva.Affect.DependentCode.ScheduledOccurrences

/-! Structural occurrence paths through the existing finite lexical source.
Their whole prefixes are evaluated from the retained actual formation and root
snapshot. A trace is logical source data, never a native receipt or authority. -/

namespace Minerva.Affect.DependentCode.Nested

open Minerva.Affect.ScheduleBank

/-- Each lexical call retains the actual scheduled source site it selected. -/
def Trace : Code → Type
  | .done => Unit
  | .call _ _ producer continuation => Scheduled.Site producer × Trace continuation

def childAt {ctx : Context} {family : Family} {origin : Expr} {source : Scheduled.Code}
    (annotation : Has ctx origin (.read family.domain))
    (producer : Scheduled.Formed ctx family origin source) (snapshot : LawfulPackets ctx)
    (site : Scheduled.Site source) : Child annotation snapshot :=
  cast (congrArg (Family.Child family)
    (Scheduled.evalSite_origin producer annotation snapshot.env snapshot.env_laws () site))
    (Scheduled.evalSite producer snapshot.env () site).2

theorem whole_childAt {ctx : Context} {family : Family} {origin : Expr} {source : Scheduled.Code}
    (annotation : Has ctx origin (.read family.domain))
    (producer : Scheduled.Formed ctx family origin source) (snapshot : LawfulPackets ctx)
    (site : Scheduled.Site source) :
    whole annotation snapshot (childAt annotation producer snapshot site) =
      Scheduled.evalSite producer snapshot.env () site :=
  Sigma.ext (Scheduled.evalSite_origin producer annotation snapshot.env snapshot.env_laws () site).symm
    (cast_heq _ _)

def extendAt {ctx : Context} {family : Family} {origin : Expr} {source : Scheduled.Code}
    (annotation : Has ctx origin (.read family.domain))
    (producer : Scheduled.Formed ctx family origin source) (snapshot : LawfulPackets ctx)
    (site : Scheduled.Site source) : LawfulPackets (ctx ++ [⟨family, origin⟩]) :=
  extend annotation snapshot (childAt annotation producer snapshot site)

theorem extendAt_packet {ctx : Context} {family : Family} {origin : Expr} {source : Scheduled.Code}
    (annotation : Has ctx origin (.read family.domain))
    (producer : Scheduled.Formed ctx family origin source) (snapshot : LawfulPackets ctx)
    (site : Scheduled.Site source)
    (found : (ctx ++ [⟨family, origin⟩])[ctx.length]? = some ⟨family, origin⟩) :
    (extendAt annotation producer snapshot site).lookup family ctx.length origin found =
      Scheduled.evalSite producer snapshot.env () site :=
  (extend_lookup_fresh annotation snapshot (childAt annotation producer snapshot site) found).trans
    (whole_childAt annotation producer snapshot site)

def Trace.final : {ctx : Context} → {code : Code} → (formed : Formed ctx code) →
    LawfulPackets ctx → Trace code → LawfulPackets (code.finalContext ctx)
  | _, _, .done, snapshot, _ => snapshot
  | _, _, @Formed.call current family origin _ continuation annotation producer body, snapshot, trace =>
      Trace.final (ctx := current ++ [⟨family, origin⟩]) (code := continuation)
        body (extendAt annotation producer snapshot trace.1) trace.2

def Trace.release : {code : Code} → Trace code → Nat
  | .done, _ => 0
  | .call _ _ _ _, trace => max trace.1.release trace.2.release

/-- Context at a lexical cut; requests past done remain at the final cut. -/
def Code.prefixContext (ctx : Context) : Code → Nat → Context
  | .done, _ => ctx
  | .call _ _ _ _, 0 => ctx
  | .call family origin _ continuation, depth + 1 =>
      continuation.prefixContext (ctx ++ [⟨family, origin⟩]) depth

/-- Evaluate only the selected prefix. This does not recover it from a final
value, projected payload, or erased support. -/
def Trace.prefixSnapshot : {ctx : Context} → {code : Code} → (formed : Formed ctx code) →
    LawfulPackets ctx → Trace code → (depth : Nat) → LawfulPackets (code.prefixContext ctx depth)
  | _, _, .done, snapshot, _, _ => snapshot
  | _, _, .call _ _ _, snapshot, _, 0 => snapshot
  | _, _, .call annotation producer body, snapshot, trace, depth + 1 =>
      Trace.prefixSnapshot body (extendAt annotation producer snapshot trace.1) trace.2 depth

def Code.prefix : Code → Nat → Code
  | .done, _ => .done
  | .call _ _ _ _, 0 => .done
  | .call family origin producer continuation, depth + 1 =>
      .call family origin producer (continuation.prefix depth)

def Trace.prefix : {code : Code} → Trace code → (depth : Nat) → Trace (code.prefix depth)
  | .done, _, _ => ()
  | .call _ _ _ _, _, 0 => ()
  | .call _ _ _ _, trace, depth + 1 => ⟨trace.1, trace.2.prefix depth⟩

def Formed.prefix : {ctx : Context} → {code : Code} → (formed : Formed ctx code) →
    (depth : Nat) → Formed ctx (code.prefix depth)
  | _, _, .done, _ => .done
  | _, _, .call _ _ _, 0 => .done
  | _, _, .call annotation producer body, depth + 1 =>
      .call annotation producer (body.prefix depth)

theorem Code.prefix_finalContext (ctx : Context) (code : Code) (depth : Nat) :
    (code.prefix depth).finalContext ctx = code.prefixContext ctx depth := by
  induction code generalizing ctx depth with
  | done => rfl
  | call family origin producer continuation ih =>
      cases depth with
      | zero => rfl
      | succ depth => exact ih (ctx ++ [⟨family, origin⟩]) depth

theorem Trace.prefix_final {ctx : Context} {code : Code} (formed : Formed ctx code)
    (snapshot : LawfulPackets ctx) (trace : Trace code) (depth : Nat) :
    cast (congrArg LawfulPackets (code.prefix_finalContext ctx depth))
      (Trace.final (formed.prefix depth) snapshot (trace.prefix depth)) =
        trace.prefixSnapshot formed snapshot depth := by
  induction formed generalizing depth with
  | done => rfl
  | call annotation producer body ih =>
      cases depth with
      | zero => rfl
      | succ depth => exact ih (extendAt annotation producer snapshot trace.1) trace.2 depth

/-- Canonical source order is a product of structural site orders. -/
def traces : (code : Code) → List (Trace code)
  | .done => [()]
  | .call _ _ producer continuation =>
      (Scheduled.sites producer).flatMap fun site => (traces continuation).map (site, ·)

def traceBank (code : Code) : Bank (Trace code) :=
  (traces code).map fun trace => ⟨trace.release, trace⟩

theorem traceBank_call (family : Family) (origin : Expr) (producer : Scheduled.Code)
    (continuation : Code) :
    traceBank (.call family origin producer continuation) =
      (Scheduled.sites producer).flatMap fun site =>
        Bank.raiseTime site.release (Bank.map (site, ·) (traceBank continuation)) := by
  simp only [traceBank, traces, List.map_flatMap, List.map_map, Bank.raiseTime, Bank.map]
  rfl

private theorem map_injective {A B : Type} (f : A → B) (injective : Function.Injective f) :
    Function.Injective (List.map f) := by
  intro first second same
  induction first generalizing second with
  | nil => cases second <;> cases same; rfl
  | cons first rest ih =>
      cases second with
      | nil => cases same
      | cons second tail =>
          exact congrArg₂ List.cons (injective (List.cons.inj same).1)
            (ih (List.cons.inj same).2)

def siteBank (source : Scheduled.Code) : Bank (Scheduled.Site source) :=
  (Scheduled.sites source).map fun site => ⟨site.release, site⟩

theorem siteBank_whole {ctx : Context} {family : Family} {origin : Expr} {source : Scheduled.Code}
    (annotation : Has ctx origin (.read family.domain))
    (producer : Scheduled.Formed ctx family origin source) (snapshot : LawfulPackets ctx) :
    Bank.map (fun site => whole annotation snapshot (childAt annotation producer snapshot site))
        (siteBank source) = Scheduled.compile producer snapshot.env () := by
  have erased := Scheduled.erase_occurrences producer snapshot.env ()
  rw [← erased]
  simp only [siteBank, Scheduled.occurrences, Bank.map, List.map_map]
  apply congrArg (fun action => (Scheduled.sites source).map action)
  funext site
  exact congrArg (Event.mk site.release) (whole_childAt annotation producer snapshot site)

/-- Source-site refinement is exactly the existing dependent child bank. -/
theorem siteBank_children {ctx : Context} {family : Family} {origin : Expr} {source : Scheduled.Code}
    (annotation : Has ctx origin (.read family.domain))
    (producer : Scheduled.Formed ctx family origin source) (snapshot : LawfulPackets ctx) :
    Bank.map (childAt annotation producer snapshot) (siteBank source) =
      producerBank annotation producer snapshot := by
  have injective : Function.Injective (fun event : Event (Child annotation snapshot) =>
      (⟨event.release, whole annotation snapshot event.value⟩ : Event (Packet family))) := by
    intro first second same
    rcases first with ⟨firstTime, firstValue⟩
    rcases second with ⟨secondTime, secondValue⟩
    have time := congrArg Event.release same
    have packet := congrArg Event.value same
    have value : firstValue = secondValue := eq_of_heq (Sigma.mk.inj packet).2
    cases time
    cases value
    rfl
  apply map_injective _ injective
  change Bank.map (whole annotation snapshot)
    (Bank.map (childAt annotation producer snapshot) (siteBank source)) =
      Bank.map (whole annotation snapshot) (producerBank annotation producer snapshot)
  rw [producerBank_whole, ← siteBank_whole annotation producer snapshot]
  simp only [Bank.map, List.map_map]
  rfl

theorem query_siteBank_children {ctx : Context} {family : Family} {origin : Expr}
    {source : Scheduled.Code} (annotation : Has ctx origin (.read family.domain))
    (producer : Scheduled.Formed ctx family origin source) (snapshot : LawfulPackets ctx)
    (endpoint : Nat) :
    ((siteBank source).query endpoint).map (childAt annotation producer snapshot) =
      queryChildren annotation producer snapshot endpoint := by
  rw [← Bank.query_map, siteBank_children, producerBank_query]

theorem query_one_call {ctx : Context} {family : Family} {origin : Expr}
    {source : Scheduled.Code} (annotation : Has ctx origin (.read family.domain))
    (producer : Scheduled.Formed ctx family origin source) (snapshot : LawfulPackets ctx)
    (endpoint : Nat) :
    ((siteBank source).query endpoint).map (extendAt annotation producer snapshot) =
      queryDen (.call annotation producer .done) snapshot endpoint := by
  rw [queryDen, ← query_siteBank_children annotation producer snapshot endpoint, List.flatMap_map]
  change List.map _ _ = List.flatMap (fun site => [extendAt annotation producer snapshot site]) _
  induction (siteBank source).query endpoint with
  | nil => rfl
  | cons site rest ih => exact congrArg (List.cons _) ih

/-- Exact absolute-time bank erasure, before any endpoint or support query. -/
theorem erase_traceBank {ctx : Context} {code : Code} (formed : Formed ctx code)
    (snapshot : LawfulPackets ctx) :
    Bank.map (Trace.final formed snapshot) (traceBank code) = compile formed snapshot := by
  induction formed with
  | done => rfl
  | @call current family origin source continuation annotation producer body ih =>
      rw [traceBank_call]
      change List.map _ ((Scheduled.sites source).flatMap _) = _
      rw [List.map_flatMap]
      simp only [Bank.map, Bank.raiseTime, List.map_map, Function.comp_def, Trace.final, Trace, Code.finalContext]
      have each : ∀ site : Scheduled.Site source,
          List.map (fun (event : Event (Trace continuation)) =>
            (⟨max site.release event.release,
              Trace.final body (extendAt annotation producer snapshot site) event.value⟩ :
                Event (LawfulPackets (continuation.finalContext (current ++ [⟨family, origin⟩])))))
            (traceBank continuation) =
              Bank.raiseTime site.release (compile body (extendAt annotation producer snapshot site)) := by
        intro site
        rw [← ih (extendAt annotation producer snapshot site)]
        simp only [Bank.raiseTime, Bank.map, List.map_map]
        rfl
      change (Scheduled.sites source).flatMap (fun site =>
        List.map (fun event => (⟨max site.release event.release,
          Trace.final body (extendAt annotation producer snapshot site) event.value⟩ :
            Event (LawfulPackets (continuation.finalContext (current ++ [⟨family, origin⟩])))))
          (traceBank continuation)) = _
      simp only [each]
      rw [compile, ← siteBank_children annotation producer snapshot]
      simp only [siteBank, Bank.flatten, Bank.map, List.map_map, List.flatMap_map, extendAt]
      rfl

/-- The occurrence fixes the actual formed source and the actual retained root. -/
structure Occurrence {ctx : Context} {code : Code} (formed : Formed ctx code)
    (snapshot : LawfulPackets ctx) where
  trace : Trace code

def Occurrence.final {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (occurrence : Occurrence formed snapshot) :
    LawfulPackets (code.finalContext ctx) := Trace.final formed snapshot occurrence.trace

def Occurrence.prefix {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (occurrence : Occurrence formed snapshot) (depth : Nat) :
    LawfulPackets (code.prefixContext ctx depth) := occurrence.trace.prefixSnapshot formed snapshot depth

def occurrences {ctx : Context} {code : Code} (formed : Formed ctx code)
    (snapshot : LawfulPackets ctx) : Bank (Occurrence formed snapshot) :=
  Bank.map Occurrence.mk (traceBank code)

theorem erase_occurrences {ctx : Context} {code : Code} (formed : Formed ctx code)
    (snapshot : LawfulPackets ctx) :
    Bank.map Occurrence.final (occurrences formed snapshot) = compile formed snapshot := by
  change Bank.map Occurrence.final (Bank.map Occurrence.mk (traceBank code)) = _
  simpa only [Bank.map, List.map_map, Function.comp_def, Occurrence.final] using
    erase_traceBank formed snapshot

theorem query_occurrences {ctx : Context} {code : Code} (formed : Formed ctx code)
    (snapshot : LawfulPackets ctx) (endpoint : Nat) :
    ((occurrences formed snapshot).query endpoint).map Occurrence.final =
      queryDen formed snapshot endpoint := by
  rw [← Bank.query_map, erase_occurrences, compile_correct]

theorem Code.prefixContext_zero (ctx : Context) (code : Code) : code.prefixContext ctx 0 = ctx := by
  cases code <;> rfl

theorem prefix_zero {ctx : Context} {code : Code} (formed : Formed ctx code)
    (snapshot : LawfulPackets ctx) (trace : Trace code) :
    cast (congrArg LawfulPackets (code.prefixContext_zero ctx))
      (Trace.prefixSnapshot formed snapshot trace 0) = snapshot := by
  cases formed <;> rfl

theorem Trace.final_root {ctx : Context} {code : Code} (formed : Formed ctx code)
    (snapshot : LawfulPackets ctx) (trace : Trace code) :
    (Trace.final formed snapshot trace).root = snapshot.root := by
  induction formed with
  | done => rfl
  | call annotation producer body ih =>
      exact (ih (extendAt annotation producer snapshot trace.1) trace.2).trans rfl

theorem Trace.prefix_root {ctx : Context} {code : Code} (formed : Formed ctx code)
    (snapshot : LawfulPackets ctx) (trace : Trace code) (depth : Nat) :
    (Trace.prefixSnapshot formed snapshot trace depth).root = snapshot.root := by
  induction formed generalizing depth with
  | done => rfl
  | call annotation producer body ih =>
      cases depth with
      | zero => rfl
      | succ depth =>
          exact (ih (extendAt annotation producer snapshot trace.1) trace.2 depth).trans rfl

theorem mem_traces {code : Code} (trace : Trace code) : trace ∈ traces code := by
  induction code with
  | done => cases trace; simp [traces]
  | call family origin producer continuation ih =>
      exact List.mem_flatMap.mpr ⟨trace.1, Scheduled.mem_sites trace.1,
        List.mem_map.mpr ⟨trace.2, ih trace.2, rfl⟩⟩

theorem mem_query_traceBank {code : Code} (trace : Trace code) :
    trace ∈ (traceBank code).query trace.release := by
  exact Bank.mem_query.mpr ⟨⟨trace.release, trace⟩,
    List.mem_map.mpr ⟨trace, mem_traces trace, rfl⟩, Nat.le_refl _, rfl⟩

theorem query_traceBank {ctx : Context} {code : Code} (formed : Formed ctx code)
    (snapshot : LawfulPackets ctx) (endpoint : Nat) :
    ((traceBank code).query endpoint).map (Trace.final formed snapshot) =
      queryDen formed snapshot endpoint := by
  rw [← Bank.query_map, erase_traceBank, compile_correct]

/-- Clock inclusion retains the same logical path and all of its selected prefixes. -/
def ActiveTrace (code : Code) (endpoint : Nat) := {trace : Trace code // trace.release ≤ endpoint}

def ActiveTrace.include {code : Code} {first second : Nat} (later : first ≤ second)
    (trace : ActiveTrace code first) : ActiveTrace code second :=
  ⟨trace.val, trace.property.trans later⟩

theorem ActiveTrace.include_id {code : Code} {endpoint : Nat} (trace : ActiveTrace code endpoint) :
    ActiveTrace.include (Nat.le_refl endpoint) trace = trace := rfl

theorem ActiveTrace.include_comp {code : Code} {first second third : Nat}
    (one : first ≤ second) (two : second ≤ third) (trace : ActiveTrace code first) :
    ActiveTrace.include two (ActiveTrace.include one trace) = ActiveTrace.include (one.trans two) trace := rfl

theorem ActiveTrace.include_injective {code : Code} {first second : Nat} (later : first ≤ second) :
    Function.Injective (ActiveTrace.include (code := code) later) := by
  intro one two same
  exact Subtype.ext (congrArg (fun trace : ActiveTrace code second => trace.val) same)

private theorem flatten_singletons {A B : Type} (f : A → B) (bank : Bank A) :
    Bank.flatten (Bank.map (fun value => [⟨0, f value⟩]) bank) = Bank.map f bank := by
  induction bank with
  | nil => rfl
  | cons event bank ih =>
      simpa only [Bank.flatten, Bank.map, Bank.raiseTime, List.map_cons, List.map_nil,
        List.flatMap_cons, List.cons_append, List.nil_append, Nat.max_zero] using congrArg (List.cons _) ih

theorem one_call_bank {ctx : Context} {family : Family} {origin : Expr}
    {source : Scheduled.Code} (annotation : Has ctx origin (.read family.domain))
    (producer : Scheduled.Formed ctx family origin source) (snapshot : LawfulPackets ctx) :
    Bank.map (extendAt annotation producer snapshot) (siteBank source) =
      compile (.call annotation producer .done) snapshot := by
  change _ = Bank.flatten (Bank.map (fun child => [⟨0, extend annotation snapshot child⟩])
    (producerBank annotation producer snapshot))
  rw [flatten_singletons, ← siteBank_children annotation producer snapshot]
  simp only [Bank.map, List.map_map]
  rfl

private theorem query_sublist {A : Type} (bank : Bank A) {first second : Nat}
    (later : first ≤ second) : (bank.query first).Sublist (bank.query second) := by
  induction bank with
  | nil => exact List.Sublist.refl _
  | cons event bank ih =>
      rw [Bank.query_cons, Bank.query_cons]
      by_cases early : event.release ≤ first
      · simp only [if_pos early, if_pos (early.trans later)]
        exact ih.cons_cons _
      · rw [if_neg early]
        split
        · exact ih.cons _
        · exact ih

/-- Increasing logical time retains the earlier ordered structural paths. -/
theorem query_traceBank_sublist (code : Code) {first second : Nat} (later : first ≤ second) :
    ((traceBank code).query first).Sublist ((traceBank code).query second) :=
  query_sublist _ later

theorem query_occurrences_sublist {ctx : Context} {code : Code} (formed : Formed ctx code)
    (snapshot : LawfulPackets ctx) {first second : Nat} (later : first ≤ second) :
    ((occurrences formed snapshot).query first).Sublist ((occurrences formed snapshot).query second) :=
  query_sublist _ later

end Minerva.Affect.DependentCode.Nested


/-- info: 'Minerva.Affect.DependentCode.Nested.Trace' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Trace

/-- info: 'Minerva.Affect.DependentCode.Nested.childAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.childAt

/-- info: 'Minerva.Affect.DependentCode.Nested.whole_childAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.whole_childAt

/-- info: 'Minerva.Affect.DependentCode.Nested.extendAt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.extendAt

/-- info: 'Minerva.Affect.DependentCode.Nested.extendAt_packet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.extendAt_packet

/-- info: 'Minerva.Affect.DependentCode.Nested.Trace.final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Trace.final

/-- info: 'Minerva.Affect.DependentCode.Nested.Trace.release' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Trace.release

/-- info: 'Minerva.Affect.DependentCode.Nested.Code.prefixContext' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Code.prefixContext

/-- info: 'Minerva.Affect.DependentCode.Nested.Trace.prefixSnapshot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Trace.prefixSnapshot

/-- info: 'Minerva.Affect.DependentCode.Nested.Code.prefix' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Code.prefix

/-- info: 'Minerva.Affect.DependentCode.Nested.Trace.prefix' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Trace.prefix

/-- info: 'Minerva.Affect.DependentCode.Nested.Formed.prefix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Formed.prefix

/-- info: 'Minerva.Affect.DependentCode.Nested.Code.prefix_finalContext' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Code.prefix_finalContext

/-- info: 'Minerva.Affect.DependentCode.Nested.Trace.prefix_final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Trace.prefix_final

/-- info: 'Minerva.Affect.DependentCode.Nested.traces' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.traces

/-- info: 'Minerva.Affect.DependentCode.Nested.traceBank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.traceBank

/-- info: 'Minerva.Affect.DependentCode.Nested.traceBank_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.traceBank_call

/-- info: 'Minerva.Affect.DependentCode.Nested.siteBank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.siteBank

/-- info: 'Minerva.Affect.DependentCode.Nested.siteBank_whole' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.siteBank_whole

/-- info: 'Minerva.Affect.DependentCode.Nested.siteBank_children' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.siteBank_children

/-- info: 'Minerva.Affect.DependentCode.Nested.query_siteBank_children' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.query_siteBank_children

/-- info: 'Minerva.Affect.DependentCode.Nested.query_one_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.query_one_call

/-- info: 'Minerva.Affect.DependentCode.Nested.erase_traceBank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.erase_traceBank

/-- info: 'Minerva.Affect.DependentCode.Nested.Occurrence' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Occurrence

/-- info: 'Minerva.Affect.DependentCode.Nested.Occurrence.final' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Occurrence.final

/-- info: 'Minerva.Affect.DependentCode.Nested.Occurrence.prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Occurrence.prefix

/-- info: 'Minerva.Affect.DependentCode.Nested.occurrences' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.occurrences

/-- info: 'Minerva.Affect.DependentCode.Nested.erase_occurrences' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.erase_occurrences

/-- info: 'Minerva.Affect.DependentCode.Nested.query_occurrences' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.query_occurrences

/-- info: 'Minerva.Affect.DependentCode.Nested.Code.prefixContext_zero' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Code.prefixContext_zero

/-- info: 'Minerva.Affect.DependentCode.Nested.prefix_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.prefix_zero

/-- info: 'Minerva.Affect.DependentCode.Nested.Trace.final_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Trace.final_root

/-- info: 'Minerva.Affect.DependentCode.Nested.Trace.prefix_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Trace.prefix_root

/-- info: 'Minerva.Affect.DependentCode.Nested.mem_traces' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.mem_traces

/-- info: 'Minerva.Affect.DependentCode.Nested.mem_query_traceBank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.mem_query_traceBank

/-- info: 'Minerva.Affect.DependentCode.Nested.query_traceBank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.query_traceBank

/-- info: 'Minerva.Affect.DependentCode.Nested.ActiveTrace' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.ActiveTrace

/-- info: 'Minerva.Affect.DependentCode.Nested.ActiveTrace.include' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.ActiveTrace.include

/-- info: 'Minerva.Affect.DependentCode.Nested.ActiveTrace.include_id' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.ActiveTrace.include_id

/-- info: 'Minerva.Affect.DependentCode.Nested.ActiveTrace.include_comp' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.ActiveTrace.include_comp

/-- info: 'Minerva.Affect.DependentCode.Nested.ActiveTrace.include_injective' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.ActiveTrace.include_injective

/-- info: 'Minerva.Affect.DependentCode.Nested.one_call_bank' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.one_call_bank

/-- info: 'Minerva.Affect.DependentCode.Nested.query_traceBank_sublist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.query_traceBank_sublist

/-- info: 'Minerva.Affect.DependentCode.Nested.query_occurrences_sublist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.query_occurrences_sublist
