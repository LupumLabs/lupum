import Minerva.Affect.DependentCode.ScheduledCompiler
import Mathlib.Data.List.FinRange

/-! Source positions for the complete static scheduled grammar. Positions retain
constructor paths and captured list indices, independently of packet equality.
Identity is relative to this source, not a globally fresh invocation identity.
These logical occurrences confer no native receipt or authority. -/

namespace Minerva.Affect.DependentCode.Scheduled

open Minerva.Affect.ScheduleBank

/-- An emission's constructor path; equal captured children keep different indices. -/
inductive Site : Code → Type where
  | emit {release : Nat} {expression : Expr} : Site (.emit release expression)
  | left {first second : Code} (inner : Site first) : Site (.choice first second)
  | right {first second : Code} (inner : Site second) : Site (.choice first second)
  | gate {release : Nat} {child : Code} (inner : Site child) : Site (.gate release child)
  | captured {children : List (Nat × Code)} (index : Fin children.length)
      (inner : Site (children.get index).2) : Site (.joinCaptured children)

/-- Enumerate source order before any endpoint filtering or expression evaluation. -/
def sites (code : Code) : List (Site code) :=
  match code with
  | .empty => []
  | .emit _ _ => [.emit]
  | .choice first second => (sites first).map Site.left ++ (sites second).map Site.right
  | .gate _ child => (sites child).map Site.gate
  | .joinCaptured children =>
      (List.finRange children.length).flatMap fun index =>
        (sites (children.get index).2).map (Site.captured index)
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

/-- Effective birth uses every enclosing static gate and capture release. -/
def Site.release : {code : Code} → Site code → Nat
  | _, .emit (release := release) => release
  | _, .left inner | _, .right inner => inner.release
  | _, .gate (release := release) inner => max release inner.release
  | _, .captured (children := children) index inner =>
      max (children.get index).1 inner.release

/-- Evaluate the actual stored expression at this source position. -/
def evalSite {ctx : Context} {family : Family} {origin : Expr} {code : Code} {carrier : Type}
    (formed : Formed ctx family origin code) (env : BareEnv ctx carrier)
    (state : carrier) (site : Site code) : Packet family :=
  match formed, site with
  | .emit value, .emit => evalOperation value env state
  | .choice first _, .left inner => evalSite first env state inner
  | .choice _ second, .right inner => evalSite second env state inner
  | .gate child, .gate inner => evalSite child env state inner
  | .joinCaptured (children := children) childFormed, .captured index inner =>
      evalSite (childFormed (children.get index) (List.get_mem children index)) env state inner

/-- The existing bank carrier, augmented with source positions before filtering. -/
def occurrences {ctx : Context} {family : Family} {origin : Expr} {code : Code} {carrier : Type}
    (formed : Formed ctx family origin code) (env : BareEnv ctx carrier)
    (state : carrier) : Bank (Site code × Packet family) :=
  (sites code).map fun site => ⟨site.release, (site, evalSite formed env state site)⟩

/-- Every source position occurs in the canonical traversal. -/
theorem mem_sites {code : Code} (site : Site code) : site ∈ sites code := by
  induction site with
  | emit => simp [sites]
  | left inner ih => simp only [sites, List.mem_append, List.mem_map]; exact Or.inl ⟨inner, ih, rfl⟩
  | right inner ih => simp only [sites, List.mem_append, List.mem_map]; exact Or.inr ⟨inner, ih, rfl⟩
  | gate inner ih => simp only [sites, List.mem_map]; exact ⟨inner, ih, rfl⟩
  | captured index inner ih =>
      simp only [sites, List.mem_flatMap, List.mem_map]
      exact ⟨index, List.mem_finRange _, inner, ih, rfl⟩

/-- Equal-valued emissions and equal captured children still have distinct positions. -/
theorem sites_nodup (code : Code) : (sites code).Nodup := by
  cases code with
  | empty => simp [sites]
  | emit release expression => simp [sites]
  | choice first second =>
      rw [sites]
      apply List.Nodup.append
      · exact (sites_nodup first).map (by intro a b equal; cases equal; rfl)
      · exact (sites_nodup second).map (by intro a b equal; cases equal; rfl)
      · rw [List.disjoint_left]
        simp only [List.mem_map]
        rintro _ ⟨a, _, rfl⟩ ⟨b, _, equal⟩
        cases equal
  | gate release child =>
      rw [sites]
      exact (sites_nodup child).map (by intro a b equal; cases equal; rfl)
  | joinCaptured children =>
      rw [sites, List.nodup_flatMap]
      constructor
      · intro index _
        exact (sites_nodup (children.get index).2).map (by intro a b equal; cases equal; rfl)
      · apply (List.nodup_finRange children.length).imp
        intro first second distinct
        change List.Disjoint _ _
        rw [List.disjoint_left]
        simp only [List.mem_map]
        rintro _ ⟨a, _, rfl⟩ ⟨b, _, equal⟩
        cases equal
        exact distinct rfl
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

private theorem flatMap_indices {α β : Type} (items : List α)
    (action : (item : α) → item ∈ items → List β) :
    (List.finRange items.length).flatMap
      (fun index => action (items.get index) (List.get_mem items index)) =
    items.attach.flatMap (fun item => action item.val item.property) := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
      simp only [List.length_cons, List.finRange_succ, List.flatMap_cons,
        List.flatMap_map, List.get_cons_zero, List.attach_cons]
      congr 1
      exact ih (fun item member => action item (List.mem_cons_of_mem _ member))

/-- Forgetting only the position recovers the existing compiler's entire bank. -/
theorem erase_occurrences {ctx : Context} {family : Family} {origin : Expr} {code : Code}
    {carrier : Type} (formed : Formed ctx family origin code)
    (env : BareEnv ctx carrier) (state : carrier) :
    Bank.map Prod.snd (occurrences formed env state) = compile formed env state := by
  induction formed with
  | empty => simp [occurrences, sites, Bank.map]
  | emit value => simp [occurrences, sites, Bank.map, Site.release, evalSite]
  | choice first second ihFirst ihSecond =>
      simpa [occurrences, sites, compile, Bank.map, List.map_map, Function.comp_def, Site.release, evalSite]
        using congrArg₂ List.append ihFirst ihSecond
  | gate child ih =>
      simpa [occurrences, sites, compile, Bank.map, Bank.raiseTime,
        List.map_map, Function.comp_def, Site.release, evalSite] using congrArg (Bank.raiseTime _) ih
  | @joinCaptured children childFormed ih =>
      trans (List.finRange children.length).flatMap (fun index =>
        Bank.raiseTime (children.get index).1 (Bank.map Prod.snd (occurrences
          (childFormed (children.get index) (List.get_mem children index)) env state)))
      · simp only [occurrences, sites, Bank.map, List.map_flatMap, List.map_map,
          Function.comp_def, Site.release, evalSite, Bank.raiseTime]
      rw [flatMap_indices children (fun child member =>
        Bank.raiseTime child.1 (Bank.map Prod.snd (occurrences (childFormed child member) env state)))]
      rw [compile_joinCaptured]
      simp only [compileCaptured, Bank.flatten, List.flatMap_map]
      apply List.flatMap_congr
      intro child _
      exact congrArg (Bank.raiseTime child.val.1) (ih child.val child.property)

/-- Position erasure preserves every ordered whole-packet endpoint answer. -/
theorem query_occurrences {ctx : Context} {family : Family} {origin : Expr} {code : Code}
    {carrier : Type} (formed : Formed ctx family origin code)
    (env : BareEnv ctx carrier) (state : carrier) (endpoint : Nat) :
    (Bank.query (occurrences formed env state) endpoint).map Prod.snd =
      queryDen formed env state endpoint := by
  rw [← Bank.query_map, erase_occurrences, compile_correct]

/-- Formation presentations cannot change a source position's whole packet. -/
theorem evalSite_coherent {ctx : Context} {family : Family} {origin : Expr} {code : Code}
    {carrier : Type} (first second : Formed ctx family origin code)
    (env : BareEnv ctx carrier) (state : carrier) (site : Site code) :
    evalSite first env state site = evalSite second env state site := by
  induction first with
  | empty => cases site
  | emit value =>
      cases second with
      | emit other => cases site; exact eval_coherent value other env state
  | choice left right ihFirst ihSecond =>
      cases second with
      | choice otherFirst otherSecond =>
          cases site with
          | left inner => exact ihFirst otherFirst inner
          | right inner => exact ihSecond otherSecond inner
  | gate child ih =>
      cases second with
      | gate other => cases site with | gate inner => exact ih other inner
  | @joinCaptured children childFormed ih =>
      cases second with
      | joinCaptured other =>
          cases site with
          | captured index inner =>
              exact ih (children.get index) (List.get_mem children index)
                (other (children.get index) (List.get_mem children index)) inner

/-- Each named position evaluates to a whole packet with the declared origin. -/
theorem evalSite_origin {ctx : Context} {family : Family} {origin : Expr} {code : Code}
    {carrier : Type} (formed : Formed ctx family origin code)
    (annotation : Has ctx origin (.read family.domain)) (env : BareEnv ctx carrier)
    (laws : EnvLaws env) (state : carrier) (site : Site code) :
    (evalSite formed env state site).1 =
      cast (domain_interpret family) (evalOperation annotation env state) := by
  apply compile_origin formed annotation env laws state (event := ⟨site.release, evalSite formed env state site⟩)
  rw [← erase_occurrences formed env state]
  exact List.mem_map.mpr ⟨⟨site.release, (site, evalSite formed env state site)⟩,
    List.mem_map.mpr ⟨site, mem_sites site, rfl⟩, rfl⟩

/-- Availability is a release-bounded subtype of the same source positions. -/
def ActiveSite (code : Code) (endpoint : Nat) := {site : Site code // site.release ≤ endpoint}

/-- Clock advancement retains the identical source position. -/
def ActiveSite.include {code : Code} {first second : Nat} (later : first ≤ second)
    (site : ActiveSite code first) : ActiveSite code second :=
  ⟨site.val, Nat.le_trans site.property later⟩

@[simp] theorem ActiveSite.include_site {code : Code} {first second : Nat}
    (later : first ≤ second) (site : ActiveSite code first) :
    (site.include later).val = site.val := rfl

@[simp] theorem ActiveSite.include_id {code : Code} {endpoint : Nat}
    (site : ActiveSite code endpoint) : site.include (Nat.le_refl _) = site := rfl

@[simp] theorem ActiveSite.include_comp {code : Code} {first second third : Nat}
    (firstLater : first ≤ second) (secondLater : second ≤ third)
    (site : ActiveSite code first) :
    (site.include firstLater).include secondLater = site.include (Nat.le_trans firstLater secondLater) := rfl

theorem ActiveSite.include_injective {code : Code} {first second : Nat}
    (later : first ≤ second) : Function.Injective (ActiveSite.include (code := code) later) := by
  intro firstSite secondSite same
  apply Subtype.ext
  exact congrArg (fun site : ActiveSite code second => site.val) same

private theorem query_sublist {α : Type} (bank : Bank α) {first second : Nat}
    (later : first ≤ second) : (Bank.query bank first).Sublist (Bank.query bank second) := by
  induction bank with
  | nil => exact List.Sublist.refl _
  | cons event bank ih =>
      rw [Bank.query_cons, Bank.query_cons]
      by_cases early : event.release ≤ first
      · simp only [if_pos early, if_pos (Nat.le_trans early later)]
        exact ih.cons_cons _
      · rw [if_neg early]
        split
        · exact ih.cons _
        · exact ih

/-- Advancing the logical clock retains the earlier ordered rows as a sublist. -/
theorem query_occurrences_sublist {ctx : Context} {family : Family} {origin : Expr} {code : Code}
    {carrier : Type} (formed : Formed ctx family origin code)
    (env : BareEnv ctx carrier) (state : carrier) {first second : Nat} (later : first ≤ second) :
    (Bank.query (occurrences formed env state) first).Sublist
      (Bank.query (occurrences formed env state) second) :=
  query_sublist _ later

/-- Every released site appears with its exact whole packet, and conversely. -/
theorem mem_query_occurrences {ctx : Context} {family : Family} {origin : Expr} {code : Code}
    {carrier : Type} (formed : Formed ctx family origin code)
    (env : BareEnv ctx carrier) (state : carrier) (endpoint : Nat)
    (site : Site code) (packet : Packet family) :
    (site, packet) ∈ Bank.query (occurrences formed env state) endpoint ↔
      site.release ≤ endpoint ∧ packet = evalSite formed env state site := by
  rw [Bank.mem_query]
  constructor
  · rintro ⟨event, member, released, same⟩
    obtain ⟨other, _, rfl⟩ := List.mem_map.mp member
    cases same
    exact ⟨released, rfl⟩
  · rintro ⟨released, rfl⟩
    exact ⟨⟨site.release, (site, evalSite formed env state site)⟩,
      List.mem_map.mpr ⟨site, mem_sites site, rfl⟩, released, rfl⟩

end Minerva.Affect.DependentCode.Scheduled

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Site' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Site

/-- info: 'Minerva.Affect.DependentCode.Scheduled.sites' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.sites

/-- info: 'Minerva.Affect.DependentCode.Scheduled.Site.release' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.Site.release

/-- info: 'Minerva.Affect.DependentCode.Scheduled.evalSite' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.evalSite

/-- info: 'Minerva.Affect.DependentCode.Scheduled.occurrences' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.occurrences

/-- info: 'Minerva.Affect.DependentCode.Scheduled.mem_sites' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.mem_sites

/-- info: 'Minerva.Affect.DependentCode.Scheduled.sites_nodup' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.sites_nodup

/-- info: 'Minerva.Affect.DependentCode.Scheduled.erase_occurrences' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.erase_occurrences

/-- info: 'Minerva.Affect.DependentCode.Scheduled.query_occurrences' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.query_occurrences

/-- info: 'Minerva.Affect.DependentCode.Scheduled.evalSite_origin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.evalSite_origin

/-- info: 'Minerva.Affect.DependentCode.Scheduled.ActiveSite' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.ActiveSite

/-- info: 'Minerva.Affect.DependentCode.Scheduled.ActiveSite.include' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.ActiveSite.include

/-- info: 'Minerva.Affect.DependentCode.Scheduled.ActiveSite.include_site' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.ActiveSite.include_site

/-- info: 'Minerva.Affect.DependentCode.Scheduled.ActiveSite.include_id' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.ActiveSite.include_id

/-- info: 'Minerva.Affect.DependentCode.Scheduled.ActiveSite.include_comp' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.ActiveSite.include_comp

/-- info: 'Minerva.Affect.DependentCode.Scheduled.ActiveSite.include_injective' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.ActiveSite.include_injective

/-- info: 'Minerva.Affect.DependentCode.Scheduled.query_occurrences_sublist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.query_occurrences_sublist

/-- info: 'Minerva.Affect.DependentCode.Scheduled.mem_query_occurrences' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.mem_query_occurrences

/-- info: 'Minerva.Affect.DependentCode.Scheduled.evalSite_coherent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Scheduled.evalSite_coherent
