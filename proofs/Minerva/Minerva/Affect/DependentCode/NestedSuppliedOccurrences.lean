import Minerva.Affect.DependentCode.NestedOccurrenceComposition
import Minerva.Affect.ScheduleBank.Dependent

/-! Supplied scheduled sources follow the existing finite lexical spine.
Every source and its continuation witnesses are retained before an endpoint is
queried. Compatibility compares complete one-call snapshots at every Nat. -/

namespace Minerva.Affect.DependentCode.Nested

open Minerva.Affect.ScheduleBank
open CategoryTheory MinervaOrder FunctorToTypesSlice RestrictedEvidence
open FutureEvidence Refinement DependentExtension
open scoped Classical

def HeadCompatible {ctx : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} (annotation : Has ctx origin (.read family.domain))
    (prescribed : Scheduled.Formed ctx family origin code) (snapshot : LawfulPackets ctx)
    (actual : Scheduled.Program ctx family origin) : Prop :=
  ∀ endpoint : Nat,
    (queryDen (.call annotation actual.formed .done) snapshot endpoint).toFinset =
      (queryDen (.call annotation prescribed .done) snapshot endpoint).toFinset

/-- The reference source fixes every lexical declaration and continuation. Only
the producer at each actual prefix is independently supplied. -/
inductive Supplied : {ctx : Context} → {code : Code} →
    Formed ctx code → LawfulPackets ctx → Type where
  | done {ctx : Context} (snapshot : LawfulPackets ctx) : Supplied .done snapshot
  | call {ctx : Context} {family : Family} {origin : Expr}
      {code : Scheduled.Code} {continuation : Code}
      (annotation : Has ctx origin (.read family.domain))
      (prescribed : Scheduled.Formed ctx family origin code)
      (body : Formed (ctx ++ [⟨family, origin⟩]) continuation)
      (snapshot : LawfulPackets ctx)
      (actual : Scheduled.Program ctx family origin)
      (compatible : HeadCompatible annotation prescribed snapshot actual)
      (next : (site : Scheduled.Site actual.raw) →
        Supplied body (extendAt annotation actual.formed snapshot site)) :
      Supplied (.call annotation prescribed body) snapshot

def Supplied.Token : {ctx : Context} → {code : Code} → {formed : Formed ctx code} →
    {snapshot : LawfulPackets ctx} → Supplied formed snapshot → Type
  | _, _, _, _, .done _ => Unit
  | _, _, _, _, .call _ _ _ _ actual _ next =>
      (site : Scheduled.Site actual.raw) × (next site).Token

def Supplied.source {ctx : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} {continuation : Code}
    {annotation : Has ctx origin (.read family.domain)}
    {prescribed : Scheduled.Formed ctx family origin code}
    {body : Formed (ctx ++ [⟨family, origin⟩]) continuation} {snapshot : LawfulPackets ctx} :
    Supplied (.call annotation prescribed body) snapshot → Scheduled.Program ctx family origin
  | .call _ _ _ _ actual _ _ => actual

def Supplied.next {ctx : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} {continuation : Code}
    {annotation : Has ctx origin (.read family.domain)}
    {prescribed : Scheduled.Formed ctx family origin code}
    {body : Formed (ctx ++ [⟨family, origin⟩]) continuation} {snapshot : LawfulPackets ctx}
    (supplied : Supplied (.call annotation prescribed body) snapshot)
    (site : Scheduled.Site supplied.source.raw) :
    Supplied body (extendAt annotation supplied.source.formed snapshot site) :=
  match supplied with
  | .call _ _ _ _ _ _ next => next site

def Supplied.headEquiv {ctx : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} {continuation : Code}
    {annotation : Has ctx origin (.read family.domain)}
    {prescribed : Scheduled.Formed ctx family origin code}
    {body : Formed (ctx ++ [⟨family, origin⟩]) continuation} {snapshot : LawfulPackets ctx}
    (supplied : Supplied (.call annotation prescribed body) snapshot) :
    supplied.Token ≃ ((site : Scheduled.Site supplied.source.raw) × (supplied.next site).Token) :=
  match supplied with
  | .call _ _ _ _ _ _ _ => Equiv.refl _

def Supplied.doneEquiv {ctx : Context} {snapshot : LawfulPackets ctx}
    (supplied : Supplied (.done : Formed ctx .done) snapshot) : supplied.Token ≃ Unit :=
  match supplied with
  | .done _ => Equiv.refl _

def Supplied.final : {ctx : Context} → {code : Code} → {formed : Formed ctx code} →
    {snapshot : LawfulPackets ctx} → (supplied : Supplied formed snapshot) →
      supplied.Token → LawfulPackets (code.finalContext ctx)
  | _, _, _, _, .done snapshot, _ => snapshot
  | _, _, _, _, .call _ _ _ _ _ _ next, token => (next token.1).final token.2

def Supplied.release : {ctx : Context} → {code : Code} → {formed : Formed ctx code} →
    {snapshot : LawfulPackets ctx} → (supplied : Supplied formed snapshot) → supplied.Token → Nat
  | _, _, _, _, .done _, _ => 0
  | _, _, _, _, .call _ _ _ _ _ _ next, token =>
      max token.1.release ((next token.1).release token.2)

def Supplied.bank : {ctx : Context} → {code : Code} → {formed : Formed ctx code} →
    {snapshot : LawfulPackets ctx} → (supplied : Supplied formed snapshot) → Bank supplied.Token
  | _, _, _, _, .done _ => [⟨0, ()⟩]
  | _, _, _, _, .call _ _ _ _ actual _ next =>
      Bank.bindSigma (siteBank actual.raw) (fun site => (next site).bank)

def Supplied.take : {ctx : Context} → {code : Code} → {formed : Formed ctx code} →
    {snapshot : LawfulPackets ctx} → (supplied : Supplied formed snapshot) →
      (depth : Nat) → Supplied (formed.prefix depth) snapshot
  | _, _, _, _, .done snapshot, _ => .done snapshot
  | _, _, _, _, .call _ _ _ snapshot _ _ _, 0 => .done snapshot
  | _, _, _, _, .call annotation prescribed body snapshot actual compatible next, depth + 1 =>
      .call annotation prescribed (body.prefix depth) snapshot actual compatible
        (fun site => (next site).take depth)

def Supplied.cut : {ctx : Context} → {code : Code} → {formed : Formed ctx code} →
    {snapshot : LawfulPackets ctx} → (supplied : Supplied formed snapshot) →
      (depth : Nat) → supplied.Token → (supplied.take depth).Token
  | _, _, _, _, .done _, _, _ => ()
  | _, _, _, _, .call _ _ _ _ _ _ _, 0, _ => ()
  | _, _, _, _, .call _ _ _ _ _ _ next, depth + 1, token =>
      ⟨token.1, (next token.1).cut depth token.2⟩

/-- An actual lexical prefix is available by the time its complete token is. -/
theorem Supplied.cut_release_le {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (depth : Nat) (token : supplied.Token) :
    (supplied.take depth).release (supplied.cut depth token) ≤ supplied.release token := by
  induction supplied generalizing depth with
  | done => exact le_rfl
  | call annotation prescribed body snapshot actual compatible next ih =>
      cases depth with
      | zero => exact Nat.zero_le _
      | succ depth => exact max_le_max le_rfl (ih token.1 depth token.2)

def Supplied.prefixSnapshot : {ctx : Context} → {code : Code} → {formed : Formed ctx code} →
    {snapshot : LawfulPackets ctx} → (supplied : Supplied formed snapshot) →
      supplied.Token → (depth : Nat) → LawfulPackets (code.prefixContext ctx depth)
  | _, _, _, _, .done snapshot, _, _ => snapshot
  | _, _, _, _, .call _ _ _ snapshot _ _ _, _, 0 => snapshot
  | _, _, _, _, .call _ _ _ _ _ _ next, token, depth + 1 =>
      (next token.1).prefixSnapshot token.2 depth

theorem Supplied.prefix_final {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (token : supplied.Token) (depth : Nat) :
    cast (congrArg LawfulPackets (code.prefix_finalContext ctx depth))
      ((supplied.take depth).final (supplied.cut depth token)) =
        supplied.prefixSnapshot token depth := by
  induction supplied generalizing depth with
  | done => rfl
  | call annotation prescribed body snapshot actual compatible next ih =>
      cases depth with
      | zero => rfl
      | succ depth => exact ih token.1 token.2 depth

section Head

variable {ctx : Context} {family : Family} {origin : Expr}
  {code : Scheduled.Code} {continuation : Code}
  {annotation : Has ctx origin (.read family.domain)}
  {prescribed : Scheduled.Formed ctx family origin code}
  {body : Formed (ctx ++ [⟨family, origin⟩]) continuation} {snapshot : LawfulPackets ctx}

theorem Supplied.head_bank (supplied : Supplied (.call annotation prescribed body) snapshot) :
    Bank.map supplied.headEquiv supplied.bank =
      Bank.bindSigma (siteBank supplied.source.raw) (fun site => (supplied.next site).bank) := by
  cases supplied with
  | call => exact Bank.map_id _

theorem Supplied.head_final (supplied : Supplied (.call annotation prescribed body) snapshot)
    (token : supplied.Token) :
    supplied.final token =
      (supplied.next (supplied.headEquiv token).1).final (supplied.headEquiv token).2 := by
  cases supplied
  rfl

theorem Supplied.head_release (supplied : Supplied (.call annotation prescribed body) snapshot)
    (token : supplied.Token) :
    supplied.release token = max (supplied.headEquiv token).1.release
      ((supplied.next (supplied.headEquiv token).1).release (supplied.headEquiv token).2) := by
  cases supplied
  rfl

theorem Supplied.head_prefix (supplied : Supplied (.call annotation prescribed body) snapshot)
    (token : supplied.Token) (depth : Nat) :
    supplied.prefixSnapshot token (depth + 1) =
      (supplied.next (supplied.headEquiv token).1).prefixSnapshot (supplied.headEquiv token).2 depth := by
  cases supplied
  rfl

end Head

theorem Supplied.done_bank {ctx : Context} {snapshot : LawfulPackets ctx}
    (supplied : Supplied (.done : Formed ctx .done) snapshot) :
    Bank.map supplied.doneEquiv supplied.bank = [⟨0, ()⟩] := by
  cases supplied
  rfl

theorem Supplied.done_final {ctx : Context} {snapshot : LawfulPackets ctx}
    (supplied : Supplied (.done : Formed ctx .done) snapshot) (token : supplied.Token) :
    supplied.final token = snapshot := by
  cases supplied
  rfl

theorem Supplied.done_release {ctx : Context} {snapshot : LawfulPackets ctx}
    (supplied : Supplied (.done : Formed ctx .done) snapshot) (token : supplied.Token) :
    supplied.release token = 0 := by
  cases supplied
  rfl

theorem Supplied.prefix_zero {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot) (token : supplied.Token) :
    cast (congrArg LawfulPackets (code.prefixContext_zero ctx))
      (supplied.prefixSnapshot token 0) = snapshot := by
  cases supplied <;> rfl

theorem Supplied.final_root {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot) (token : supplied.Token) :
    (supplied.final token).root = snapshot.root := by
  induction supplied with
  | done => rfl
  | call annotation prescribed body snapshot actual compatible next ih =>
      exact (ih token.1 token.2).trans rfl

theorem Supplied.prefix_root {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (token : supplied.Token) (depth : Nat) :
    (supplied.prefixSnapshot token depth).root = snapshot.root := by
  induction supplied generalizing depth with
  | done => rfl
  | call annotation prescribed body snapshot actual compatible next ih =>
      cases depth with
      | zero => rfl
      | succ depth => exact (ih token.1 token.2 depth).trans rfl

private theorem site_mem_query {code : Scheduled.Code} (site : Scheduled.Site code) (endpoint : Nat) :
    site ∈ (siteBank code).query endpoint ↔ site.release ≤ endpoint := by
  constructor
  · intro member
    obtain ⟨event, retained, released, same⟩ := Bank.mem_query.mp member
    obtain ⟨original, _, rfl⟩ := List.mem_map.mp retained
    change original = site at same
    cases same
    exact released
  · intro released
    exact Bank.mem_query.mpr ⟨⟨site.release, site⟩,
      List.mem_map.mpr ⟨site, Scheduled.mem_sites site, rfl⟩, released, rfl⟩

/-- Every supplied structural path is retained, and its release is exactly the
maximum over its selected lexical ancestors. -/
theorem Supplied.mem_query_iff {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    (token : supplied.Token) (endpoint : Nat) :
    token ∈ supplied.bank.query endpoint ↔ supplied.release token ≤ endpoint := by
  induction supplied with
  | done =>
      cases token
      simp only [Supplied.bank, Supplied.release, Bank.query_cons, Nat.zero_le,
        ite_true, Bank.query_nil, List.mem_cons, List.not_mem_nil, or_false]
  | call annotation prescribed body snapshot actual compatible next ih =>
      rcases token with ⟨site, tail⟩
      change (⟨site, tail⟩ : (site : Scheduled.Site actual.raw) × (next site).Token) ∈
        (Bank.bindSigma (siteBank actual.raw) (fun site => (next site).bank)).query endpoint ↔
          max site.release ((next site).release tail) ≤ endpoint
      rw [Bank.query_bindSigma, Nat.max_le]
      constructor
      · intro member
        obtain ⟨parent, outer, returned⟩ := List.mem_flatMap.mp member
        obtain ⟨child, inner, same⟩ := List.mem_map.mp returned
        have parents := congrArg Sigma.fst same
        cases parents
        have children := eq_of_heq (Sigma.mk.inj same).2
        cases children
        exact ⟨(site_mem_query site endpoint).mp outer, (ih site tail).mp inner⟩
      · rintro ⟨outer, inner⟩
        exact List.mem_flatMap.mpr ⟨site, (site_mem_query site endpoint).mpr outer,
          List.mem_map.mpr ⟨tail, (ih site tail).mpr inner, rfl⟩⟩

theorem Supplied.mem_query {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot) (token : supplied.Token) :
    token ∈ supplied.bank.query (supplied.release token) :=
  (supplied.mem_query_iff token _).mpr (Nat.le_refl _)

theorem query_call {ctx : Context} {family : Family} {origin : Expr}
    {source : Scheduled.Code} {continuation : Code}
    (annotation : Has ctx origin (.read family.domain))
    (producer : Scheduled.Formed ctx family origin source)
    (body : Formed (ctx ++ [⟨family, origin⟩]) continuation)
    (snapshot : LawfulPackets ctx) (endpoint : Nat) :
    queryDen (.call annotation producer body) snapshot endpoint =
      (queryDen (.call annotation producer .done) snapshot endpoint).flatMap
        (fun current => queryDen body current endpoint) := by
  rw [← query_one_call annotation producer snapshot endpoint, List.flatMap_map]
  rw [queryDen, ← query_siteBank_children annotation producer snapshot endpoint, List.flatMap_map]
  rfl

private theorem flatMap_support {A B : Type} (first second : List A) (f : A → List B)
    (same : first.toFinset = second.toFinset) :
    (first.flatMap f).toFinset = (second.flatMap f).toFinset := by
  apply List.toFinset.ext
  intro value
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨a, member, answer⟩
    exact ⟨a, (List.toFinset.ext_iff.mp same a).mp member, answer⟩
  · rintro ⟨a, member, answer⟩
    exact ⟨a, (List.toFinset.ext_iff.mp same a).mpr member, answer⟩

private theorem flatMap_support_pointwise {A B : Type} (values : List A) (f g : A → List B)
    (same : ∀ a, (f a).toFinset = (g a).toFinset) :
    (values.flatMap f).toFinset = (values.flatMap g).toFinset := by
  apply List.toFinset.ext
  intro value
  simp only [List.mem_flatMap]
  constructor
  · rintro ⟨a, member, answer⟩
    exact ⟨a, member, (List.toFinset.ext_iff.mp (same a) value).mp answer⟩
  · rintro ⟨a, member, answer⟩
    exact ⟨a, member, (List.toFinset.ext_iff.mp (same a) value).mpr answer⟩

/-- Local complete-profile compatibility composes over every actual prefix.
The full prescribed suffix equality is derived, not stored in the witness. -/
theorem Supplied.compatible_support {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot) (endpoint : Nat) :
    (((supplied.bank).query endpoint).map supplied.final).toFinset =
      (queryDen formed snapshot endpoint).toFinset := by
  induction supplied with
  | done =>
      simp only [Supplied.bank, Bank.query_cons, Nat.zero_le, ite_true,
        Bank.query_nil, List.map_cons, List.map_nil, Supplied.final, queryDen]
  | call annotation prescribed body snapshot actual compatible next ih =>
      change (((Bank.bindSigma (siteBank actual.raw) (fun site => (next site).bank)).query endpoint).map
        (fun token => (next token.1).final token.2)).toFinset = _
      rw [Bank.query_bindSigma, List.map_flatMap]
      simp only [List.map_map]
      change (((siteBank actual.raw).query endpoint).flatMap (fun site =>
        ((next site).bank.query endpoint).map (next site).final)).toFinset = _
      rw [flatMap_support_pointwise _ _ _ (fun site => ih site)]
      have source := query_one_call annotation actual.formed snapshot endpoint
      have actualPrefix :
          (((siteBank actual.raw).query endpoint).flatMap (fun site =>
            queryDen body (extendAt annotation actual.formed snapshot site) endpoint)) =
          (queryDen (.call annotation actual.formed .done) snapshot endpoint).flatMap
            (fun current => queryDen body current endpoint) := by
        rw [← source, List.flatMap_map]
      rw [actualPrefix]
      exact (flatMap_support _ _ (fun current => queryDen body current endpoint)
        (compatible endpoint)).trans
          (congrArg List.toFinset (query_call annotation prescribed body snapshot endpoint).symm)

/-- The canonical witness retains exactly the scheduled producer already
present in each admitted body, including its formation evidence. -/
def Supplied.canonical : {ctx : Context} → {code : Code} →
    (formed : Formed ctx code) → (snapshot : LawfulPackets ctx) → Supplied formed snapshot
  | _, _, .done, snapshot => .done snapshot
  | _, _, .call annotation prescribed body, snapshot =>
      .call annotation prescribed body snapshot
        ⟨_, snapshot.formed, annotation, prescribed⟩ (fun _ => rfl)
        (fun site => Supplied.canonical body (extendAt annotation prescribed snapshot site))

def Supplied.canonicalEquiv : {ctx : Context} → {code : Code} →
    (formed : Formed ctx code) → (snapshot : LawfulPackets ctx) →
      Trace code ≃ (Supplied.canonical formed snapshot).Token
  | _, _, .done, _ => Equiv.refl Unit
  | _, _, .call annotation prescribed body, snapshot =>
      { toFun := fun trace => ⟨trace.1,
          Supplied.canonicalEquiv body (extendAt annotation prescribed snapshot trace.1) trace.2⟩
        invFun := fun token => ⟨token.1,
          (Supplied.canonicalEquiv body (extendAt annotation prescribed snapshot token.1)).symm token.2⟩
        left_inv := fun trace => congrArg (Prod.mk trace.1)
          ((Supplied.canonicalEquiv body (extendAt annotation prescribed snapshot trace.1)).symm_apply_apply trace.2)
        right_inv := fun token => Sigma.ext rfl (heq_of_eq
          ((Supplied.canonicalEquiv body (extendAt annotation prescribed snapshot token.1)).apply_symm_apply token.2)) }

theorem Supplied.canonical_final {ctx : Context} {code : Code} (formed : Formed ctx code)
    (snapshot : LawfulPackets ctx) (trace : Trace code) :
    (Supplied.canonical formed snapshot).final (Supplied.canonicalEquiv formed snapshot trace) =
      trace.final formed snapshot := by
  induction formed with
  | done => rfl
  | call annotation prescribed body ih =>
      exact ih (extendAt annotation prescribed snapshot trace.1) trace.2

theorem Supplied.canonical_release {ctx : Context} {code : Code} (formed : Formed ctx code)
    (snapshot : LawfulPackets ctx) (trace : Trace code) :
    (Supplied.canonical formed snapshot).release (Supplied.canonicalEquiv formed snapshot trace) =
      trace.release := by
  induction formed with
  | done => rfl
  | call annotation prescribed body ih =>
      exact congrArg (max trace.1.release)
        (ih (extendAt annotation prescribed snapshot trace.1) trace.2)

theorem Supplied.canonical_prefix {ctx : Context} {code : Code} (formed : Formed ctx code)
    (snapshot : LawfulPackets ctx) (trace : Trace code) (depth : Nat) :
    (Supplied.canonical formed snapshot).prefixSnapshot
        (Supplied.canonicalEquiv formed snapshot trace) depth =
      trace.prefixSnapshot formed snapshot depth := by
  induction formed generalizing depth with
  | done => rfl
  | call annotation prescribed body ih =>
      cases depth with
      | zero => rfl
      | succ depth => exact ih (extendAt annotation prescribed snapshot trace.1) trace.2 depth

theorem Supplied.canonical_bank {ctx : Context} {code : Code} (formed : Formed ctx code)
    (snapshot : LawfulPackets ctx) :
    Bank.map (Supplied.canonicalEquiv formed snapshot) (traceBank code) =
      (Supplied.canonical formed snapshot).bank := by
  induction formed with
  | done => rfl
  | @call current family origin source continuation annotation prescribed body ih =>
      rw [traceBank_call]
      change Bank.map _ ((Scheduled.sites source).flatMap _) = _
      simp only [Bank.map, List.map_flatMap, Bank.raiseTime, List.map_map]
      change _ = Bank.bindSigma (siteBank source) (fun site =>
        (Supplied.canonical body (extendAt annotation prescribed snapshot site)).bank)
      unfold Bank.bindSigma Bank.flatten siteBank Bank.map
      simp only [List.flatMap_map, List.map_map, Function.comp_def]
      apply List.flatMap_congr
      intro site _
      rw [← ih (extendAt annotation prescribed snapshot site)]
      dsimp only [Trace, Supplied.canonicalEquiv]
      simp only [Bank.raiseTime, Bank.map, List.map_map]
      rfl

theorem Supplied.canonical_erasure {ctx : Context} {code : Code} (formed : Formed ctx code)
    (snapshot : LawfulPackets ctx) :
    Bank.map (Supplied.canonical formed snapshot).final (Supplied.canonical formed snapshot).bank =
      compile formed snapshot := by
  rw [← Supplied.canonical_bank, Bank.map_map]
  have functions : (Supplied.canonical formed snapshot).final ∘ Supplied.canonicalEquiv formed snapshot =
      Trace.final formed snapshot := funext (Supplied.canonical_final formed snapshot)
  rw [functions, erase_traceBank]

theorem Supplied.canonical_query {ctx : Context} {code : Code} (formed : Formed ctx code)
    (snapshot : LawfulPackets ctx) (endpoint : Nat) :
    (((Supplied.canonical formed snapshot).bank).query endpoint).map
        (Supplied.canonical formed snapshot).final = queryDen formed snapshot endpoint := by
  rw [← Bank.query_map, Supplied.canonical_erasure, compile_correct]

/-- Interpret the actual supplied bank in the existing complete future profile.
Its values are the whole final snapshots, with no additional query mask. -/
noncomputable def Supplied.behavior {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    {C : Type} [Category C] (clock : C ⥤ Nat) {A : C ⥤ Type} (outer : Formation.Tail A)
    (x : (totalFunctor outer.context).Elements) :
    Behavior (snapshotValues (code.finalContext ctx) outer) x := by
  refine ⟨fun {y} _ => ((Bank.map supplied.final supplied.bank).query (clock.obj y.1)).toFinset, ?_⟩
  intro y z f g value member
  exact List.mem_toFinset.mpr
    (Bank.query_mono (Bank.map supplied.final supplied.bank) (leOfHom (clock.map g.val))
      (List.mem_toFinset.mp member))

/-- Full profile equality holds in the actual current signed context, at every
outgoing arrow. Order and parent data remain in the supplied witness. -/
theorem Supplied.complete_profile {ctx : Context} {code : Code} {formed : Formed ctx code}
    {snapshot : LawfulPackets ctx} (supplied : Supplied formed snapshot)
    {C : Type} [Category C] (clock : C ⥤ Nat) {A : C ⥤ Type} (outer : Formation.Tail A)
    (x : (totalFunctor outer.context).Elements) :
    supplied.behavior clock outer x = (signed formed clock outer).map.app x snapshot := by
  apply Behavior.ext
  intro y arrow
  rw [signed_future]
  change ((Bank.map supplied.final supplied.bank).query (clock.obj y.1)).toFinset = _
  rw [Bank.query_map]
  exact supplied.compatible_support _

/-- The previous two-call boundary is an exact instance, with its original
outer producer and independently supplied inner producer records retained. -/
def Supplied.ofInnerTable {ctx : Context} {outerFamily innerFamily : Family}
    {outerOrigin innerOrigin : Expr} {outerCode innerCode : Scheduled.Code}
    {outerAnnotation : Has ctx outerOrigin (.read outerFamily.domain)}
    {outerProducer : Scheduled.Formed ctx outerFamily outerOrigin outerCode}
    {innerAnnotation : Has (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerOrigin (.read innerFamily.domain)}
    {prescribed : Scheduled.Formed (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerFamily innerOrigin innerCode}
    {snapshot : LawfulPackets ctx}
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot) :
    Supplied (.call outerAnnotation outerProducer (.call innerAnnotation prescribed .done)) snapshot :=
  .call outerAnnotation outerProducer (.call innerAnnotation prescribed .done) snapshot
    ⟨outerCode, snapshot.formed, outerAnnotation, outerProducer⟩ (fun _ => rfl)
    (fun site => .call innerAnnotation prescribed .done
      (extendAt outerAnnotation outerProducer snapshot site) (table.source site) (table.compatible site)
      (fun inner => .done (extendAt innerAnnotation (table.source site).formed
        (extendAt outerAnnotation outerProducer snapshot site) inner)))

section InnerTableEmbedding

variable {ctx : Context} {outerFamily innerFamily : Family} {outerOrigin innerOrigin : Expr}
  {outerCode innerCode : Scheduled.Code}
  {outerAnnotation : Has ctx outerOrigin (.read outerFamily.domain)}
  {outerProducer : Scheduled.Formed ctx outerFamily outerOrigin outerCode}
  {innerAnnotation : Has (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerOrigin (.read innerFamily.domain)}
  {prescribed : Scheduled.Formed (ctx ++ [⟨outerFamily, outerOrigin⟩]) innerFamily innerOrigin innerCode}
  {snapshot : LawfulPackets ctx}

def Supplied.innerTableEquiv
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot) :
    table.Trace ≃ (Supplied.ofInnerTable table).Token where
  toFun trace := ⟨trace.1, trace.2, ()⟩
  invFun token := ⟨token.1, token.2.1⟩
  left_inv _ := rfl
  right_inv token := by
    rcases token with ⟨outer, inner, ⟨⟩⟩
    rfl

theorem Supplied.innerTable_final
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (trace : table.Trace) :
    (Supplied.ofInnerTable table).final (Supplied.innerTableEquiv table trace) = table.final trace := rfl

theorem Supplied.innerTable_release
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (trace : table.Trace) :
    (Supplied.ofInnerTable table).release (Supplied.innerTableEquiv table trace) = table.release trace := by
  exact congrArg (max trace.1.release) (Nat.max_zero trace.2.release)

theorem Supplied.innerTable_parent
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (trace : table.Trace) :
    ((Supplied.ofInnerTable table).cut 1 (Supplied.innerTableEquiv table trace)).1 =
      table.parent trace := rfl

theorem Supplied.innerTable_prefix
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (trace : table.Trace) :
    (Supplied.ofInnerTable table).prefixSnapshot (Supplied.innerTableEquiv table trace) 1 =
      extendAt outerAnnotation outerProducer snapshot trace.1 := rfl

theorem Supplied.innerTable_prefix_final
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot)
    (trace : table.Trace) :
    (Supplied.ofInnerTable table).prefixSnapshot (Supplied.innerTableEquiv table trace) 2 =
      table.final trace := rfl

theorem Supplied.innerTable_bank
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot) :
    Bank.map (Supplied.innerTableEquiv table) table.bank = (Supplied.ofInnerTable table).bank := by
  change Bank.map (fun trace : table.Trace =>
      (⟨trace.1, ⟨trace.2, ()⟩⟩ : (Supplied.ofInnerTable table).Token))
      (Bank.bindSigma (siteBank outerCode) (fun site => siteBank (table.source site).raw)) =
    Bank.bindSigma (siteBank outerCode) (fun site =>
      Bank.bindSigma (siteBank (table.source site).raw) (fun _ => [⟨0, ()⟩]))
  exact (Bank.map_bindSigma
    (D := fun site : Scheduled.Site outerCode => Sigma (fun _ : Scheduled.Site (table.source site).raw => Unit))
    (fun _ inner => ⟨inner, ()⟩)
    (siteBank outerCode) (fun site => siteBank (table.source site).raw)).trans
      (congrArg (Bank.bindSigma (siteBank outerCode))
        (funext fun site => (Bank.bindSigma_singleton
          (siteBank (table.source site).raw) (fun _ => ())).symm))

theorem Supplied.innerTable_query
    (table : InnerTable outerAnnotation outerProducer innerAnnotation prescribed snapshot) (endpoint : Nat) :
    (table.bank.query endpoint).map (Supplied.innerTableEquiv table) =
      ((Supplied.ofInnerTable table).bank).query endpoint := by
  rw [← Bank.query_map, Supplied.innerTable_bank]

end InnerTableEmbedding

end Minerva.Affect.DependentCode.Nested

/-- info: 'Minerva.Affect.DependentCode.Nested.HeadCompatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.HeadCompatible

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.Token' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.Token

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.source

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.next

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.headEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.headEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.doneEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.doneEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.final

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.release

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.bank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.bank

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.take' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.take

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.cut

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.cut_release_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.cut_release_le

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.prefixSnapshot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.prefixSnapshot

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.prefix_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.prefix_final

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.head_bank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.head_bank

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.head_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.head_final

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.head_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.head_release

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.head_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.head_prefix

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.done_bank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.done_bank

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.done_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.done_final

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.done_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.done_release

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.prefix_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.prefix_zero

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.final_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.final_root

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.prefix_root' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.prefix_root

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.mem_query_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.mem_query_iff

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.mem_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.mem_query

/-- info: 'Minerva.Affect.DependentCode.Nested.query_call' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.query_call

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.compatible_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.compatible_support

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.canonical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.canonical

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.canonicalEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.canonicalEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.canonical_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.canonical_final

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.canonical_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.canonical_release

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.canonical_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.canonical_prefix

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.canonical_bank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.canonical_bank

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.canonical_erasure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.canonical_erasure

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.canonical_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.canonical_query

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.behavior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.behavior

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.complete_profile' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.complete_profile

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.ofInnerTable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.ofInnerTable

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.innerTableEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.innerTableEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.innerTable_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.innerTable_final

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.innerTable_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.innerTable_release

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.innerTable_parent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.innerTable_parent

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.innerTable_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.innerTable_prefix

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.innerTable_prefix_final' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.innerTable_prefix_final

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.innerTable_bank' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.innerTable_bank

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.innerTable_query' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.innerTable_query
