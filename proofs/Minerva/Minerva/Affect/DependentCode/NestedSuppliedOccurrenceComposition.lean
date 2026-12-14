import Minerva.Affect.DependentCode.NestedSuppliedOccurrences

/-! The two actual three-stage traversals are compared before erasure. The
dependent associator moves every lexical parent reference; binary grouping
adds no call and does not select a different supplied producer. -/

namespace Minerva.Affect.DependentCode.Nested

open Minerva.Affect.ScheduleBank

private theorem head_final_symm {ctx : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} {continuation : Code}
    {annotation : Has ctx origin (.read family.domain)}
    {prescribed : Scheduled.Formed ctx family origin code}
    {body : Formed (ctx ++ [⟨family, origin⟩]) continuation} {snapshot : LawfulPackets ctx}
    (supplied : Supplied (.call annotation prescribed body) snapshot)
    (site : Scheduled.Site supplied.source.raw) (tail : (supplied.next site).Token) :
    supplied.final (supplied.headEquiv.symm ⟨site, tail⟩) = (supplied.next site).final tail := by
  rw [supplied.head_final, supplied.headEquiv.apply_symm_apply]

private theorem head_release_symm {ctx : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} {continuation : Code}
    {annotation : Has ctx origin (.read family.domain)}
    {prescribed : Scheduled.Formed ctx family origin code}
    {body : Formed (ctx ++ [⟨family, origin⟩]) continuation} {snapshot : LawfulPackets ctx}
    (supplied : Supplied (.call annotation prescribed body) snapshot)
    (site : Scheduled.Site supplied.source.raw) (tail : (supplied.next site).Token) :
    supplied.release (supplied.headEquiv.symm ⟨site, tail⟩) =
      max site.release ((supplied.next site).release tail) := by
  rw [supplied.head_release, supplied.headEquiv.apply_symm_apply]

private theorem head_prefix_symm {ctx : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} {continuation : Code}
    {annotation : Has ctx origin (.read family.domain)}
    {prescribed : Scheduled.Formed ctx family origin code}
    {body : Formed (ctx ++ [⟨family, origin⟩]) continuation} {snapshot : LawfulPackets ctx}
    (supplied : Supplied (.call annotation prescribed body) snapshot)
    (site : Scheduled.Site supplied.source.raw) (tail : (supplied.next site).Token) (depth : Nat) :
    supplied.prefixSnapshot (supplied.headEquiv.symm ⟨site, tail⟩) (depth + 1) =
      (supplied.next site).prefixSnapshot tail depth := by
  rw [supplied.head_prefix, supplied.headEquiv.apply_symm_apply]

def Supplied.lastEquiv {ctx : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} {annotation : Has ctx origin (.read family.domain)}
    {prescribed : Scheduled.Formed ctx family origin code} {snapshot : LawfulPackets ctx}
    (supplied : Supplied (.call annotation prescribed .done) snapshot) :
    Scheduled.Site supplied.source.raw ≃ supplied.Token where
  toFun site := supplied.headEquiv.symm ⟨site, (supplied.next site).doneEquiv.symm ()⟩
  invFun token := (supplied.headEquiv token).1
  left_inv site := congrArg Sigma.fst (supplied.headEquiv.apply_symm_apply _)
  right_inv token := by
    apply supplied.headEquiv.injective
    rw [supplied.headEquiv.apply_symm_apply]
    have same : (supplied.next (supplied.headEquiv token).1).doneEquiv.symm () =
        (supplied.headEquiv token).2 :=
      (supplied.next (supplied.headEquiv token).1).doneEquiv.injective (Subsingleton.elim _ _)
    exact congrArg (Sigma.mk (supplied.headEquiv token).1) same

theorem Supplied.last_bank {ctx : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} {annotation : Has ctx origin (.read family.domain)}
    {prescribed : Scheduled.Formed ctx family origin code} {snapshot : LawfulPackets ctx}
    (supplied : Supplied (.call annotation prescribed .done) snapshot) :
    Bank.map supplied.lastEquiv (siteBank supplied.source.raw) = supplied.bank := by
  cases supplied with
  | call annotation prescribed body snapshot actual compatible next =>
      have singles : ∀ site, (next site).bank = [⟨0, (next site).doneEquiv.symm ()⟩] := by
        intro site
        cases next site
        rfl
      change Bank.map (fun site => (⟨site, (next site).doneEquiv.symm ()⟩ :
        (site : Scheduled.Site actual.raw) × (next site).Token)) (siteBank actual.raw) =
          Bank.bindSigma (siteBank actual.raw) (fun site => (next site).bank)
      exact (Bank.bindSigma_singleton (siteBank actual.raw)
        (fun site => (next site).doneEquiv.symm ())).symm.trans
          (congrArg (Bank.bindSigma (siteBank actual.raw)) (funext singles).symm)

theorem Supplied.last_final {ctx : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} {annotation : Has ctx origin (.read family.domain)}
    {prescribed : Scheduled.Formed ctx family origin code} {snapshot : LawfulPackets ctx}
    (supplied : Supplied (.call annotation prescribed .done) snapshot)
    (site : Scheduled.Site supplied.source.raw) :
    supplied.final (supplied.lastEquiv site) =
      extendAt annotation supplied.source.formed snapshot site := by
  change supplied.final (supplied.headEquiv.symm ⟨site, _⟩) = _
  rw [head_final_symm, Supplied.done_final]

theorem Supplied.last_release {ctx : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} {annotation : Has ctx origin (.read family.domain)}
    {prescribed : Scheduled.Formed ctx family origin code} {snapshot : LawfulPackets ctx}
    (supplied : Supplied (.call annotation prescribed .done) snapshot)
    (site : Scheduled.Site supplied.source.raw) :
    supplied.release (supplied.lastEquiv site) = site.release := by
  change supplied.release (supplied.headEquiv.symm ⟨site, _⟩) = _
  rw [head_release_symm, Supplied.done_release, Nat.max_zero]

theorem Supplied.last_prefix {ctx : Context} {family : Family} {origin : Expr}
    {code : Scheduled.Code} {annotation : Has ctx origin (.read family.domain)}
    {prescribed : Scheduled.Formed ctx family origin code} {snapshot : LawfulPackets ctx}
    (supplied : Supplied (.call annotation prescribed .done) snapshot)
    (site : Scheduled.Site supplied.source.raw) :
    supplied.prefixSnapshot (supplied.lastEquiv site) 1 =
      extendAt annotation supplied.source.formed snapshot site := by
  change supplied.prefixSnapshot (supplied.headEquiv.symm ⟨site, _⟩) (0 + 1) = _
  rw [head_prefix_symm]
  exact (supplied.next site).prefix_zero _

namespace Three

variable {ctx : Context} {firstFamily secondFamily thirdFamily : Family}
  {firstOrigin secondOrigin thirdOrigin : Expr}
  {firstCode secondCode thirdCode : Scheduled.Code}
  {firstAnnotation : Has ctx firstOrigin (.read firstFamily.domain)}
  {firstProducer : Scheduled.Formed ctx firstFamily firstOrigin firstCode}
  {secondAnnotation : Has (ctx ++ [⟨firstFamily, firstOrigin⟩]) secondOrigin (.read secondFamily.domain)}
  {secondProducer : Scheduled.Formed (ctx ++ [⟨firstFamily, firstOrigin⟩]) secondFamily secondOrigin secondCode}
  {thirdAnnotation : Has ((ctx ++ [⟨firstFamily, firstOrigin⟩]) ++ [⟨secondFamily, secondOrigin⟩])
    thirdOrigin (.read thirdFamily.domain)}
  {thirdProducer : Scheduled.Formed ((ctx ++ [⟨firstFamily, firstOrigin⟩]) ++ [⟨secondFamily, secondOrigin⟩])
    thirdFamily thirdOrigin thirdCode}
  {snapshot : LawfulPackets ctx}

variable (supplied : Supplied (.call firstAnnotation firstProducer
  (.call secondAnnotation secondProducer (.call thirdAnnotation thirdProducer .done))) snapshot)

abbrev Outer := Scheduled.Site supplied.source.raw
abbrev Middle (outer : Outer supplied) := Scheduled.Site (supplied.next outer).source.raw
abbrev Inner (pair : (outer : Outer supplied) × Middle supplied outer) :=
  Scheduled.Site ((supplied.next pair.1).next pair.2).source.raw

abbrev Left := (pair : (outer : Outer supplied) × Middle supplied outer) × Inner supplied pair
abbrev Right := (outer : Outer supplied) × (middle : Middle supplied outer) × Inner supplied ⟨outer, middle⟩

def leftBank : Bank (Left supplied) :=
  Bank.bindSigma (Bank.bindSigma (siteBank supplied.source.raw)
    (fun outer => siteBank (supplied.next outer).source.raw))
    (fun pair => siteBank ((supplied.next pair.1).next pair.2).source.raw)

def rightBank : Bank (Right supplied) :=
  Bank.bindSigma (siteBank supplied.source.raw) (fun outer =>
    Bank.bindSigma (siteBank (supplied.next outer).source.raw)
      (fun middle => siteBank ((supplied.next outer).next middle).source.raw))

def associate : Left supplied ≃ Right supplied := Bank.associate

/-- These are the two traversals, with each selected third source fixed before
querying; no final-value or support comparison is used to select it. -/
theorem associate_bank : Bank.map (associate supplied) (leftBank supplied) = rightBank supplied :=
  Bank.bindSigma_assoc _ _ _

def tokenEquiv : Right supplied ≃ supplied.Token :=
  (Equiv.sigmaCongrRight (fun outer =>
    (Equiv.sigmaCongrRight (fun middle => ((supplied.next outer).next middle).lastEquiv)).trans
      (supplied.next outer).headEquiv.symm)).trans supplied.headEquiv.symm

theorem token_bank : Bank.map (tokenEquiv supplied) (rightBank supplied) = supplied.bank := by
  have second : ∀ outer,
      Bank.map
          ((Equiv.sigmaCongrRight (fun middle => ((supplied.next outer).next middle).lastEquiv)).trans
            (supplied.next outer).headEquiv.symm)
          (Bank.bindSigma (siteBank (supplied.next outer).source.raw)
            (fun middle => siteBank ((supplied.next outer).next middle).source.raw)) =
        (supplied.next outer).bank := by
    intro outer
    have natural := Bank.bindSigma_naturality id
      (fun middle => ((supplied.next outer).next middle).lastEquiv)
      (siteBank (supplied.next outer).source.raw)
      (fun middle => siteBank ((supplied.next outer).next middle).source.raw)
      (fun middle => ((supplied.next outer).next middle).bank)
      (fun middle => ((supplied.next outer).next middle).last_bank)
    rw [Bank.map_id] at natural
    have compared := congrArg (Bank.map (supplied.next outer).headEquiv.symm) natural
    rw [Bank.map_map, ← (supplied.next outer).head_bank, Bank.map_map] at compared
    have identity : (supplied.next outer).headEquiv.symm ∘ (supplied.next outer).headEquiv = id :=
      funext (supplied.next outer).headEquiv.symm_apply_apply
    rw [identity, Bank.map_id] at compared
    exact compared
  have natural := Bank.bindSigma_naturality id
    (fun outer => ((Equiv.sigmaCongrRight
      (fun middle => ((supplied.next outer).next middle).lastEquiv)).trans
        (supplied.next outer).headEquiv.symm))
    (siteBank supplied.source.raw)
    (fun outer => Bank.bindSigma (siteBank (supplied.next outer).source.raw)
      (fun middle => siteBank ((supplied.next outer).next middle).source.raw))
    (fun outer => (supplied.next outer).bank) second
  rw [Bank.map_id] at natural
  have compared := congrArg (Bank.map supplied.headEquiv.symm) natural
  rw [Bank.map_map, ← supplied.head_bank, Bank.map_map] at compared
  have identity : supplied.headEquiv.symm ∘ supplied.headEquiv = id :=
    funext supplied.headEquiv.symm_apply_apply
  rw [identity, Bank.map_id] at compared
  exact compared

def leftTokenEquiv : Left supplied ≃ supplied.Token := (associate supplied).trans (tokenEquiv supplied)

theorem left_token_bank : Bank.map (leftTokenEquiv supplied) (leftBank supplied) = supplied.bank := by
  change Bank.map ((tokenEquiv supplied) ∘ associate supplied) (leftBank supplied) = _
  rw [← Bank.map_map, associate_bank, token_bank]

def outerPrefix (trace : Right supplied) :=
  extendAt firstAnnotation supplied.source.formed snapshot trace.1

def middlePrefix (trace : Right supplied) :=
  extendAt secondAnnotation (supplied.next trace.1).source.formed (outerPrefix supplied trace) trace.2.1

def finalPrefix (trace : Right supplied) :=
  extendAt thirdAnnotation ((supplied.next trace.1).next trace.2.1).source.formed
    (middlePrefix supplied trace) trace.2.2

theorem token_final (trace : Right supplied) :
    supplied.final (tokenEquiv supplied trace) = finalPrefix supplied trace := by
  change supplied.final (supplied.headEquiv.symm ⟨trace.1,
    (supplied.next trace.1).headEquiv.symm ⟨trace.2.1,
      ((supplied.next trace.1).next trace.2.1).lastEquiv trace.2.2⟩⟩) = _
  rw [head_final_symm, head_final_symm, Supplied.last_final]
  rfl

theorem token_prefix_zero (trace : Right supplied) :
    supplied.prefixSnapshot (tokenEquiv supplied trace) 0 = snapshot :=
  supplied.prefix_zero _

theorem token_prefix_one (trace : Right supplied) :
    supplied.prefixSnapshot (tokenEquiv supplied trace) 1 = outerPrefix supplied trace := by
  change supplied.prefixSnapshot (supplied.headEquiv.symm ⟨trace.1, _⟩) (0 + 1) = _
  rw [head_prefix_symm]
  exact (supplied.next trace.1).prefix_zero _

theorem token_prefix_two (trace : Right supplied) :
    supplied.prefixSnapshot (tokenEquiv supplied trace) 2 = middlePrefix supplied trace := by
  change supplied.prefixSnapshot (supplied.headEquiv.symm ⟨trace.1,
    (supplied.next trace.1).headEquiv.symm ⟨trace.2.1, _⟩⟩) (1 + 1) = _
  rw [head_prefix_symm, head_prefix_symm]
  exact ((supplied.next trace.1).next trace.2.1).prefix_zero _

theorem token_prefix_three (trace : Right supplied) :
    supplied.prefixSnapshot (tokenEquiv supplied trace) 3 = finalPrefix supplied trace := by
  change supplied.prefixSnapshot (supplied.headEquiv.symm ⟨trace.1,
    (supplied.next trace.1).headEquiv.symm ⟨trace.2.1,
      ((supplied.next trace.1).next trace.2.1).lastEquiv trace.2.2⟩⟩) (2 + 1) = _
  rw [head_prefix_symm, head_prefix_symm, Supplied.last_prefix]
  rfl

theorem associate_outer (trace : Left supplied) : (associate supplied trace).1 = trace.1.1 := rfl

theorem associate_middle (trace : Left supplied) :
    (⟨(associate supplied trace).1, (associate supplied trace).2.1⟩ :
      (outer : Outer supplied) × Middle supplied outer) = trace.1 := rfl

theorem associate_inner (trace : Left supplied) : (associate supplied trace).2.2 = trace.2 := rfl

/-- The selected third Program record is preserved in full, not reconstructed
from the equal parent value or from its raw source alone. -/
theorem associate_source (trace : Left supplied) :
    ((supplied.next (associate supplied trace).1).next (associate supplied trace).2.1).source =
      ((supplied.next trace.1.1).next trace.1.2).source := rfl

def leftRelease (trace : Left supplied) : Nat :=
  max (max trace.1.1.release trace.1.2.release) trace.2.release

def rightRelease (trace : Right supplied) : Nat :=
  max trace.1.release (max trace.2.1.release trace.2.2.release)

theorem token_release (trace : Right supplied) :
    supplied.release (tokenEquiv supplied trace) = rightRelease supplied trace := by
  change supplied.release (supplied.headEquiv.symm ⟨trace.1,
    (supplied.next trace.1).headEquiv.symm ⟨trace.2.1,
      ((supplied.next trace.1).next trace.2.1).lastEquiv trace.2.2⟩⟩) = _
  rw [head_release_symm, head_release_symm, Supplied.last_release]
  rfl

theorem associate_release (trace : Left supplied) :
    leftRelease supplied trace = rightRelease supplied (associate supplied trace) := Nat.max_assoc _ _ _

theorem left_token_release (trace : Left supplied) :
    supplied.release (leftTokenEquiv supplied trace) = leftRelease supplied trace :=
  (token_release supplied (associate supplied trace)).trans (associate_release supplied trace).symm

/-- Every lexical parent reference is the cut of the same actual source token. -/
theorem associate_cut (trace : Left supplied) (depth : Nat) :
    supplied.cut depth (leftTokenEquiv supplied trace) =
      supplied.cut depth (tokenEquiv supplied (associate supplied trace)) := rfl

/-- Whole prefix equality holds at all three lexical cuts (and past done),
before erasing any packet data, formation evidence, or parent incidence. -/
theorem associate_prefix (trace : Left supplied) (depth : Nat) :
    supplied.prefixSnapshot (leftTokenEquiv supplied trace) depth =
      supplied.prefixSnapshot (tokenEquiv supplied (associate supplied trace)) depth := rfl

theorem associate_final (trace : Left supplied) :
    supplied.final (leftTokenEquiv supplied trace) =
      supplied.final (tokenEquiv supplied (associate supplied trace)) := rfl

theorem associate_query (endpoint : Nat) :
    ((leftBank supplied).query endpoint).map (associate supplied) =
      (rightBank supplied).query endpoint := by
  rw [← Bank.query_map, associate_bank]

end Three

end Minerva.Affect.DependentCode.Nested

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.lastEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.lastEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.last_bank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.last_bank

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.last_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.last_final

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.last_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.last_release

/-- info: 'Minerva.Affect.DependentCode.Nested.Supplied.last_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Supplied.last_prefix

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.Outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.Outer

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.Middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.Middle

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.Inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.Inner

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.Left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.Left

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.Right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.Right

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.leftBank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.leftBank

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.rightBank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.rightBank

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.associate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.associate

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.associate_bank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.associate_bank

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.tokenEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.tokenEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.token_bank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.token_bank

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.leftTokenEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.leftTokenEquiv

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.left_token_bank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.left_token_bank

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.outerPrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.outerPrefix

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.middlePrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.middlePrefix

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.finalPrefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.finalPrefix

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.token_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.token_final

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.token_prefix_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.token_prefix_zero

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.token_prefix_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.token_prefix_one

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.token_prefix_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.token_prefix_two

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.token_prefix_three' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.token_prefix_three

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.associate_outer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.associate_outer

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.associate_middle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.associate_middle

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.associate_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.associate_inner

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.associate_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.associate_source

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.leftRelease' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.leftRelease

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.rightRelease' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.rightRelease

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.token_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.token_release

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.associate_release' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.associate_release

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.left_token_release' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.left_token_release

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.associate_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.associate_cut

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.associate_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.associate_prefix

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.associate_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.associate_final

/-- info: 'Minerva.Affect.DependentCode.Nested.Three.associate_query' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.DependentCode.Nested.Three.associate_query
