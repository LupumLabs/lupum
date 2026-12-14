import Minerva.Process.Packet.Substitution
import Desc.Dependent

/-!
# Actual returned descriptor owners at the packet boundary

Nominal names denote logical ownership lineages here. Lease validity and native
state remain in `Desc.Owns`; an encoded atom alone supplies no authority.
-/

namespace Minerva.Verification.DescPacket

open Aeneas Aeneas.Std Result
open affectio
open Minerva.Process.Packet
open MinervaExtract.ResultModel
open _root_.Desc _root_.Desc.RunResult _root_.Desc.DependentResult

abbrev Key := Std.U32 × Std.Usize

def association (claim : Claim) : Association Key Key :=
  ⟨resourceId claim.handle, resourceId claim.handle⟩

def owner (claim : Claim) : ResourceValue Key Key :=
  .owner (association claim)

def frame : List Claim → ResourceValue Key Key
  | [] => .unit
  | claim :: rest => .tensor (owner claim) (frame rest)

/-- Descriptive claim data supplies no authority without the matching native owner. -/
def claimObservation (claim : Claim) : Data Key Key :=
  .pair (.key (resourceId claim.handle))
    (.pair (.rightName (resourceId claim.handle))
      (.natural claim.state.prefix.val.length))

def claimPacket (claim : Claim) : ResourceValue Key Key :=
  .packet (claimObservation claim) (owner claim)

/-- Descriptive data from the actual return; its full verification packet is retained. -/
def observation (success : Success) : Data Key Key := claimObservation success.claim

def packet (success : Success) : ResourceValue Key Key :=
  claimPacket success.claim

def observationType : DataType := .pair .key (.pair .rightName .natural)

def ownerCode : ResourceCode Key Key 1 :=
  .owner (.first (.var 0)) (.first (.second (.var 0)))

def packetCode : ResourceCode Key Key 0 := .packet observationType ownerCode

theorem packet_code_formed : packetCode.Formed Fin.elim0 := by
  simp [packetCode, ownerCode, observationType, ResourceCode.Formed,
    DataExpr.Formed, DataExpr.infer, DataContext.extend]

theorem claim_packet_matches (claim : Claim) :
    packetCode.Matches Fin.elim0 (claimPacket claim) :=
  ⟨rfl, rfl, rfl⟩

theorem packet_matches (success : Success) :
    packetCode.Matches Fin.elim0 (packet success) :=
  claim_packet_matches success.claim

/-- Install a source view beside the same complete actual packet. -/
def attach {P : Success → Type} (result : Computation (Sigma P)) :
    Computation (ResourceValue Key Key × Sigma P) :=
  MinervaExtract.ResultModel.State.mapValue (fun actual => (packet actual.1, actual)) result

theorem attach_stopped {P : Success → Type} (stop : Stop) (after : desc.Store) :
    attach (P := P) (ok (.Err stop, after)) = ok (.Err stop, after) := rfl

theorem attach_failed {P : Success → Type} (error : Error) :
    attach (P := P) (fail error) = fail error := rfl

theorem attach_divergent {P : Success → Type} :
    attach (P := P) div = div := rfl

theorem attach_project {P : Success → Type} (result : Computation (Sigma P)) :
    MinervaExtract.ResultModel.State.mapValue Prod.snd (attach result) = result := by
  cases result with
  | fail _ => rfl
  | div => rfl
  | ok pair => rcases pair with ⟨result, after⟩; cases result <;> rfl

theorem attach_return_iff {P : Success → Type} (result : Computation (Sigma P))
    (view : ResourceValue Key Key) (actual : Sigma P) (after : desc.Store) :
    attach result = ok (.Ok (view, actual), after) ↔
      result = ok (.Ok actual, after) ∧ view = packet actual.1 := by
  cases result with
  | fail _ => simp [attach, State.mapValue, State.chain, State.restore, State.normalize, Dependent.chain]
  | div => simp [attach, State.mapValue, State.chain, State.restore, State.normalize, Dependent.chain]
  | ok pair =>
    rcases pair with ⟨result, state⟩
    cases result with
    | Err _ => simp [attach, State.mapValue, State.chain, State.restore, State.normalize, Dependent.chain]
    | Ok native =>
      simp only [attach, State.mapValue, State.chain, State.restore, State.normalize, Dependent.chain]
      constructor
      · intro same
        cases same
        exact ⟨rfl, rfl⟩
      · rintro ⟨same, view_eq⟩
        cases same
        cases view_eq
        rfl

theorem attach_erases {request : Request} {origin : Claim} {claims : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (judgment : RunJudgment request.program request.env origin claims before r)
    (rule : Rule request origin.state P) :
    restore (MinervaExtract.ResultModel.State.mapValue Sigma.fst
      (MinervaExtract.ResultModel.State.mapValue Prod.snd (attach (interpret judgment rule)))) = r := by
  rw [attach_project]
  exact interpret_erases judgment rule

/-- Current claims and an unordered owner inventory; `Matches` checks packet fields. -/
def Represents (store : desc.Store) (claims : List Claim) (value : ResourceValue Key Key) : Prop :=
  Owns store claims ∧ value.occurrences = (claims.map association : Multiset (Association Key Key))

/-- Moving the entire source inventory preserves its native interpretation. -/
theorem evaluate_represents {n m : Nat} {context : DataContext n}
    {types : ResourceContext Key Key n m} {expr : Value Key Key n m}
    {code : ResourceCode Key Key n} {env : DataEnvironment Key Key n}
    {resources : ResourceEnvironment Key Key m} {store : desc.Store} {claims : List Claim}
    (formed : expr.Formed context types code)
    (realizes : Context.Realizes context types env resources) (owns : Owns store claims)
    (inventory : resources.occurrences = (claims.map association : Multiset (Association Key Key)))
    (complete : expr.uses = (Finset.univ : Finset (Fin m)).val) :
    ∃ value, expr.evaluate env resources = some value ∧ code.Matches env value ∧
      Represents store claims value := by
  obtain ⟨value, returned, matched, _, occurrences⟩ := formed.evaluate env resources realizes
  refine ⟨value, returned, matched, owns, ?_⟩
  rw [occurrences, complete]
  exact inventory

theorem frame_occurrences (claims : List Claim) :
    (frame claims).occurrences = (claims.map association : Multiset (Association Key Key)) := by
  induction claims with
  | nil => rfl
  | cons claim rest ih => simp [frame, owner, ResourceValue.occurrences, ih]

theorem frame_names (claims : List Claim) :
    (frame claims).names = (claims.map (fun claim => resourceId claim.handle) : Multiset Key) := by
  simp [ResourceValue.names, frame_occurrences, association, List.map_map, Function.comp_def]

theorem Represents.unique {store : desc.Store} {claims : List Claim}
    {value : ResourceValue Key Key} (related : Represents store claims value) : value.Unique := by
  rw [ResourceValue.Unique, ResourceValue.names, related.2]
  simpa [association, List.map_map, Function.comp_def] using related.1.distinct

theorem represents_frame {store : desc.Store} {claims : List Claim} (owns : Owns store claims) :
    Represents store claims (frame claims) := ⟨owns, frame_occurrences claims⟩

theorem Represents.owner_view {store : desc.Store} {claims : List Claim}
    {value : ResourceValue Key Key} (related : Represents store claims value)
    (atom : Association Key Key) (present : atom ∈ value.occurrences) :
    ∃ claim ∈ claims, association claim = atom ∧
      desc.Store.view store claim.handle = ok (.Ok claim.state) := by
  have mapped : atom ∈ claims.map association := by simpa [related.2] using present
  obtain ⟨claim, member, same⟩ := List.mem_map.mp mapped
  exact ⟨claim, member, same, related.1.views claim member⟩

theorem Represents.tensor {store : desc.Store} {left right : List Claim}
    {a b : ResourceValue Key Key} (ha : Represents store left a) (hb : Represents store right b)
    (apart : Disjoint (footprint left) (footprint right)) :
    Represents store (left ++ right) (.tensor a b) := by
  refine ⟨Owns.append_iff.mpr ⟨ha.1, hb.1, apart⟩, ?_⟩
  simp [ResourceValue.occurrences, ha.2, hb.2, List.map_append]

theorem Represents.repack {store : desc.Store} {claims : List Claim}
    {value : ResourceValue Key Key} (related : Represents store claims value)
    (datum : Data Key Key) : Represents store claims (.packet datum value) :=
  related

theorem Represents.suspend {store : desc.Store} {claims : List Claim}
    {value : ResourceValue Key Key} (related : Represents store claims value) :
    Represents store claims (.closure value) := related

theorem stale_not_represents {store : desc.Store} {claim : Claim} {claims : List Claim}
    (stale : desc.Store.view store claim.handle = ok (.Err .Stale))
    (value : ResourceValue Key Key) : ¬ Represents store (claim :: claims) value := by
  intro related
  have current := related.1.head
  rw [stale] at current
  cases current

theorem returned_represents {request : Request} {origin : Claim} {claims : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (judgment : RunJudgment request.program request.env origin claims before r)
    (rule : Rule request origin.state P) {actual : Sigma P} {after : desc.Store}
    (returned : interpret judgment rule = ok (.Ok actual, after)) :
    Represents after (actual.1.claim :: claims)
      (.tensor (packet actual.1) (frame claims)) := by
  refine ⟨(interpret_owns judgment rule returned).1, ?_⟩
  simp [packet, claimPacket, owner, ResourceValue.occurrences, frame_occurrences]

/-- Bind the actual return while moving the complete caller inventory. -/
theorem returned_substitution {request : Request} {origin : Claim} {claims : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation} {m : Nat}
    {types : ResourceContext Key Key 0 m} {resources : ResourceEnvironment Key Key m}
    {continuation : Value Key Key 1 (m + 1)} {result : ResourceCode Key Key 0}
    (judgment : RunJudgment request.program request.env origin claims before r)
    (rule : Rule request origin.state P) {actual : Sigma P} {after : desc.Store}
    (returned : interpret judgment rule = ok (.Ok actual, after))
    (formed : Continuation.Formed Fin.elim0 types observationType ownerCode continuation result)
    (realizes : Context.Realizes Fin.elim0 types Fin.elim0 resources)
    (inventory : resources.occurrences = (claims.map association : Multiset (Association Key Key)))
    (complete : continuation.uses = (Finset.univ : Finset (Fin (m + 1))).val) :
    ∃ value, continuation.bindReturned Fin.elim0 resources (.returned (packet actual.1)) = some value ∧
      result.Matches Fin.elim0 value ∧ Represents after (actual.1.claim :: claims) value := by
  have owns := (interpret_owns judgment rule returned).1
  have apart : ((owner actual.1.claim).names + resources.names).Nodup := by
    simpa [ResourceValue.names, owner, ResourceValue.occurrences, ResourceEnvironment.names,
      inventory, association, List.map_map, Function.comp_def] using owns.distinct
  obtain ⟨value, bound, matched, _, occurrences⟩ := actual_return_substitution formed
    Fin.elim0 resources realizes (observation actual.1) (owner actual.1.claim)
    (packet_matches actual.1) apart
  refine ⟨value, bound, matched, owns, ?_⟩
  rw [occurrences, complete]
  change (resources.extend (owner actual.1.claim)).occurrences = _
  rw [ResourceEnvironment.occurrences_extend, inventory]
  simp [owner, ResourceValue.occurrences]

theorem returned_association {request : Request} {origin : Claim} {claims : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (judgment : RunJudgment request.program request.env origin claims before r)
    (rule : Rule request origin.state P) {actual : Sigma P} {after : desc.Store}
    (returned : interpret judgment rule = ok (.Ok actual, after)) :
    association actual.1.claim = association origin := by
  have same := (interpret_owns judgment rule returned).2
  simp [association, same]

theorem returned_no_duplicate {request : Request} {origin : Claim} {claims : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (judgment : RunJudgment request.program request.env origin claims before r)
    (rule : Rule request origin.state P) {actual : Sigma P} {after : desc.Store}
    (returned : interpret judgment rule = ok (.Ok actual, after)) :
    (ResourceValue.tensor (packet actual.1) (frame claims)).Unique :=
  (returned_represents judgment rule returned).unique

/-- The returned handle is current; metadata about the preceding handle remains stale. -/
theorem returned_lease {request : Request} {origin : Claim} {claims : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (judgment : RunJudgment request.program request.env origin claims before r)
    (rule : Rule request origin.state P) {actual : Sigma P} {after : desc.Store}
    (returned : interpret judgment rule = ok (.Ok actual, after)) :
    desc.Store.view after actual.1.claim.handle = ok (.Ok actual.1.claim.state) ∧
      desc.Store.view after origin.handle = ok (.Err .Stale) := by
  have post := interpret_post judgment rule returned
  exact ⟨(post.returned_owns actual.1.returned).1.head, post.stale⟩

theorem returned_old_unusable {request : Request} {origin : Claim} {claims : List Claim}
    {before : desc.Store} {P : Success → Type} {r : RunComputation}
    (judgment : RunJudgment request.program request.env origin claims before r)
    (rule : Rule request origin.state P) {actual : Sigma P} {after : desc.Store}
    (returned : interpret judgment rule = ok (.Ok actual, after))
    (value : ResourceValue Key Key) : ¬ Represents after (origin :: claims) value :=
  stale_not_represents (returned_lease judgment rule returned).2 value

end Minerva.Verification.DescPacket

/-- info: 'Minerva.Verification.DescPacket.packet_code_formed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacket.packet_code_formed

/-- info: 'Minerva.Verification.DescPacket.packet_matches' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacket.packet_matches

/-- info: 'Minerva.Verification.DescPacket.claim_packet_matches' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacket.claim_packet_matches

/-- info: 'Minerva.Verification.DescPacket.attach_stopped' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacket.attach_stopped

/-- info: 'Minerva.Verification.DescPacket.attach_failed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacket.attach_failed

/-- info: 'Minerva.Verification.DescPacket.attach_divergent' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacket.attach_divergent

/-- info: 'Minerva.Verification.DescPacket.attach_project' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacket.attach_project

/-- info: 'Minerva.Verification.DescPacket.attach_return_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacket.attach_return_iff

/-- info: 'Minerva.Verification.DescPacket.attach_erases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacket.attach_erases

/-- info: 'Minerva.Verification.DescPacket.evaluate_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacket.evaluate_represents

/-- info: 'Minerva.Verification.DescPacket.frame_occurrences' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacket.frame_occurrences

/-- info: 'Minerva.Verification.DescPacket.frame_names' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacket.frame_names

/-- info: 'Minerva.Verification.DescPacket.Represents.unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacket.Represents.unique

/-- info: 'Minerva.Verification.DescPacket.represents_frame' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacket.represents_frame

/-- info: 'Minerva.Verification.DescPacket.Represents.owner_view' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacket.Represents.owner_view

/-- info: 'Minerva.Verification.DescPacket.Represents.tensor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacket.Represents.tensor

/-- info: 'Minerva.Verification.DescPacket.Represents.repack' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacket.Represents.repack

/-- info: 'Minerva.Verification.DescPacket.Represents.suspend' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacket.Represents.suspend

/-- info: 'Minerva.Verification.DescPacket.stale_not_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacket.stale_not_represents

/-- info: 'Minerva.Verification.DescPacket.returned_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacket.returned_represents

/-- info: 'Minerva.Verification.DescPacket.returned_substitution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacket.returned_substitution

/-- info: 'Minerva.Verification.DescPacket.returned_association' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacket.returned_association

/-- info: 'Minerva.Verification.DescPacket.returned_no_duplicate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacket.returned_no_duplicate

/-- info: 'Minerva.Verification.DescPacket.returned_lease' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacket.returned_lease

/-- info: 'Minerva.Verification.DescPacket.returned_old_unusable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DescPacket.returned_old_unusable
