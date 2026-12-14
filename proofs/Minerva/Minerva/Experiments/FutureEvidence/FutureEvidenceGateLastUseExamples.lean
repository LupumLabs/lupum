import Minerva.Experiments.FutureEvidence.FutureEvidenceGateLastUse

/-! The same request may admit a scalar reply and reject an original right
exported on denial, including a choice to inspect that reply after grant. -/

namespace Minerva.Experiments.FutureEvidence.GateSource.LastUse

open Origin (Anchor Endpoint)

abbrev Reply := Ty.child (.child .receipt)

/-- The outer alias originates in the open environment. The inner producer
can deny before supplying that alias as its normal result. Its denial returns
the alias under two child eliminators. -/
def suffix {context : List Ty} (old : Ref context .receipt) (endpoint : Endpoint) :
    Code context .bit Reply :=
  .letReturn (.pure (.var old))
    (.letReturn
      (.request (.project endpoint (.var .here))
        (.child (.child (.var .here))) (.pure (.var .here)))
      (.pure (.project endpoint (.var .here))))

def scalarReply (endpoint : Endpoint) : Path Reply := .child (.child (.field endpoint))

def originalReply : Path Reply := .child (.child .borrow)

def twoDenialsThenGrant (path : Path Reply) : Interaction .bit Reply :=
  .deny (.deny (.grant (.resultRead .bit (.denialRead path .stop))))

namespace Examples

def first : Anchor := ⟨0, 0⟩
def latest : Anchor := ⟨0, 1⟩
def duplicate : Anchor := ⟨0, 2⟩

def signed (bit : Bool) : Fields := ⟨some bit, some (!bit)⟩

def backend (bit : Bool) : Backend :=
  ⟨first, some (signed bit), ⟨none, none⟩, [(latest, signed (!bit)), (duplicate, signed bit)]⟩

def environment : Env [.receipt, .receipt] := .cons first (.cons latest .empty)

def pending : Code [.receipt, .receipt] .bit Reply := suffix .here .first

def selectedView (bit : Bool) : Backend := ⟨first, none, ⟨some bit, none⟩, (backend bit).frame⟩

def scalarTrace (bit : Bool) : List Event :=
  [.denial, .denial, .commit bit, .resultAnswer (.bit bit), .denialAnswer (.bit bit)]

theorem scalar_snapshot (bit : Bool) :
    pending.materialize (backend bit) environment [.bit] [scalarReply .first] =
      some (selectedView bit) ∧
    (selectedView bit).live first = false ∧
    (twoDenialsThenGrant (scalarReply .first)).play (selectedView bit)
      (pending.run (selectedView bit) environment) none = ⟨scalarTrace bit, .stopped⟩ ∧
    (Interaction.deny (.deny .abandon)).play (selectedView bit)
      (pending.run (selectedView bit) environment) none = ⟨[.denial, .denial, .abandon], .abandoned⟩ := by
  cases bit <;> exact ⟨rfl, rfl, rfl, rfl⟩

theorem all_scalar_clients (bit : Bool) (client : Interaction .bit Reply)
    (allowed : client.Allowed [.bit] [scalarReply .first]) :
    client.play (backend bit) (pending.run (backend bit) environment) none =
      client.play (selectedView bit) (pending.run (selectedView bit) environment) none :=
  (pending.materialize_sound _ _ _ _ (scalar_snapshot bit).1).2.2 client allowed

def scalarThenOriginal : Interaction .bit Reply :=
  .deny (.deny (.grant (.resultRead .bit
    (.denialRead (scalarReply .first) (.denialRead originalReply .stop)))))

/-- Both representations observe the two denials, the commit and both scalar
answers. The unchecked replacement then fails at the original read. -/
theorem delayed_original_distinguishes (bit : Bool) :
    pending.materialize (backend bit) environment [.bit] [scalarReply .first, originalReply] = none ∧
    scalarThenOriginal.Allowed [.bit] [scalarReply .first, originalReply] ∧
    scalarThenOriginal.play (backend bit) (pending.run (backend bit) environment) none =
      ⟨scalarTrace bit ++ [.denialAnswer (.original first)], .stopped⟩ ∧
    scalarThenOriginal.play (selectedView bit) (pending.run (selectedView bit) environment) none =
      ⟨scalarTrace bit, .unavailableRead⟩ ∧
    (twoDenialsThenGrant (scalarReply .first)).play (selectedView bit)
      (pending.run (selectedView bit) environment) none = ⟨scalarTrace bit, .stopped⟩ := by
  cases bit <;> exact ⟨rfl, ⟨by simp, by simp, by simp, trivial⟩, rfl, rfl, rfl⟩

theorem interaction_failure_conventions (bit : Bool) :
    let missingLast := { backend bit with original := some ⟨some bit, none⟩ }
    (Interaction.denialRead originalReply .stop).play (backend bit)
      (pending.run (backend bit) environment) none = ⟨[], .missingReply⟩ ∧
    (Interaction.deny (.resultRead .bit .stop)).play (backend bit)
      (pending.run (backend bit) environment) none = ⟨[.denial], .illegalAction⟩ ∧
    pending.materialize missingLast environment [.bit] [scalarReply .last] = some (selectedView bit) ∧
    (twoDenialsThenGrant (scalarReply .last)).play missingLast (pending.run missingLast environment) none =
      ⟨[.denial, .denial, .commit bit, .resultAnswer (.bit bit)], .unavailableRead⟩ ∧
    (twoDenialsThenGrant (scalarReply .last)).play (selectedView bit)
      (pending.run (selectedView bit) environment) none =
      ⟨[.denial, .denial, .commit bit, .resultAnswer (.bit bit)], .unavailableRead⟩ ∧
    (Interaction.grant .stop : Interaction .bit Reply).play (backend bit)
      (.pending bit none .failed) none = ⟨[.commit bit], .computationFailed⟩ := by
  cases bit <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

private def twoRequests (laterReply : Expr [.receipt, .receipt] .reader) :
    Code [.receipt, .receipt] .bit .reader :=
  .request (.bit false) (.captured (.var .here))
    (.request (.bit true) laterReply (.pure (.bit true)))

private def readAfterSecondDenial : Interaction .bit .reader :=
  .deny (.grant (.deny (.denialRead .read .stop)))

/-- A grant and a reply-less denial preserve the previous getter. A later
delivered getter replaces it, even when the earlier getter is still readable. -/
theorem denial_updates_only_on_reply (bit : Bool) :
    let available := { backend bit with original := some ⟨some bit, none⟩ }
    let missing := twoRequests (.copied (.project .last (.var .here)))
    let replacement := twoRequests (.copied (.bit (!bit)))
    readAfterSecondDenial.play available (missing.run available environment) none =
      ⟨[.denial, .commit false, .denial, .denialAnswer (.bit bit)], .stopped⟩ ∧
    readAfterSecondDenial.play available (replacement.run available environment) none =
      ⟨[.denial, .commit false, .denial, .denialAnswer (.bit (!bit))], .stopped⟩ := by
  cases bit <;> exact ⟨rfl, rfl⟩

/-- Starting with a caller's existing reply requires additional ownership
evidence. That reply is outside the boundary checked by materialization. -/
theorem materialization_starts_without_reply (bit : Bool) :
    let code : Code [] .bit Reply := .pure (.bit true)
    let detached := { selectedView bit with saved := ⟨none, none⟩ }
    let client : Interaction .bit Reply := .denialRead originalReply .stop
    code.materialize (backend bit) .empty [.bit] [originalReply] = some detached ∧
    client.play (backend bit) (code.run (backend bit) .empty) (some first) =
      ⟨[.denialAnswer (.original first)], .stopped⟩ ∧
    client.play detached (code.run detached .empty) (some first) =
      ⟨[], .unavailableRead⟩ := by
  cases bit <;> exact ⟨rfl, rfl, rfl⟩

private def forwardAliases (depth : Nat) {context : List Ty} (source : Ref context .receipt) :
    Code context .receipt .bit :=
  match depth with
  | 0 => .pure (.var source)
  | n + 1 =>
    .letReturn (.choose (.bit true) (.pure (.var source)) (.pure (.var source)))
      (forwardAliases n .here)

/-- Every recursive alias body, at any depth, passes back just one typed
demand. Each producer has two paths to the same input alias. -/
theorem alias_chain_singleton (depth : Nat) {context : List Ty} (source : Ref context .receipt) :
    (forwardAliases depth source).requires [.field .first] [] =
      [⟨.receipt, source, .field .first⟩] := by
  induction depth generalizing context with
  | zero => rfl
  | succ depth ih =>
    simp [forwardAliases, Code.requires, ih, Demand.head, Demand.tail, Expr.requires, List.eraseDups_cons]

private theorem forwardAliases_run (depth : Nat) {context : List Ty} (ref : Ref context .receipt)
    (source : Backend) (env : Env context) :
    (forwardAliases depth ref).run source env = .done (ref.lookup env) := by
  induction depth generalizing context with
  | zero => rfl
  | succ depth ih =>
    simp [forwardAliases, Code.run, Expr.eval, Run.thenDo, ih, Ref.lookup]

private def distinctRefs : Code [.receipt, .receipt] .bit .bit :=
  .letReturn (.pure (.var (.there .here)))
    (.choose (.project .first (.var .here))
      (.pure (.project .first (.var (.there .here))))
      (.pure (.project .first (.var (.there .here)))))

/-- Twenty alias lets retain the selected field. The same endpoint at another
lexical reference survives as its own demand. -/
theorem alias_chain_materializes (bit : Bool) :
    let code := forwardAliases (context := [.receipt, .receipt]) 20 .here
    code.materialize (backend bit) environment [.field .first] [] = some (selectedView bit) ∧
    (Interaction.resultRead (.field .first) .stop).play (selectedView bit)
      (code.run (selectedView bit) environment) none = ⟨[.resultAnswer (.bit bit)], .stopped⟩ ∧
    distinctRefs.contacts environment [.bit] [] =
      [(first, .field .first), (latest, .field .first)] ∧
    distinctRefs.materialize (backend bit) environment [.bit] [] = some (selectedView bit) := by
  dsimp only
  refine ⟨?_, ?_, rfl, ?_⟩
  · simp only [Code.materialize, Code.contacts, alias_chain_singleton]
    cases bit <;> rfl
  · rw [forwardAliases_run]
    cases bit <;> rfl
  · cases bit <;> rfl

/-- The choice of eliminator depends on the actual producer's nominal index.
An alternate record with the same fields fails to substitute for that index. -/
theorem origin_indexed_elimination (bit : Bool) :
    Path.observe (backend bit) (.field .first) first =
      Path.observe (backend bit) (.field .first) duplicate ∧
    Path.observe (backend bit) (.sameOrigin first) first = some (.bit true) ∧
    Path.observe (backend bit) (.sameOrigin first) duplicate = some (.bit false) ∧
    pending.materialize (backend bit) environment [.bit]
      [.child (.child (.onOrigin duplicate .borrow (.field .first)))] = some (selectedView bit) ∧
    pending.materialize (backend bit) environment [.bit]
      [.child (.child (.onOrigin first .borrow (.field .first)))] = none ∧
    pending.materialize (backend bit) environment [.bit]
      [.child (.child (.onOrigin duplicate .borrow (.field .first))),
       .child (.child (.onOrigin first .borrow (.field .first)))] = none := by
  cases bit <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem last_is_not_first_producer (bit : Bool) :
    (Interaction.grant (.resultRead .bit .stop)).play (backend bit)
      (pending.run (backend bit) environment) none = ⟨[.commit bit, .resultAnswer (.bit bit)], .stopped⟩ ∧
    (Interaction.grant (.resultRead .bit .stop)).play (backend bit)
      ((suffix (.there .here) .first : Code [.receipt, .receipt] .bit Reply).run
        (backend bit) environment) none = ⟨[.commit (!bit), .resultAnswer (.bit (!bit))], .stopped⟩ := by
  cases bit <;> exact ⟨rfl, rfl⟩

/-- Captured and copied getters agree on their scalar answer while live. The
first still needs the original, even as an unused root in a closing environment. -/
theorem captured_readout_retains (bit : Bool) :
    Path.observe (backend bit) .read (.captured first) =
      Path.observe (backend bit) .read (.copied bit) ∧
    Ty.captures .reader (.captured first) = [first] ∧
    Ty.captures .reader (.copied bit) = [] ∧
    Path.observe (selectedView bit) .read (.captured first) = none ∧
    Path.observe (selectedView bit) .read (.copied bit) = some (.bit bit) ∧
    (Code.pure (.bit true) : Code [.reader] .bit .bit).materialize (backend bit)
      (.cons (.captured first) .empty) [.bit] [] = none ∧
    (Code.pure (.captured (.var .here)) : Code [.receipt] .reader .bit).materialize
      (backend bit) (.cons first .empty) [] [] = none := by
  cases bit <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A payload fixed before either of two independent queries needs more than
one Boolean. A signed record has correlated fields and escapes this bound. -/
theorem no_uniform_one_bit (encode : Bool → Bool → Bool) (readFirst readLast : Bool → Bool) :
    ¬ ∀ a b, readFirst (encode a b) = a ∧ readLast (encode a b) = b := by
  intro correct
  have bothFalse := correct false false
  have lastTrue := correct false true
  have firstTrue := correct true false
  cases e00 : encode false false <;> cases e01 : encode false true <;>
    cases e10 : encode true false <;> simp_all

end Examples
end Minerva.Experiments.FutureEvidence.GateSource.LastUse

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.LastUse.Examples.scalar_snapshot' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.LastUse.Examples.scalar_snapshot

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.LastUse.Examples.all_scalar_clients' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.LastUse.Examples.all_scalar_clients

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.LastUse.Examples.delayed_original_distinguishes' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.LastUse.Examples.delayed_original_distinguishes

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.LastUse.Examples.interaction_failure_conventions' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.LastUse.Examples.interaction_failure_conventions

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.LastUse.Examples.denial_updates_only_on_reply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.LastUse.Examples.denial_updates_only_on_reply

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.LastUse.Examples.materialization_starts_without_reply' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.LastUse.Examples.materialization_starts_without_reply

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.LastUse.Examples.alias_chain_singleton' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.LastUse.Examples.alias_chain_singleton

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.LastUse.Examples.alias_chain_materializes' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.LastUse.Examples.alias_chain_materializes

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.LastUse.Examples.origin_indexed_elimination' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.LastUse.Examples.origin_indexed_elimination

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.LastUse.Examples.last_is_not_first_producer' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.LastUse.Examples.last_is_not_first_producer

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.LastUse.Examples.captured_readout_retains' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.LastUse.Examples.captured_readout_retains

/-- info: 'Minerva.Experiments.FutureEvidence.GateSource.LastUse.Examples.no_uniform_one_bit' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Experiments.FutureEvidence.GateSource.LastUse.Examples.no_uniform_one_bit
