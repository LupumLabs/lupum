import Minerva.Transition.AllCapPairedSpan

set_option autoImplicit false

/-!
# Controls for typed paired-generator certificates

The left root has one fee-one state. The right root has a fee-one state and a
free state. The certificate has two signed numeric generators when only
the actual reply is declared. A second case adds a declared impossible reply
and an exposure-only generator for the empty posterior.
-/

namespace Minerva.Transition.AllCapPairedSpanExamples

open TypedExitTesting PairedRowSpend PairedRowBudget FixedCapHistory PricedWordSummary
  AllCapPairedSpan

private inductive Node where
  | p
  | q
  | u
  deriving DecidableEq, Hashable

private inductive Command where
  | loop
  | finish

private def replyCount (extra : Bool) : Command → Nat
  | .loop => if extra then 2 else 1
  | .finish => 0

private def reply (extra : Bool) : Fin (replyCount extra .loop) :=
  ⟨0, by cases extra <;> decide⟩

private def returned (extra : Bool) (t : Node) :
    (Σ _ : Fin (replyCount extra .loop), Node) ⊕ Nat :=
  .inl ⟨reply extra, t⟩

private def rows (extra badFinalFee : Bool) (s : Node) :
    (a : Command) → List (((Σ _ : Fin (replyCount extra a), Node) ⊕ Nat) × Nat)
  | .loop => (returned extra s, if s = .q then 0 else 1) ::
      if s = .u then [] else [(.inr 7, 0)]
  | .finish => [(.inr 7, if badFinalFee && decide (s = .p) then 3 else 2)]

private def interface (extra badFinalFee : Bool) : Interface where
  View := Unit
  State _ := Node
  Command _ := Command
  Response := fun a => Fin (replyCount extra a)
  next _ := ()
  Terminal := Nat
  row s a o := ∃ fee, (o, fee) ∈ rows extra badFinalFee s a
  total := by
    intro w s a
    cases a with
    | loop => exact ⟨returned extra s, _, List.mem_cons_self⟩
    | finish => exact ⟨.inr 7, _, List.mem_cons_self⟩

private instance keys (extra badFinalFee : Bool) : Keys (interface extra badFinalFee) where
  state _ := inferInstanceAs (DecidableEq Node)
  stateHash _ := inferInstanceAs (Hashable Node)
  response a := inferInstanceAs (DecidableEq (Fin (replyCount extra a)))
  terminal := inferInstanceAs (DecidableEq Nat)
  terminalHash := inferInstanceAs (Hashable Nat)

private instance replyHashes (extra badFinalFee : Bool)
    {w : (interface extra badFinalFee).View} (a : (interface extra badFinalFee).Command w) :
    Hashable ((interface extra badFinalFee).Response (view := w) a) :=
  inferInstanceAs (Hashable (Fin (replyCount extra a)))

private def pricing (extra badFinalFee : Bool) : Pricing (interface extra badFinalFee) where
  priced s a o fee := (o, fee) ∈ rows extra badFinalFee s a
  project _ _ _ := Iff.rfl

private def table (extra badFinalFee : Bool) : Table (pricing extra badFinalFee) where
  views := [()]
  states _ := [.p, .q, .u]
  commands _ := [.loop, .finish]
  responses a := List.finRange (replyCount extra a)
  allViews w := by cases w; simp
  allStates s := by cases s <;> simp
  allCommands a := by cases a <;> simp
  allResponses r := List.mem_finRange r
  rows := rows extra badFinalFee
  exactRow _ _ _ _ := Iff.rfl

private def left (extra badFinalFee : Bool) (reasons : List Nat := []) :
    Root (interface extra badFinalFee) () :=
  ⟨[(.p, 0)], none, reasons⟩

private def right (extra badFinalFee : Bool) (shift : Nat := 0) :
    Root (interface extra badFinalFee) () :=
  ⟨[(.q, 0), (.q, 0), (.u, shift)], none, []⟩

private def rootSupport : Side → Node → Bool
  | .left, .p => true
  | .right, .q | .right, .u => true
  | _, _ => false

private def numeric (extra badFinalFee : Bool) :
    SpanData (interface extra badFinalFee) (NumericCoordinate (interface extra badFinalFee))
      (Option Int) () where
  count _ := if extra then 3 else 2
  generator _ g side coord := match g.val, coord with
    | 0, none => some 1
    | 0, some s => if rootSupport side s then some 1 else none
    | 1, none => some (-1)
    | 1, some s => if rootSupport side s && decide (s ≠ .q) then some (-1) else none
    | _, none => some 0
    | _, some _ => none
  root g := if g.val = 0 then some (-1) else none
  derivative _ r source target :=
    if r.val = 0 then
      match source.val, target.val with
      | 0, 0 | 2, 2 => some 0
      | 0, 1 => some 3
      | 1, 1 => some 1
      | _, _ => none
    else
      match source.val, target.val with
      | 0, 2 => some 2
      | 1, 2 | 2, 2 => some 0
      | _, _ => none

private def certificate (extra badFinalFee : Bool) (shift : Nat := 0) (dropReason : Bool := false)
    (leftReasons : List Nat := []) :
    Certificate (table extra badFinalFee) (left extra badFinalFee leftReasons)
      (right extra badFinalFee shift) where
  numeric := numeric extra badFinalFee
  boolean :=
    { count _ := 2
      generator _ g side
        | .inl s => g.val == 0 && rootSupport side s
        | .inr z => g.val == 1 && Nat.beq z.val 7
      root g := g.val == 0
      derivative _ r source target :=
        if r.val = 0 then target.val == 1 || source.val == 0 && target.val == 0
        else !dropReason && target.val == 1 }

#guard (certificate false false).check (table false false) (left false false) (right false false)

#guard (certificate true false).check (table true false) (left true false) (right true false)

-- A different initial common threshold cannot be hidden by separate shifts.
#guard !((certificate false false 1).check (table false false)
  (left false false) (right false false 1))

private def wrongCoefficient :
    Certificate (table false false) (left false false) (right false false) :=
  let original := certificate false false
  { original with numeric :=
      { original.numeric with root := fun g => if g.val = 0 then some 0 else none } }

#guard !(wrongCoefficient.check (table false false) (left false false) (right false false))

private def wrongDerivative :
    Certificate (table false false) (left false false) (right false false) :=
  let original := certificate false false
  { original with numeric :=
      { original.numeric with derivative := fun _ _ _ _ => none } }

#guard !(wrongDerivative.check (table false false) (left false false) (right false false))

-- A final command with no declared reply still contributes its actual fee.
#guard !((certificate false true).check (table false true) (left false true) (right false true))

-- The reason mask must survive even when the declared reply empties support.
#guard !((certificate true false 0 true).check (table true false) (left true false) (right true false))

-- Prior identifiers remain in the registry even if no actual row emits them.
private theorem leftReasonListed {I : Interface} {p : Pricing I} [Keys I] {v : I.View}
    (T : Table p) (left right : Root I v) {z : I.Terminal} (listed : z ∈ left.reasons) :
    z ∈ reasonRegistry T left right := by
  simp only [reasonRegistry, List.mem_eraseDups, List.mem_append]
  exact Or.inl (Or.inl listed)

example : (19 : Nat) ∈ reasonRegistry (table false false) (left false false [19]) (right false false) :=
  leftReasonListed _ _ _ List.mem_cons_self

#guard !((certificate false false 0 false [19]).check (table false false)
  (left false false [19]) (right false false))

example {depth : Nat} (cap : Nat) (client : Client (interface true false) depth ())
    (checked : (certificate true false).check (table true false)
      (left true false) (right true false) = true) :
    ClientAgree (pricing true false) cap ((left true false).residual cap)
      ((right true false).residual cap) client :=
  (certificate true false).check_sound checked cap client

private def loopEffect : Summary (interface false false) () () :=
  Summary.edge (table false false) Command.loop (reply false)

private theorem actualLoopReturn {s t : Node} {k : Nat}
    (actual : (Effect.edge (v := ()) (pricing false false) Command.loop (reply false)).returns s t k) :
    s = t ∧ k = (if s = .q then 0 else 1) := by
  change (.inl ⟨reply false, t⟩, k) ∈ rows false false s .loop at actual
  rcases List.mem_cons.1 actual with head | terminal
  · have target : (⟨reply false, t⟩ : Σ _ : Fin (replyCount false .loop), Node) =
        ⟨reply false, s⟩ := Sum.inl.inj (congrArg Prod.fst head)
    exact ⟨(congrArg (fun pair => pair.2) target).symm, congrArg Prod.snd head⟩
  · split at terminal
    · exact (List.not_mem_nil terminal).elim
    · cases congrArg Prod.fst (List.mem_singleton.1 terminal)

private theorem returnFee (s t : Node) :
    loopEffect.returns s t = if s = t then some (if s = .q then 0 else 1) else none := by
  have maxima := (Summary.edge_correct (v := ()) (table false false) Command.loop (reply false)).1 s t
  by_cases same : s = t
  · subst t
    rw [if_pos rfl]
    have actual : (Effect.edge (v := ()) (pricing false false) Command.loop (reply false)).returns s s
        (if s = .q then 0 else 1) :=
      List.mem_cons_self
    obtain ⟨k, hit, _⟩ := maxima.2 _ actual
    exact hit.trans (congrArg some (actualLoopReturn (maxima.1 k hit)).2)
  · rw [if_neg same]
    cases hit : loopEffect.returns s t with
    | none => rfl
    | some k => exact (same (actualLoopReturn (maxima.1 k hit)).1).elim

private theorem exposedFee (s : Node) :
    loopEffect.exposed s = some (if s = .q then 0 else 1) := by
  have maxima := (Summary.edge_correct (v := ()) (table false false) Command.loop (reply false)).2.1 s
  have actual : (Effect.edge (v := ()) (pricing false false) Command.loop (reply false)).exposed s
      (if s = .q then 0 else 1) :=
    ⟨returned false s, List.mem_cons_self⟩
  obtain ⟨k, hit, lower⟩ := maxima.2 _ actual
  obtain ⟨o, listed⟩ := maxima.1 k hit
  change (o, k) ∈ rows false false s .loop at listed
  have upper : k ≤ (if s = .q then 0 else 1) := by
    rcases List.mem_cons.1 listed with head | terminal
    · exact (congrArg Prod.snd head).le
    · split at terminal
      · exact (List.not_mem_nil terminal).elim
      · rw [show k = 0 from congrArg Prod.snd (List.mem_singleton.1 terminal)]
        exact Nat.zero_le _
  exact hit.trans (congrArg some (Nat.le_antisymm upper lower))

private def loopIndexAgrees : Bool :=
  let nodes := [Node.p, .q, .u]
  nodes.all fun s =>
    let fee := if s = .q then 0 else 1
    loopEffect.exposed s == some fee &&
      nodes.all fun t => loopEffect.returns s t == if s = t then some fee else none

#guard loopIndexAgrees

private def loopReplay : Nat → Snapshot (interface false false) ()
  | 0 => (right false false).snapshot
  | n + 1 => loopEffect.apply (table false false) (loopReplay n)

private theorem loopInitialPeak (s : Node) :
    (right false false).snapshot.peaks s = if s = .p then none else some 0 := by
  have amounts := arrivalIndex_maxima (right false false).endpoints s
  by_cases missing : s = .p
  · subst s
    rw [if_pos rfl]
    cases hit : (right false false).snapshot.peaks Node.p with
    | none => rfl
    | some k =>
      have listed := amounts.1 k hit
      simp [right] at listed
  · rw [if_neg missing]
    have present : (s, 0) ∈ (right false false).endpoints := by
      cases s with
      | p => exact (missing rfl).elim
      | q => exact List.Mem.head _
      | u => exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
    obtain ⟨k, hit, _⟩ := amounts.2 0 present
    have kZero : k = 0 := by
      have listed := amounts.1 k hit
      cases s <;> simp_all [right]
    exact hit.trans (congrArg some kZero)

-- The free state stays at zero while the common exposure can be any natural.
example (n : Nat) :
    (loopReplay n).peaks Node.p = none ∧
    (loopReplay n).peaks Node.q = some 0 ∧
    (loopReplay n).peaks Node.u = some n ∧
    (loopReplay n).exposure = some n := by
  induction n with
  | zero =>
    exact ⟨loopInitialPeak .p, loopInitialPeak .q, loopInitialPeak .u, rfl⟩
  | succ n ih =>
    obtain ⟨absent, free, paid, exposure⟩ := ih
    let peak : Node → Option Nat := (loopReplay n).peaks
    change peak Node.p = none at absent
    change peak Node.q = some 0 at free
    change peak Node.u = some n at paid
    let amounts (fees : Node → Option Nat) := weightedTotals [Node.p, Node.q, Node.u] peak fees
    have totals (fees : Node → Option Nat) :
        amounts fees = (fees Node.q).toList ++ (fees Node.u).toList.map (n + ·) := by
      simp [amounts, weightedTotals, absent, free, paid]
    simp only [loopReplay, Summary.apply, Summary.advance_eq]
    change (amounts (fun s => loopEffect.returns s Node.p)).max? = none ∧
      (amounts (fun s => loopEffect.returns s Node.q)).max? = some 0 ∧
      (amounts (fun s => loopEffect.returns s Node.u)).max? = some (n + 1) ∧
      ((loopReplay n).exposure.toList ++ (amounts loopEffect.exposed).max?.toList).max? =
        some (n + 1)
    simp [totals, exposure, returnFee, exposedFee]

private inductive ForkView where
  | entry
  | flag
  | slot

private abbrev ForkState : ForkView → Type
  | .entry | .flag => Bool
  | .slot => Fin 3

private abbrev ForkCommand : ForkView → Type
  | .entry => Unit
  | .flag | .slot => Empty

private def forkNext : Bool → ForkView
  | false => .flag
  | true => .slot

private def forkTarget : (r : Bool) → Bool → ForkState (forkNext r)
  | false, s => !s
  | true, s => (if s then 2 else 1 : Fin 3)

private def forkRows : {w : ForkView} → ForkState w → ForkCommand w →
    List (((Σ r : Bool, ForkState (forkNext r)) ⊕ Unit) × Nat)
  | .entry, s, _ => [(.inl ⟨false, forkTarget false s⟩, 2), (.inl ⟨true, forkTarget true s⟩, 5)]
  | .flag, _, a => nomatch a
  | .slot, _, a => nomatch a

private abbrev forkInterface : Interface where
  View := ForkView
  State := ForkState
  Command := ForkCommand
  Response _ := Bool
  next r := forkNext r
  Terminal := Unit
  row s a outcome := ∃ fee, (outcome, fee) ∈ forkRows s a
  total := by
    intro w s a
    cases w with
    | entry => exact ⟨.inl ⟨false, forkTarget false s⟩, 2, List.mem_cons_self⟩
    | flag | slot => exact nomatch a

private instance : Keys forkInterface where
  state
    | .entry | .flag => inferInstanceAs (DecidableEq Bool)
    | .slot => inferInstanceAs (DecidableEq (Fin 3))
  stateHash
    | .entry | .flag => inferInstanceAs (Hashable Bool)
    | .slot => inferInstanceAs (Hashable (Fin 3))
  response _ := inferInstanceAs (DecidableEq Bool)
  terminal := inferInstanceAs (DecidableEq Unit)
  terminalHash := inferInstanceAs (Hashable Unit)

private instance {w : forkInterface.View} (a : forkInterface.Command w) :
    Hashable (forkInterface.Response (view := w) a) := inferInstanceAs (Hashable Bool)

private def forkPricing : Pricing forkInterface where
  priced s a outcome fee := (outcome, fee) ∈ forkRows s a
  project _ _ _ := Iff.rfl

private def forkTable : Table forkPricing where
  views := [.entry, .flag, .slot]
  states
    | .entry | .flag => [false, true]
    | .slot => List.finRange 3
  commands
    | .entry => [()]
    | .flag | .slot => []
  responses _ := [false, true]
  allViews w := by cases w <;> simp
  allStates := by
    intro w s
    cases w with
    | entry | flag => cases s <;> simp
    | slot => exact List.mem_finRange s
  allCommands := by
    intro w a
    cases w with
    | entry => cases a; exact List.mem_cons_self
    | flag | slot => exact nomatch a
  allResponses r := by cases r <;> simp
  rows := forkRows
  exactRow _ _ _ _ := Iff.rfl

private def forkSource : Side → Bool
  | .left => false
  | .right => true

private def forkRoot (side : Side) : Root forkInterface .entry := ⟨[(forkSource side, 0)], none, []⟩

private def forkPosition (side : Side) : (w : ForkView) → ForkState w
  | .entry => forkSource side
  | .flag => forkTarget false (forkSource side)
  | .slot => forkTarget true (forkSource side)

private def forkMember (side : Side) (w : ForkView) (s : ForkState w) : Bool :=
  letI := Keys.state (I := forkInterface) w
  decide (s = forkPosition side w)

-- The first reply has peak two and shared exposure five. The second has peak five.
private def forkCertificate (wrongSecond : Bool) :
    Certificate forkTable (forkRoot .left) (forkRoot .right) where
  numeric := {
    count _ := 1
    generator w _ side
      | none => some (match w with | .flag => 3 | _ => 0)
      | some s => if forkMember side w s then some 0 else none
    root _ := some 0
    derivative _ r _ _ := if r && !wrongSecond then some 5 else some 2 }
  boolean := {
    count _ := 1
    generator w _ side
      | .inl s => forkMember side w s
      | .inr _ => false
    root _ := true
    derivative _ _ _ _ := true }

#guard (forkCertificate false).check forkTable (forkRoot .left) (forkRoot .right)

-- Use the first reply's coefficient for the second reply while keeping every other field.
#guard !((forkCertificate true).check forkTable (forkRoot .left) (forkRoot .right))

-- Only the first tag has an actual identity return. The other declared tags
-- still have derivative obligations and carry the exposure-only generator.
private abbrev WideState := Fin 512
private abbrev WideReply := Fin 256
private abbrev wideInterface : Interface where
  View := Unit
  State _ := WideState
  Command _ := Unit
  Response _ := WideReply
  next _ := ()
  Terminal := Unit
  row s _ outcome := outcome = .inl ⟨0, s⟩
  total s _ := ⟨.inl ⟨0, s⟩, rfl⟩

private def widePricing : Pricing wideInterface := PairedRowSpend.uniform fun _ => 0

private instance : Keys wideInterface where
  state _ := inferInstanceAs (DecidableEq WideState)
  stateHash _ := inferInstanceAs (Hashable WideState)
  response {_} _ := inferInstanceAs (DecidableEq WideReply)
  terminal := inferInstanceAs (DecidableEq Unit)
  terminalHash := inferInstanceAs (Hashable Unit)

private instance {w : wideInterface.View} (a : wideInterface.Command w) :
    Hashable (wideInterface.Response (view := w) a) := inferInstanceAs (Hashable WideReply)

private def wideTable : Table widePricing where
  views := [()]
  states _ := List.finRange 512
  commands _ := [()]
  responses _ := List.finRange 256
  allViews w := by cases w; simp
  allStates s := List.mem_finRange s
  allCommands a := by cases a; simp
  allResponses r := List.mem_finRange r
  rows s _ := [(.inl ⟨0, s⟩, 0)]
  exactRow s a outcome fee := by
    change (outcome, fee) ∈ [(Sum.inl ⟨0, s⟩, 0)] ↔ outcome = .inl ⟨0, s⟩ ∧ fee = 0
    simp

private def wideRoot : Root wideInterface () := ⟨[(0, 0)], none, []⟩

private def wideCertificate : Certificate wideTable wideRoot wideRoot where
  numeric := {
    count _ := 2
    generator _ g _ source := match source with
      | none => some 0
      | some s => if g.val = 0 ∧ s.val = 0 then some 0 else none
    root g := if g.val = 0 then some 0 else none
    derivative _ r source target :=
      if r.val = 0 then
        if source = target then some 0 else none
      else if target.val = 1 then some 0 else none }
  boolean := {
    count _ := 1
    generator _ _ _ source := match source with
      | .inl s => s.val == 0
      | .inr _ => false
    root _ := true
    derivative _ r _ _ := r.val == 0 }

#guard wideCertificate.check wideTable wideRoot wideRoot

private def missingEmptyDerivative : Certificate wideTable wideRoot wideRoot :=
  { wideCertificate with numeric := { wideCertificate.numeric with
      derivative := fun a r s t =>
        if r.val = 8 then none else wideCertificate.numeric.derivative a r s t } }

#guard !(missingEmptyDerivative.check wideTable wideRoot wideRoot)

-- Both live states offer every terminal label except 4095, which only the
-- true state offers. There are no replies to this final command.
private def terminalRows (s : Bool) : List (((Σ _ : Fin 0, Bool) ⊕ Nat) × Nat) :=
  (List.range (if s then 4096 else 4095)).map fun z => (.inr z, 0)

private abbrev terminalInterface : Interface where
  View := Unit
  State _ := Bool
  Command _ := Unit
  Response _ := Fin 0
  next _ := ()
  Terminal := Nat
  row s _ outcome := ∃ fee, (outcome, fee) ∈ terminalRows s
  total := by
    intro w s a
    refine ⟨.inr 0, 0, List.mem_map.2 ⟨0, List.mem_range.2 ?_, rfl⟩⟩
    cases s <;> decide

private instance : Keys terminalInterface where
  state _ := inferInstanceAs (DecidableEq Bool)
  stateHash _ := inferInstanceAs (Hashable Bool)
  response {_} _ := inferInstanceAs (DecidableEq (Fin 0))
  terminal := inferInstanceAs (DecidableEq Nat)
  terminalHash := inferInstanceAs (Hashable Nat)

private instance {w : terminalInterface.View} (a : terminalInterface.Command w) :
    Hashable (terminalInterface.Response (view := w) a) := inferInstanceAs (Hashable (Fin 0))

private def terminalPricing : Pricing terminalInterface where
  priced s _ outcome fee := (outcome, fee) ∈ terminalRows s
  project _ _ _ := Iff.rfl

private def terminalTable : Table terminalPricing where
  views := [()]
  states _ := [true, false]
  commands _ := [()]
  responses _ := []
  allViews w := by cases w; simp
  allStates s := by cases s <;> simp
  allCommands a := by cases a; simp
  allResponses r := Fin.elim0 r
  rows s _ := terminalRows s
  exactRow _ _ _ _ := Iff.rfl

private def terminalRoot : Root terminalInterface () :=
  ⟨[(true, 0)], none, [37, 0, 37] ++ List.range 4096⟩

private def terminalCertificate (badFinal : Bool) : Certificate terminalTable terminalRoot terminalRoot where
  numeric := {
    count _ := 1
    generator _ _ _ source := match source with
      | none | some true => some 0
      | some false => none
    root _ := some 0
    derivative _ r := Fin.elim0 r }
  boolean := {
    count _ := 2
    generator _ g side
      | .inr _ => g.val == 0
      | .inl s => match side with
        | .left => s
        | .right => if g.val != 0 && badFinal then !s else s
    root g := g.val == 0
    derivative _ r := Fin.elim0 r }

#guard
  let labels := reasonRegistry terminalTable terminalRoot terminalRoot
  labels.length == 4096 && labels.take 4 == [37, 0, 1, 2]

#guard terminalRoot.snapshot.seen 4095 && !terminalRoot.snapshot.seen 4096

#guard (terminalCertificate false).check terminalTable terminalRoot terminalRoot

-- The unused generator preserves both current probes and the root expression.
-- Its right live state cannot offer label 4095.
#guard !((terminalCertificate true).check terminalTable terminalRoot terminalRoot)

-- Label 7 is the only emitted reason. The reply must also retain the
-- historical coordinates carried by the third generator.
private def historyLabels : List Nat := (List.range 4096).map (· + 100)

private def historyLeft : Root (interface false false) () := left false false historyLabels

private def historyRight : Root (interface false false) () :=
  { right false false with reasons := historyLabels }

private def historyCertificate (dropHistory : Bool) :
    Certificate (table false false) historyLeft historyRight where
  numeric := numeric false false
  boolean := {
    count _ := 3
    generator _ g side
      | .inl s => g.val == 0 && rootSupport side s
      | .inr z => (g.val == 1 && Nat.beq z.val 7) || (g.val == 2 && !(Nat.beq z.val 7))
    root g := g.val != 1
    derivative _ _ source target :=
      match source.val, target.val with
      | 0, 0 | 0, 1 | 1, 1 => true
      | 2, 2 => !dropHistory
      | _, _ => false }

#guard (historyCertificate false).check (table false false) historyLeft historyRight

#guard !((historyCertificate true).check (table false false) historyLeft historyRight)

private abbrev IdentityState := Fin 32

private abbrev identityInterface : Interface where
  View := Unit
  State _ := IdentityState
  Command _ := Unit
  Response _ := Unit
  next _ := ()
  Terminal := Unit
  row s _ outcome := outcome = .inl ⟨(), s⟩
  total s _ := ⟨.inl ⟨(), s⟩, rfl⟩

private def identityPricing : Pricing identityInterface := PairedRowSpend.uniform fun _ => 0

private instance : Keys identityInterface where
  state _ := inferInstanceAs (DecidableEq IdentityState)
  stateHash _ := inferInstanceAs (Hashable IdentityState)
  response _ := inferInstanceAs (DecidableEq Unit)
  terminal := inferInstanceAs (DecidableEq Unit)
  terminalHash := inferInstanceAs (Hashable Unit)

private instance {w : identityInterface.View} (a : identityInterface.Command w) :
    Hashable (identityInterface.Response (view := w) a) := inferInstanceAs (Hashable Unit)

private def identityTable : Table identityPricing where
  views := [()]
  states _ := List.finRange 32
  commands _ := [()]
  responses _ := [()]
  allViews w := by cases w; simp
  allStates s := List.mem_finRange s
  allCommands a := by cases a; simp
  allResponses r := by cases r; simp
  rows s _ := [(.inl ⟨(), s⟩, 0)]
  exactRow s a outcome fee := by
    change (outcome, fee) ∈ [(Sum.inl ⟨(), s⟩, 0)] ↔ outcome = .inl ⟨(), s⟩ ∧ fee = 0
    simp

private def identityRoot (state : IdentityState) : Root identityInterface () :=
  ⟨[(state, 0)], none, []⟩

private def identityGeneratorPosition (side : Side) (generator : Nat) : Nat :=
  match side with
  | .left => generator % 32
  | .right => (generator + 1) % 32

private def identityCertificate (size : Nat) (omitLast : Bool) :
    Certificate identityTable (identityRoot 0) (identityRoot 1) where
  numeric := {
    count _ := size
    generator _ g side
      | none => some (Int.ofNat g.val)
      | some s => if s.val == identityGeneratorPosition side g.val then some (Int.ofNat g.val) else none
    root g := if g.val == 0 then some 0 else none
    derivative _ _ source target := if source == target then some 0 else none }
  boolean := {
    count _ := size
    generator _ g side
      | .inl s => s.val == identityGeneratorPosition side g.val
      | .inr _ => false
    root g := g.val == 0
    derivative _ _ source target :=
      source == target && !(omitLast && source.val + 1 == size) }

-- The identity reply must preserve every supplied generator, including the last selector.
#guard (identityCertificate 512 false).check identityTable (identityRoot 0) (identityRoot 1)

#guard !((identityCertificate 512 true).check identityTable (identityRoot 0) (identityRoot 1))

private def exposureRoot (amount : Nat) : Root (interface false false) () := ⟨[], some amount, []⟩

private def exposureCertificate (rightAmount : Nat) :
    Certificate (table false false) (exposureRoot 7) (exposureRoot rightAmount) where
  numeric := {
    count _ := 1
    generator _ _ side
      | none => some (match side with | .left => 7 | .right => Int.ofNat rightAmount)
      | some _ => none
    root _ := some 0
    derivative _ _ _ _ := some 0 }
  boolean := {
    count _ := 0
    generator _ g := Fin.elim0 g
    root := Fin.elim0
    derivative _ _ g := Fin.elim0 g }

-- Both root expressions represent the supplied exposure, even when the exposures differ.
#guard
  (exposureCertificate 7).check (table false false) (exposureRoot 7) (exposureRoot 7) &&
    !((exposureCertificate 8).check (table false false) (exposureRoot 7) (exposureRoot 8))

private def emptyRoot : Root (interface false false) () := ⟨[], none, []⟩

private def emptyCertificate : Certificate (table false false) emptyRoot emptyRoot where
  numeric := {
    count _ := 0
    generator _ g := Fin.elim0 g
    root := Fin.elim0
    derivative _ _ g := Fin.elim0 g }
  boolean := {
    count _ := 0
    generator _ g := Fin.elim0 g
    root := Fin.elim0
    derivative _ _ g := Fin.elim0 g }

-- Empty endpoints still have normalized zero exposure at the root.
#guard !(emptyCertificate.check (table false false) emptyRoot emptyRoot)

end Minerva.Transition.AllCapPairedSpanExamples
