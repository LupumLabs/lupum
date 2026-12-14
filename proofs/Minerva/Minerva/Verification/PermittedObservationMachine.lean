import Minerva.Verification.PermittedObservationResidual

/-! Exact partial automata for the open proposal language. Residual
classes give a lower bound, attained by any complete normal form. -/

namespace Minerva.Verification.DotMapRekey.Display.Permission

variable {D S : Type} {R : State D → State D → Prop} {q r : State D}

/-- One copy. Rejection returns no successor, leaving the caller's state intact. -/
structure Machine (D S : Type) where
  initial : S
  advance : S → State D → Option S

def Machine.run (M : Machine D S) : S → List (State D) → Option S
  | s, [] => some s
  | s, m :: ms => (M.advance s m).bind fun t => M.run t ms

/-- A denial ends the proposed trace. Retrying at the preceding state
is another possible continuation of the same accepted prefix. -/
def Accepted (R : State D → State D → Prop) : State D → List (State D) → Prop
  | _, [] => True
  | q, m :: ms => Harmless R (merge q m) ∧ Accepted R (merge q m) ms

theorem accepted_iff (R : State D → State D → Prop) {I : Type} (i : I)
    (h ms : List (State D)) :
    Accepted R (h.reverse.foldl merge empty) ms ↔
      Legal (monitor (fun _ _ _ => True) R) i h ms := by
  induction ms generalizing h with
  | nil => rfl
  | cons m ms ih =>
    simp only [Legal, monitor, true_and, Accepted, List.reverse_cons, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    simpa using (and_congr_right (a := Harmless R (merge (h.reverse.foldl merge empty) m))
      fun _ => ih (m :: h))

private theorem future (same : Residual R q r) (m : State D) :
    Residual R (merge q m) (merge r m) := by
  intro n
  rw [combine, combine]
  exact same _

/-- For this proposal language a single message detects every
distinction that a longer continuation could detect. -/
theorem residual_iff (R : State D → State D → Prop) (q r : State D) :
    Residual R q r ↔ ∀ ms, Accepted R q ms ↔ Accepted R r ms := by
  constructor
  · intro same ms
    induction ms generalizing q r with
    | nil => rfl
    | cons m ms ih => exact and_congr (same m) (ih _ _ (future same m))
  · intro h m
    simpa [Accepted] using h [m]

def Machine.Exact (M : Machine D S) (R : State D → State D → Prop) : Prop :=
  ∀ ms, (M.run M.initial ms).isSome ↔ Accepted R empty ms

private theorem empty_left (m : State D) : merge empty m = m := by
  funext d
  rfl

private theorem realize (M : Machine D S) (exactM : M.Exact R) (q : State D)
    (ok : Possible R q) :
    ∃ s, ∀ ms, (M.run s ms).isSome ↔ Accepted R q ms := by
  rcases ok with rfl | allowed
  · exact ⟨M.initial, exactM⟩
  cases step : M.advance M.initial q with
  | none => simpa [Machine.run, step, Accepted, empty_left, allowed] using exactM [q]
  | some s =>
    refine ⟨s, fun ms => ?_⟩
    simpa [Machine.run, step, Accepted, empty_left, allowed] using exactM (q :: ms)

/-- Lower bound against every deterministic implementation. No assumption
that its private states encode actual frames or use a particular update. -/
theorem Machine.lower [Finite S] (M : Machine D S) (exactM : M.Exact R) :
    Nat.card (Classes R) ≤ Nat.card S := by
  classical
  have h (c : Classes R) := realize M exactM c.out.val c.out.property
  choose state correct using h
  apply Nat.card_le_card_of_injective state
  intro c b eq
  have same : Residual R c.out.val b.out.val := by
    apply (residual_iff ..).mpr
    intro ms
    rw [← correct, ← correct, eq]
  exact (Quotient.out_eq c).symm.trans ((Quotient.sound (s := cutSetoid R) same).trans
    (Quotient.out_eq b))

/-- A decision procedure and a complete normal form for future decisions. -/
structure Compiler (R : State D → State D → Prop) where
  test : State D → Bool
  normal : State D → State D
  correct : ∀ q, test q ↔ Harmless R q
  preserves : ∀ q, Residual R (normal q) q
  identifies : ∀ q r, Residual R q r → normal q = normal r

namespace Compiler

variable (C : Compiler R)

/-- The initial representative may itself be unsafe for a read. -/
def Memory := {r : State D // ∃ q, Possible R q ∧ C.normal q = r}

def machine : Machine D C.Memory where
  initial := ⟨C.normal empty, empty, Or.inl rfl, rfl⟩
  advance s m :=
    let next := merge s.val m
    if h : C.test next then
      some ⟨C.normal next, next, Or.inr ((C.correct next).mp h), rfl⟩
    else none

private theorem follows (ms : List (State D)) (s : C.Memory) :
    (C.machine.run s ms).isSome ↔ Accepted R s.val ms := by
  induction ms generalizing s with
  | nil => exact iff_of_true rfl trivial
  | cons m ms ih =>
    let next := merge s.val m
    rw [Machine.run, Accepted]
    by_cases allowed : C.test next
    · let t : C.Memory := ⟨C.normal next, next, Or.inr ((C.correct next).mp allowed), rfl⟩
      have ret : C.machine.advance s m = some t := by
        change C.test (merge s.val m) = true at allowed
        simp [machine, t, next, allowed]
      rw [ret, Option.bind_some, and_iff_right ((C.correct next).mp allowed), ih]
      exact (residual_iff ..).mp (C.preserves next) ms
    · have ret : C.machine.advance s m = none := by
        change C.test (merge s.val m) ≠ true at allowed
        simp [machine, allowed]
      rw [ret, Option.bind_none]
      simp [← C.correct, show C.test (merge s.val m) ≠ true from allowed]

theorem exact_machine : C.machine.Exact R := by
  intro ms
  exact (C.follows ms _).trans ((residual_iff ..).mp (C.preserves empty) ms)

private def code : Classes R → C.Memory :=
  Quotient.lift (fun p => ⟨C.normal p.val, p.val, p.property, rfl⟩)
    fun p r same => Subtype.ext (C.identifies p.val r.val same)

private theorem bijective : Function.Bijective C.code := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | _ a =>
      induction y using Quotient.inductionOn with
      | _ b =>
        intro same
        have eq : C.normal a.val = C.normal b.val := congrArg Subtype.val same
        apply Quotient.sound
        intro m
        rw [← C.preserves a.val m, ← C.preserves b.val m, eq]
  · rintro ⟨q, p, hp, rfl⟩
    exact ⟨Quotient.mk _ ⟨p, hp⟩, rfl⟩

instance [Finite D] : Finite C.Memory :=
  Finite.of_surjective C.code C.bijective.2

theorem state_count : Nat.card C.Memory = Nat.card (Classes R) :=
  (Nat.card_congr (Equiv.ofBijective C.code C.bijective)).symm

theorem minimal [Finite S] {M : Machine D S} (exactM : M.Exact R) :
    Nat.card C.Memory ≤ Nat.card S := by
  rw [C.state_count]
  exact M.lower exactM

end Compiler

end Minerva.Verification.DotMapRekey.Display.Permission

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.accepted_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.accepted_iff

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.residual_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.residual_iff

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.Machine.lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.Machine.lower

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.Compiler.exact_machine' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.Compiler.exact_machine

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.Compiler.state_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.Compiler.state_count

/-- info: 'Minerva.Verification.DotMapRekey.Display.Permission.Compiler.minimal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.Display.Permission.Compiler.minimal
