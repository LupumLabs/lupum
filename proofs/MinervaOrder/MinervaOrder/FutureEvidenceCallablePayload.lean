import MinervaOrder.FutureEvidenceCallableNative

/-!+# Dependent payloads over native callable coefficients

The input is an arbitrary native region. A nonempty Boolean list requires a
current output witness; world growth retains the list and restricts the input.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable

open CategoryTheory Seeds

universe u

variable {Atom : Type u} {root target : Finset Atom}

structure Payload (callable : NativeCallable Atom root) where
  input : Behavior (unitDisplay Atom) root
  bits : List Bool
  admitted : bits = [] ∨ PUnit.unit ∈ (callable.apply input).app (𝟙 root)

namespace Payload

variable {callable left right third : NativeCallable Atom root}

@[ext]
theorem ext {p q : Payload callable} (input : p.input = q.input) (bits : p.bits = q.bits) :
    p = q := by
  cases p
  cases q
  cases input
  cases bits
  rfl

def empty (callable : NativeCallable Atom root) (input : Behavior (unitDisplay Atom) root) :
    Payload callable := ⟨input, [], Or.inl rfl⟩

def cast (same : left = right) (payload : Payload left) : Payload right := same ▸ payload

theorem cast_input (same : left = right) (payload : Payload left) :
    (payload.cast same).input = payload.input := by
  cases same
  rfl

theorem cast_bits (same : left = right) (payload : Payload left) :
    (payload.cast same).bits = payload.bits := by
  cases same
  rfl

theorem cast_refl (payload : Payload callable) : payload.cast rfl = payload := rfl

theorem cast_trans (first : left = right) (second : right = third) (payload : Payload left) :
    (payload.cast first).cast second = payload.cast (first.trans second) := by
  cases first
  cases second
  rfl

theorem cast_proof_irrel (first second : left = right) (payload : Payload left) :
    payload.cast first = payload.cast second := rfl

def restrict (payload : Payload callable) (f : root ⟶ target) :
    Payload (callable.restrict f) where
  input := payload.input.restrict f
  bits := payload.bits
  admitted := by
    rcases payload.admitted with empty | member
    · exact Or.inl empty
    · right
      have moved : PUnit.unit ∈ (callable.apply payload.input).app ((𝟙 root) ≫ f) :=
        (callable.apply payload.input).transport (𝟙 root) f member
      have current : PUnit.unit ∈ ((callable.apply payload.input).restrict f).app (𝟙 target) := by
        simpa only [Behavior.restrict, Category.id_comp, Category.comp_id] using moved
      rw [apply_restrict] at current
      exact current

theorem restrict_input (payload : Payload callable) (f : root ⟶ target) :
    (payload.restrict f).input = payload.input.restrict f := rfl

theorem restrict_bits (payload : Payload callable) (f : root ⟶ target) :
    (payload.restrict f).bits = payload.bits := rfl

theorem restrict_id (payload : Payload callable) :
    (payload.restrict (𝟙 root)).cast (NativeCallable.restrict_id callable) = payload := by
  apply Payload.ext
  · rw [cast_input, restrict_input]
    exact ConcreteCategory.congr_hom ((FutureEvidence.diagram (unitDisplay Atom)).map_id root)
      payload.input
  · exact cast_bits _ _

theorem restrict_comp (payload : Payload callable) (f : root ⟶ target)
    {endpoint : Finset Atom} (g : target ⟶ endpoint) :
    ((payload.restrict f).restrict g).cast (NativeCallable.restrict_comp callable f g) =
      payload.restrict (f ≫ g) := by
  apply Payload.ext
  · rw [cast_input]
    rfl
  · exact cast_bits _ _

theorem cast_restrict (same : left = right) (payload : Payload left) (f : root ⟶ target) :
    (payload.cast same).restrict f =
      (payload.restrict f).cast (congrArg (fun c : NativeCallable Atom root => c.restrict f) same) := by
  cases same
  rfl

def family (Atom : Type u) : (NativeCallable.diagram Atom).Elements ⥤ Type u where
  obj x := Payload x.2
  map f := ↾fun payload => (payload.restrict f.val).cast f.property
  map_id x := by
    apply ConcreteCategory.hom_ext
    intro payload
    apply Payload.ext
    · change ((payload.restrict (𝟙 x.1)).cast (NativeCallable.restrict_id x.2)).input = payload.input
      rw [cast_input, restrict_input]
      exact ConcreteCategory.congr_hom ((FutureEvidence.diagram (unitDisplay Atom)).map_id x.1)
        payload.input
    · change ((payload.restrict (𝟙 x.1)).cast (NativeCallable.restrict_id x.2)).bits = payload.bits
      exact cast_bits _ _
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro payload
    apply Payload.ext
    · change ((payload.restrict (f.val ≫ g.val)).cast (f ≫ g).property).input =
        ((((payload.restrict f.val).cast f.property).restrict g.val).cast g.property).input
      simp only [cast_input, restrict_input]
      rfl
    · change ((payload.restrict (f.val ≫ g.val)).cast (f ≫ g).property).bits =
        ((((payload.restrict f.val).cast f.property).restrict g.val).cast g.property).bits
      simp only [cast_bits, restrict_bits]

theorem family_input {x y : (NativeCallable.diagram Atom).Elements} (f : x ⟶ y)
    (payload : Payload x.2) :
    ((family Atom).map f payload).input = payload.input.restrict f.val := cast_input _ _

theorem family_bits {x y : (NativeCallable.diagram Atom).Elements} (f : x ⟶ y)
    (payload : Payload x.2) : ((family Atom).map f payload).bits = payload.bits := cast_bits _ _

theorem nonempty_iff (callable : NativeCallable Atom root)
    (input : Behavior (unitDisplay Atom) root) (bits : List Bool) (nonempty : bits ≠ []) :
    (∃ payload : Payload callable, payload.input = input ∧ payload.bits = bits) ↔
      PUnit.unit ∈ (callable.apply input).app (𝟙 root) := by
  constructor
  · rintro ⟨payload, rfl, rfl⟩
    exact payload.admitted.resolve_left nonempty
  · intro member
    exact ⟨⟨input, bits, Or.inr member⟩, rfl, rfl⟩

end Payload
end MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.ext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.ext

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.empty

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.cast' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.cast

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.cast_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.cast_input

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.cast_bits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.cast_bits

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.cast_refl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.cast_refl

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.cast_trans' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.cast_trans

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.cast_proof_irrel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.cast_proof_irrel

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.restrict

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.restrict_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.restrict_input

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.restrict_bits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.restrict_bits

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.restrict_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.restrict_id

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.restrict_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.restrict_comp

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.cast_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.cast_restrict

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.family

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.family_input' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.family_input

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.family_bits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.family_bits

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.nonempty_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Coefficients.NativeCallable.Payload.nonempty_iff
