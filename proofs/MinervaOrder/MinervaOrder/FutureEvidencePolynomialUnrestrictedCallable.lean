import MinervaOrder.FutureEvidencePolynomialUnrestricted

/-!
# Unrestricted polynomial callable values

The semantic image retains whole future functions on all native inputs.
Entry loci use the base display's entry and totality providers; no represented
envelope is imposed on the input carrier.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable

open CategoryTheory Seeds

universe u

variable {Atom : Type u} [DecidableEq Atom] {B : Finset Atom ⥤ Type u}

abbrev Input (B : Finset Atom ⥤ Type u) (arity : Nat) (root : Finset Atom) :=
  Fin arity → Behavior B root

abbrev Meaning (B : Finset Atom ⥤ Type u) (arity : Nat) (root : Finset Atom) :=
  ∀ target, (root ⟶ target) → Input B arity target → Behavior B target

abbrev Program (B : Finset Atom ⥤ Type u) (arity : Nat) (root : Finset Atom) :=
  Expr arity (List (Seed B root))

variable {arity : Nat} {root target : Finset Atom}

noncomputable def Program.meaning (p : Program B arity root) : Meaning B arity root :=
  fun _ f input => p.eval (fun c => (denote c).restrict f) input

def Meaning.restrict (meaning : Meaning B arity root) (f : root ⟶ target) :
    Meaning B arity target := fun endpoint g input => meaning endpoint (f ≫ g) input

def Program.restrict (p : Program B arity root) (_f : root ⟶ target) :
    Program B arity target := p.atRoot target

theorem Program.meaning_restrict (p : Program B arity root) (f : root ⟶ target) :
    (p.restrict f).meaning = p.meaning.restrict f := by
  funext endpoint g input
  exact eval_atRoot p ⟨target, leOfHom f⟩ g input

def Value (B : Finset Atom ⥤ Type u) (arity : Nat) (root : Finset Atom) :=
  {meaning : Meaning B arity root // ∃ p : Program B arity root, p.meaning = meaning}

noncomputable def Program.decode (p : Program B arity root) : Value B arity root :=
  ⟨p.meaning, p, rfl⟩

omit [DecidableEq Atom] in
theorem Program.decode_surjective (value : Value B arity root) :
    ∃ p : Program B arity root, p.decode = value := by
  obtain ⟨p, hp⟩ := value.property
  exact ⟨p, Subtype.ext hp⟩

noncomputable def Value.restrict (value : Value B arity root) (f : root ⟶ target) :
    Value B arity target :=
  ⟨value.val.restrict f, by
    obtain ⟨p, hp⟩ := value.property
    exact ⟨p.restrict f, (p.meaning_restrict f).trans (congrArg (fun m => m.restrict f) hp)⟩⟩

theorem Program.decode_restrict (p : Program B arity root) (f : root ⟶ target) :
    (p.restrict f).decode = p.decode.restrict f :=
  Subtype.ext (p.meaning_restrict f)

theorem Value.restrict_id (value : Value B arity root) : value.restrict (𝟙 root) = value := by
  apply Subtype.ext
  funext endpoint f input
  rfl

theorem Value.restrict_comp (value : Value B arity root) (f : root ⟶ target)
    {endpoint : Finset Atom} (g : target ⟶ endpoint) :
    (value.restrict f).restrict g = value.restrict (f ≫ g) := by
  apply Subtype.ext
  funext z h input
  rfl

def Input.restrict (input : Input B arity root) (f : root ⟶ target) :
    Input B arity target := fun i => (input i).restrict f

omit [DecidableEq Atom] in
theorem Input.restrict_id (input : Input B arity root) : input.restrict (𝟙 root) = input := by
  funext i
  apply Behavior.ext
  intro endpoint f
  rfl

omit [DecidableEq Atom] in
theorem Input.restrict_comp (input : Input B arity root) (f : root ⟶ target)
    {endpoint : Finset Atom} (g : target ⟶ endpoint) :
    (input.restrict f).restrict g = input.restrict (f ≫ g) := rfl

omit [DecidableEq Atom] in
theorem Value.natural (value : Value B arity root) (f : root ⟶ target)
    (input : Input B arity target) {endpoint : Finset Atom} (g : target ⟶ endpoint) :
    (value.val target f input).restrict g =
      value.val endpoint (f ≫ g) (input.restrict g) := by
  obtain ⟨p, hp⟩ := value.property
  rw [← hp]
  exact p.eval_restrict _ input g

def Value.apply (value : Value B arity root) (input : Input B arity root) : Behavior B root :=
  value.val root (𝟙 root) input

theorem Value.apply_restrict (value : Value B arity root) (input : Input B arity root)
    (f : root ⟶ target) :
    (value.apply input).restrict f = (value.restrict f).apply (input.restrict f) :=
  value.natural (𝟙 root) input f

omit [DecidableEq Atom] in
theorem Program.meaning_substitute {next : Nat} (p : Program B arity root)
    (terms : Fin arity → Program B next root) (f : root ⟶ target) (input : Input B next target) :
    Program.meaning (p.substitute terms) target f input =
      p.meaning target f (fun i => (terms i).meaning target f input) :=
  p.eval_substitute terms _ input

noncomputable def Value.substitute {next : Nat} (value : Value B arity root)
    (terms : Fin arity → Value B next root) : Value B next root :=
  ⟨fun endpoint f input => value.val endpoint f (fun i => (terms i).val endpoint f input), by
    obtain ⟨p, hp⟩ := value.property
    choose codes hcodes using fun i => (terms i).property
    refine ⟨p.substitute codes, ?_⟩
    funext endpoint f input
    rw [Program.meaning_substitute]
    rw [hp]
    apply congrArg (value.val endpoint f)
    funext i
    exact congrArg (fun meaning : Meaning B _ root => meaning endpoint f input) (hcodes i)⟩

omit [DecidableEq Atom] in
theorem Program.decode_substitute {next : Nat} (p : Program B arity root)
    (terms : Fin arity → Program B next root) :
    Program.decode (p.substitute terms) = p.decode.substitute (fun i => (terms i).decode) := by
  apply Subtype.ext
  funext endpoint f input
  exact p.meaning_substitute terms f input

theorem Value.substitute_restrict {next : Nat} (value : Value B arity root)
    (terms : Fin arity → Value B next root) (f : root ⟶ target) :
    (value.substitute terms).restrict f =
      (value.restrict f).substitute (fun i => (terms i).restrict f) := by
  apply Subtype.ext
  rfl

noncomputable def emptyValue (B : Finset Atom ⥤ Type u) (arity : Nat) (root : Finset Atom) :
    Value B arity root := Program.decode .empty

theorem emptyValue_restrict (f : root ⟶ target) :
    (emptyValue B arity root).restrict f = emptyValue B arity target := by
  apply Subtype.ext
  rfl

noncomputable def diagram (B : Finset Atom ⥤ Type u) (arity : Nat) : Finset Atom ⥤ Type u where
  obj := Value B arity
  map f := ↾fun value => value.restrict f
  map_id _ := by
    ext value
    exact value.restrict_id
  map_comp _ _ := by
    ext value
    apply Subtype.ext
    funext endpoint f input
    rfl

theorem Program.restricted_decode_eq_iff (p q : Program B arity root)
    (f : root ⟶ target) :
    p.decode.restrict f = q.decode.restrict f ↔ EqualAt p q ⟨target, leOfHom f⟩ := by
  constructor
  · intro same endpoint later input
    exact congrArg (fun value : Value B arity target =>
      value.val endpoint (homOfLE later) input) same
  · intro same
    apply Subtype.ext
    funext endpoint g input
    exact same endpoint (leOfHom g) input

theorem Program.decode_eq_iff (p q : Program B arity root) :
    p.decode = q.decode ↔ EqualAt p q ⟨root, Finset.Subset.refl root⟩ := by
  simpa only [Value.restrict_id] using p.restricted_decode_eq_iff q (𝟙 root)

theorem equalityBasis_realizes (loci : LocusProvider B root) (totality : Totality.Provider B root)
    (p q : Program B arity root) (w : Containment.Rooted root) :
    Containment.Covers (Unrestricted.equalityBasis loci totality p q) w.val ↔
      (diagram B arity).map (homOfLE w.property) p.decode =
        (diagram B arity).map (homOfLE w.property) q.decode := by
  rw [Unrestricted.equalityBasis_realizes]
  exact (p.restricted_decode_eq_iff q (homOfLE w.property)).symm

/-- Semantic lifting uses code witnesses; execution must retain actual coefficient records. -/
noncomputable def entryLocus (baseLoci : ∀ w, LocusProvider B w)
    (baseTotality : ∀ w, Totality.Provider B w)
    (s t : Seed (diagram B arity) root) : Locus s t := by
  let common := s.birth ∪ t.birth
  let left : Value B arity common := s.value.restrict (homOfLE Finset.subset_union_left)
  let right : Value B arity common := t.value.restrict (homOfLE Finset.subset_union_right)
  let p := Classical.choose (Program.decode_surjective left)
  have hp := Classical.choose_spec (Program.decode_surjective left)
  let q := Classical.choose (Program.decode_surjective right)
  have hq := Classical.choose_spec (Program.decode_surjective right)
  let basis := Unrestricted.equalityBasis (baseLoci common) (baseTotality common) p q
  have correct (z : Containment.Rooted common) : Containment.Covers basis z.val ↔
      move (diagram B arity) (Finset.subset_union_left.trans z.property) s.value =
        move (diagram B arity) (Finset.subset_union_right.trans z.property) t.value := by
    rw [equalityBasis_realizes (baseLoci common) (baseTotality common) p q z]
    change p.decode.restrict (homOfLE z.property) = q.decode.restrict (homOfLE z.property) ↔ _
    rw [hp, hq]
    change (s.value.restrict (homOfLE Finset.subset_union_left)).restrict (homOfLE z.property) =
      (t.value.restrict (homOfLE Finset.subset_union_right)).restrict (homOfLE z.property) ↔ _
    rw [Value.restrict_comp, Value.restrict_comp]
    rfl
  let emit (m : {m : Containment.Rooted common // m ∈ basis}) : Match s t :=
    { birth := m.val.val
      left := Finset.subset_union_left.trans m.val.property
      right := Finset.subset_union_right.trans m.val.property
      same := (correct m.val).mp ⟨m.val, m.property, Finset.Subset.refl _⟩ }
  refine ⟨basis.attach.map emit, ?_⟩
  intro endpoint hs ht
  let z : Containment.Rooted common := ⟨endpoint, Finset.union_subset hs ht⟩
  rw [← correct z]
  constructor
  · rintro ⟨m, member, below⟩
    exact ⟨emit ⟨m, member⟩, List.mem_map.mpr ⟨⟨m, member⟩, by simp, rfl⟩, below⟩
  · rintro ⟨m, member, below⟩
    obtain ⟨birth, _, rfl⟩ := List.mem_map.mp member
    exact ⟨birth.val, birth.property, below⟩

noncomputable def loci (baseLoci : ∀ w, LocusProvider B w)
    (baseTotality : ∀ w, Totality.Provider B w) (root : Finset Atom) :
    LocusProvider (diagram B arity) root := entryLocus baseLoci baseTotality

end MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Program.meaning_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Program.meaning_restrict

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Program.decode_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Program.decode_surjective

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Program.decode_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Program.decode_restrict

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Value.restrict_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Value.restrict_id

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Value.restrict_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Value.restrict_comp

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Input.restrict_id' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Input.restrict_id

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Input.restrict_comp' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Input.restrict_comp

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Value.natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Value.natural

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Value.apply_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Value.apply_restrict

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Program.meaning_substitute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Program.meaning_substitute

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Value.substitute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Value.substitute

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Program.decode_substitute' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Program.decode_substitute

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Value.substitute_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Value.substitute_restrict

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.emptyValue_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.emptyValue_restrict

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.diagram' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.diagram

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Program.restricted_decode_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Program.restricted_decode_eq_iff

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Program.decode_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.Program.decode_eq_iff

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.equalityBasis_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.equalityBasis_realizes

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.loci' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Unrestricted.Callable.loci
