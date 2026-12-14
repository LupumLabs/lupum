import MinervaOrder.FutureEvidencePolynomialLoci

/-!
# Extensional callable values over a represented envelope

The image of code interpretation realizes the extensional quotient without
choosing canonical syntax. Every future application accepts arbitrary native
inputs below the same transported envelope. Restriction acts on meanings;
finite code witnesses show that its image stays represented.
-/

namespace MinervaOrder.FutureEvidence.Polynomial.Callable

open CategoryTheory Seeds Finite

universe u

variable {Atom : Type u} [DecidableEq Atom] {B : Finset Atom ⥤ Type u}
variable (envelope : List (Seed B ∅)) (arity : Nat)

def wordAt (root : Finset Atom) : List (Seed B root) := Seeds.atRoot envelope root

noncomputable abbrev envelopeAt (root : Finset Atom) : Behavior B root :=
  denote (wordAt envelope root)

theorem envelope_restrict {root target : Finset Atom} (f : root ⟶ target) :
    (envelopeAt envelope root).restrict f = envelopeAt envelope target := by
  simp only [envelopeAt, wordAt, atRoot_realizes envelope (Finset.empty_subset _)]
  apply Behavior.ext
  intro endpoint g
  rfl

abbrev Input (root : Finset Atom) :=
  {input : Fin arity → Behavior B root // ∀ i, Below (input i) (envelopeAt envelope root)}

abbrev Output (root : Finset Atom) :=
  {R : Behavior B root // Below R (envelopeAt envelope root)}

abbrev Meaning (root : Finset Atom) :=
  ∀ target, (root ⟶ target) → Input envelope arity target → Output envelope target

abbrev Program (root : Finset Atom) := Code (wordAt envelope root) arity

variable {envelope arity} {root target : Finset Atom}

noncomputable def Program.meaning (p : Program envelope arity root) :
    Meaning envelope arity root := fun target f input =>
  ⟨p.expr.eval (fun c => (denote c).restrict f) input.val,
    p.expr.eval_below _ input.val (envelopeAt envelope target)
      (p.expr.allConstants_mono (fun _ h => by
        simpa only [← envelope_restrict envelope f] using h.restrict f) p.admitted)
      input.property⟩

def Meaning.restrict (meaning : Meaning envelope arity root) (f : root ⟶ target) :
    Meaning envelope arity target := fun endpoint g input => meaning endpoint (f ≫ g) input

def Program.restrict (p : Program envelope arity root) (f : root ⟶ target) :
    Program envelope arity target where
  expr := p.expr.atRoot target
  admitted := by
    have h := p.expr.atRoot_admitted (envelopeAt envelope root) p.admitted (leOfHom f)
    simpa only [envelope_restrict] using h

theorem Program.meaning_restrict (p : Program envelope arity root) (f : root ⟶ target) :
    (p.restrict f).meaning = p.meaning.restrict f := by
  funext endpoint g input
  apply Subtype.ext
  change (p.expr.atRoot target).eval (fun c => (denote c).restrict g) input.val =
    p.expr.eval (fun c => (denote c).restrict (f ≫ g)) input.val
  rw [Expr.atRoot, Expr.eval_map]
  congr 1
  funext c
  dsimp only [Function.comp_def]
  rw [atRoot_realizes c (leOfHom f)]
  apply Behavior.ext
  intro z h
  rfl

def Value (envelope : List (Seed B ∅)) (arity : Nat) (root : Finset Atom) :=
  {meaning : Meaning envelope arity root // ∃ p : Program envelope arity root,
    p.meaning = meaning}

noncomputable def Program.decode (p : Program envelope arity root) : Value envelope arity root :=
  ⟨p.meaning, p, rfl⟩

theorem Program.decode_surjective (value : Value envelope arity root) :
    ∃ p : Program envelope arity root, p.decode = value := by
  obtain ⟨p, hp⟩ := value.property
  exact ⟨p, Subtype.ext hp⟩

noncomputable def Value.restrict (value : Value envelope arity root) (f : root ⟶ target) :
    Value envelope arity target :=
  ⟨value.val.restrict f, by
    obtain ⟨p, hp⟩ := value.property
    exact ⟨p.restrict f, (p.meaning_restrict f).trans (congrArg (fun m => m.restrict f) hp)⟩⟩

theorem Program.decode_restrict (p : Program envelope arity root) (f : root ⟶ target) :
    (p.restrict f).decode = p.decode.restrict f :=
  Subtype.ext (p.meaning_restrict f)

theorem Value.restrict_id (value : Value envelope arity root) :
    value.restrict (𝟙 root) = value := by
  apply Subtype.ext
  funext endpoint f input
  rfl

theorem Value.restrict_comp (value : Value envelope arity root) (f : root ⟶ target)
    {endpoint : Finset Atom} (g : target ⟶ endpoint) :
    (value.restrict f).restrict g = value.restrict (f ≫ g) := by
  apply Subtype.ext
  funext z h input
  rfl

noncomputable def Input.restrict (input : Input envelope arity root) (f : root ⟶ target) :
    Input envelope arity target :=
  ⟨fun i => (input.val i).restrict f, fun i => by
    simpa only [envelope_restrict] using (input.property i).restrict f⟩

theorem Value.natural (value : Value envelope arity root) (f : root ⟶ target)
    (input : Input envelope arity target) {endpoint : Finset Atom} (g : target ⟶ endpoint) :
    (value.val target f input).val.restrict g =
      (value.val endpoint (f ≫ g) (input.restrict g)).val := by
  obtain ⟨p, hp⟩ := value.property
  rw [← hp]
  change (p.expr.eval (fun c => (denote c).restrict f) input.val).restrict g = _
  rw [Expr.eval_restrict]
  change p.expr.eval (fun c => ((denote c).restrict f).restrict g)
    (fun i => (input.val i).restrict g) =
    p.expr.eval (fun c => (denote c).restrict (f ≫ g)) (fun i => (input.val i).restrict g)
  rfl

noncomputable def diagram (envelope : List (Seed B ∅)) (arity : Nat) : Finset Atom ⥤ Type u where
  obj := Value envelope arity
  map f := ↾fun value => value.restrict f
  map_id _ := by
    ext value
    apply Subtype.ext
    funext endpoint f input
    rfl
  map_comp _ _ := by
    ext value
    apply Subtype.ext
    funext endpoint f input
    rfl

theorem Program.decode_eq_iff (p q : Program envelope arity root) :
    p.decode = q.decode ↔ EqualAt p q ⟨root, Finset.Subset.refl root⟩ := by
  constructor
  · intro same endpoint f input bounded
    have admitted : ∀ i, Below (input i) (envelopeAt envelope endpoint) := by
      have same : homOfLE (Finset.Subset.refl root) ≫ f = f := Subsingleton.elim _ _
      simpa only [same, envelope_restrict] using bounded
    exact congrArg (fun value : Value envelope arity root =>
      (value.val endpoint f ⟨input, admitted⟩).val) same
  · intro same
    apply Subtype.ext
    funext endpoint f input
    apply Subtype.ext
    apply same endpoint f input.val
    simpa only [envelope_restrict] using input.property

theorem Program.restricted_decode_eq_iff (p q : Program envelope arity root)
    (f : root ⟶ target) :
    p.decode.restrict f = q.decode.restrict f ↔
      EqualAt p q ⟨target, leOfHom f⟩ := by
  constructor
  · intro same endpoint g input bounded
    have admitted : ∀ i, Below (input i) (envelopeAt envelope endpoint) := by
      simpa only [envelope_restrict] using bounded
    exact congrArg (fun value : Value envelope arity target =>
      (value.val endpoint g ⟨input, admitted⟩).val) same
  · intro same
    apply Subtype.ext
    funext endpoint g input
    apply Subtype.ext
    apply same endpoint g input.val
    simpa only [envelope_restrict] using input.property

theorem equalityBasis_realizes (loci : LocusProvider B root)
    (p q : Program envelope arity root) (w : Containment.Rooted root) :
    Containment.Covers (Finite.equalityBasis loci p q) w.val ↔
      (diagram envelope arity).map (homOfLE w.property) p.decode =
        (diagram envelope arity).map (homOfLE w.property) q.decode := by
  rw [Finite.equalityBasis_realizes]
  exact (p.restricted_decode_eq_iff q (homOfLE w.property)).symm

/-- Semantic quotient lifting chooses code witnesses; executable callers retain their actual code. -/
noncomputable def entryLocus (baseLoci : ∀ w, LocusProvider B w)
    (s t : Seed (diagram envelope arity) root) : Locus s t := by
  let common := s.birth ∪ t.birth
  let left : Value envelope arity common := s.value.restrict (homOfLE Finset.subset_union_left)
  let right : Value envelope arity common := t.value.restrict (homOfLE Finset.subset_union_right)
  let p := Classical.choose (Program.decode_surjective left)
  have hp := Classical.choose_spec (Program.decode_surjective left)
  let q := Classical.choose (Program.decode_surjective right)
  have hq := Classical.choose_spec (Program.decode_surjective right)
  let basis := Finite.equalityBasis (baseLoci common) p q
  have correct (z : Containment.Rooted common) : Containment.Covers basis z.val ↔
      move (diagram envelope arity) (Finset.subset_union_left.trans z.property) s.value =
        move (diagram envelope arity) (Finset.subset_union_right.trans z.property) t.value := by
    rw [equalityBasis_realizes (baseLoci common) p q z]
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

noncomputable def loci (baseLoci : ∀ w, LocusProvider B w) (root : Finset Atom) :
    LocusProvider (diagram envelope arity) root := entryLocus baseLoci

end MinervaOrder.FutureEvidence.Polynomial.Callable

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Callable.envelope_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Callable.envelope_restrict

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Callable.Program.meaning_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Callable.Program.meaning_restrict

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Callable.Program.decode_surjective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Callable.Program.decode_surjective

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Callable.Program.decode_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Callable.Program.decode_restrict

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Callable.Value.restrict_id' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Callable.Value.restrict_id

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Callable.Value.restrict_comp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Callable.Value.restrict_comp

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Callable.Value.natural' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Callable.Value.natural

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Callable.Program.decode_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Callable.Program.decode_eq_iff

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Callable.Program.restricted_decode_eq_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Callable.Program.restricted_decode_eq_iff

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Callable.equalityBasis_realizes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Callable.equalityBasis_realizes

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Callable.diagram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Callable.diagram

/-- info: 'MinervaOrder.FutureEvidence.Polynomial.Callable.loci' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Polynomial.Callable.loci
