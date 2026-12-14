/-
restriction of the source's extension maps to terminal base context,
terminal trailing family, and arbitrary computation targets. The ordinary
comparison square supplies the intermediate context map. The composition
field is an equality of sections at the explicitly reindexed algebra family.
The set-level extension laws are conclusions of the adapter below.
-/
import MinervaOrder.VakarFamilies

namespace MinervaOrder.VakarAdapter

open VakarPowerset VakarFamilies

/-- The input homset of a dependent extension with terminal trailing family. -/
abbrev Input {A : Type} (H : Padded (Set A) → Algebra) :=
  Section (reindex H (paddedMap (fun a : A => {a})))

/-- The two distinct restrictions of the source's homset maps. No locality,
order, naturality, or algebra-morphism condition is imposed on their inputs. -/
structure ExtensionMaps where
  plain : {A : Type} → (K : Algebra) →
    Section (fun _ : Base A => K) → Section (fun _ : Base (Set A) => K)
  padded : {A : Type} → (H : Padded (Set A) → Algebra) → Input H → Section H

/-- The source agreement square for a constant computation target over Unit. -/
def OrdinaryAgreement (E : ExtensionMaps) : Prop :=
  ∀ {A : Type} (K : Algebra) (b : Section (fun _ : Base A => K)) (S : Set A),
    E.plain K b (basePoint S) () = ordinary K (fun a => b (basePoint a) ()) S

/-- The ordinary arrow is a value-fibre section into a free carrier. -/
def arrow {I A : Type} (g : I → Set A) : Section (fun _ : Base I => free A) :=
  fun x _ => g x.2

/-- Its extension determines the base map used by source composition. -/
def intermediate (E : ExtensionMaps) {I A : Type} (g : I → Set A) (S : Set I) : Set A :=
  E.plain (free A) (arrow g) (basePoint S) ()

theorem intermediate_bind (E : ExtensionMaps) (h : OrdinaryAgreement E)
    {I A : Type} (g : I → Set A) : intermediate E g = fun S => bind S g := by
  funext S
  rw [intermediate, h]
  exact ordinary_free g S

theorem intermediate_singleton (E : ExtensionMaps) (h : OrdinaryAgreement E)
    {I A : Type} (g : I → Set A) (i : I) : intermediate E g {i} = g i := by
  rw [intermediate_bind E h]
  exact VakarPowerset.bind_singleton g i

/-- A section at Q_g is transported to the outer input homset at Q_d Q_eta.
Only the stated singleton equality provides this transport. -/
def stage {I A : Type} (H : Padded (Set A) → Algebra) (g : I → Set A)
    (d : Set I → Set A) (hd : ∀ i, d {i} = g i) (s : Section H) :
    Input (reindex H (paddedMap d)) := fun x u =>
  cast (congrArg (fun W => (H ⟨⟨x.1.1, W⟩, x.2⟩).Carrier) (hd x.1.2).symm)
    (s (paddedMap g x) u)

/-- A source-shaped necessary restriction of Definition 5.3.2 on the canonical
split model. It retains the unpadded ordinary square and padded extension as
separate operations; it assumes no invariance under inserting a unit variable.
It is not a record of a complete dCBPV syntax or all its type formers. -/
structure SourceDKE extends ExtensionMaps where
  agrees : OrdinaryAgreement toExtensionMaps
  unit : ∀ {A : Type} (H : Padded (Set A) → Algebra) (b : Input H),
    reindexSection (padded H b) (paddedMap (fun a : A => {a})) = b
  comp : ∀ {I A : Type} (H : Padded (Set A) → Algebra) (b : Input H)
    (g : I → Set A),
    reindexSection (padded H b) (paddedMap (intermediate toExtensionMaps g)) =
      padded (reindex H (paddedMap (intermediate toExtensionMaps g)))
        (stage H g (intermediate toExtensionMaps g)
          (intermediate_singleton toExtensionMaps agrees g) (padded H b))

/-- Agreement derives union in the context map, including the outer target. -/
theorem source_comp_bind (E : SourceDKE) {I A : Type}
    (H : Padded (Set A) → Algebra) (b : Input H) (g : I → Set A) :
    reindexSection (E.padded H b) (paddedMap (fun S => bind S g)) =
      E.padded (reindex H (paddedMap (fun S => bind S g)))
        (stage H g (fun S => bind S g) (VakarPowerset.bind_singleton g) (E.padded H b)) := by
  have transport : ∀ (d : Set I → Set A) (hd : ∀ i, d {i} = g i),
      intermediate E.toExtensionMaps g = d →
      reindexSection (E.padded H b) (paddedMap d) =
        E.padded (reindex H (paddedMap d)) (stage H g d hd (E.padded H b)) := by
    intro d hd he
    cases he
    exact E.comp H b g
  exact transport _ _ (intermediate_bind E.toExtensionMaps E.agrees g)

/-- Raw branch data is encoded in the true free carrier at each singleton. -/
def branches {A : Type} (B : Set A → Set Unit) (f : A → Set Unit) : Input (freeFamily B) :=
  fun x _ => encode (B {x.1.2}) (f x.1.2)

/-- Extract the component of the typed output and erase only membership proofs.
This defines a total operation on raw branches without adding laws there. -/
def run (E : SourceDKE) {A : Type} (B : Set A → Set Unit) (f : A → Set Unit)
    (S : Set A) : Set Unit :=
  erase (E.padded (freeFamily B) (branches B f) (point S) ())

theorem run_typed (E : SourceDKE) {A : Type} (B : Set A → Set Unit)
    (f : A → Set Unit) (S : Set A) : run E B f S ⊆ B S :=
  erase_subset _

theorem run_singleton (E : SourceDKE) {A : Type} (B : Set A → Set Unit)
    (f : A → Set Unit) (hf : BranchesIn B f) (a : A) : run E B f {a} = f a := by
  have h := congrFun (congrFun (E.unit (freeFamily B) (branches B f)) (point a)) ()
  change E.padded (freeFamily B) (branches B f) (point {a}) () =
    encode (B {a}) (f a) at h
  exact (congrArg erase h).trans (erase_encode (hf a))

/-- Evidence erasure commutes with the explicitly supplied equality transport. -/
theorem cast_encode_erase {A : Type} (B : Set A → Set Unit) {S T : Set A}
    (h : S = T) (R : Set {u : Unit // u ∈ B S}) :
    cast (congrArg (fun W => Set {u : Unit // u ∈ B W}) h) R =
      encode (B T) (erase R) := by
  cases h
  exact (encode_erase R).symm

/-- The inner section is exactly the encoding of the extracted branches.
The comparison uses the whole pulled free family and the encode/erase inverse. -/
theorem stage_branches (E : SourceDKE) {I A : Type} (B : Set A → Set Unit)
    (f : A → Set Unit) (g : I → Set A) :
    stage (freeFamily B) g (fun S => bind S g) (VakarPowerset.bind_singleton g)
      (E.padded (freeFamily B) (branches B f)) =
    branches (pullFamily B g) (fun i => run E B f (g i)) := by
  funext x u
  rcases x with ⟨⟨⟨⟩, i⟩, ⟨⟩⟩
  cases u
  exact cast_encode_erase B (VakarPowerset.bind_singleton g i).symm
    (E.padded (freeFamily B) (branches B f) (point (g i)) ())

/-- The set-level composition equation is derived from source composition. -/
theorem run_comp (E : SourceDKE) {I A : Type} (B : Set A → Set Unit)
    (f : A → Set Unit) (g : I → Set A) (S : Set I) :
    run E B f (bind S g) = run E (pullFamily B g) (fun i => run E B f (g i)) S := by
  have h := source_comp_bind E (freeFamily B) (branches B f) g
  rw [stage_branches E B f g] at h
  exact congrArg erase (congrFun (congrFun h (point S)) ())

/-- The categorical restriction supplies the existing subterminal fragment. -/
def toExtension (E : SourceDKE) : VakarPowerset.Extension where
  run := run E
  typed := fun B f _ S => run_typed E B f S
  singleton := run_singleton E
  comp := fun B g f _ S => run_comp E B f g S

/-- No terminal-padded source extension structure on the canonical split
powerset/families data exists. No weak-presentation transport is assumed. -/
theorem no_source_dke : IsEmpty SourceDKE :=
  ⟨fun E => VakarPowerset.no_extension.false (toExtension E)⟩

/-! Positive controls use the same padded homsets and the same stage transport.
They have no hypothetical SourceDKE argument from which False could be derived. -/

/-- On a constant target, the adjunction itself supplies the padded operation. -/
def constant {A : Type} (K : Algebra) (b : Input (fun _ : Padded (Set A) => K)) :
    Section (fun _ : Padded (Set A) => K) :=
  fun x u => ordinary K (fun a => b (point a) u) x.1.2

theorem constant_unit {A : Type} (K : Algebra)
    (b : Input (fun _ : Padded (Set A) => K)) :
    reindexSection (constant K b) (paddedMap (fun a : A => {a})) = b := by
  funext x u
  rcases x with ⟨⟨⟨⟩, a⟩, ⟨⟩⟩
  exact ordinary_singleton K (fun a => b (point a) u) a

theorem constant_comp {I A : Type} (K : Algebra)
    (b : Input (fun _ : Padded (Set A) => K)) (g : I → Set A) :
    reindexSection (constant K b) (paddedMap (fun S => bind S g)) =
      constant K (stage (fun _ => K) g (fun S => bind S g)
        (VakarPowerset.bind_singleton g) (constant K b)) := by
  funext x u
  rcases x with ⟨⟨⟨⟩, S⟩, ⟨⟩⟩
  exact ordinary_comp K (fun a => b (point a) u) g S

/-! Compilation controls: a section at the old computation object cannot be
used as a section at a new input carrier, or at a distinct evidence fibre. -/

example (H : Padded (Set Bool) → Algebra) (_s : Input H)
    (g : Unit → Set Bool) (hd : ∀ i, bind {i} g = g i) (v : Section H) :
    Input (reindex H (paddedMap (fun S => bind S g))) := by
  fail_if_success exact _s
  exact stage H g _ hd v

example (_s : Input (freeFamily (fun _ : Set Bool => (∅ : Set Unit)))) :
    Input (freeFamily (fun _ : Set Bool => (Set.univ : Set Unit))) := by
  fail_if_success exact _s
  exact branches (fun _ => Set.univ) (fun _ => ∅)

end MinervaOrder.VakarAdapter

/-! Exact transitive axiom footprints, including the constructed adapter. -/

/-- info: 'MinervaOrder.VakarAdapter.intermediate_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarAdapter.intermediate_bind

/-- info: 'MinervaOrder.VakarAdapter.intermediate_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarAdapter.intermediate_singleton

/-- info: 'MinervaOrder.VakarAdapter.source_comp_bind' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarAdapter.source_comp_bind

/-- info: 'MinervaOrder.VakarAdapter.run_typed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarAdapter.run_typed

/-- info: 'MinervaOrder.VakarAdapter.run_singleton' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarAdapter.run_singleton

/-- info: 'MinervaOrder.VakarAdapter.cast_encode_erase' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarAdapter.cast_encode_erase

/-- info: 'MinervaOrder.VakarAdapter.stage_branches' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarAdapter.stage_branches

/-- info: 'MinervaOrder.VakarAdapter.run_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarAdapter.run_comp

/-- info: 'MinervaOrder.VakarAdapter.no_source_dke' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarAdapter.no_source_dke

/-- info: 'MinervaOrder.VakarAdapter.constant_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarAdapter.constant_unit

/-- info: 'MinervaOrder.VakarAdapter.constant_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarAdapter.constant_comp

/-- info: 'MinervaOrder.VakarAdapter.toExtension' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarAdapter.toExtension
