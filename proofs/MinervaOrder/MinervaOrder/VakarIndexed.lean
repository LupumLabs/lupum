/-
all base contexts, dependent value types, and trailing families in the
canonical split powerset/families presentation. The restriction to the earlier
terminal-context adapter is a checked construction, not an extra premise.
-/
import MinervaOrder.VakarAdapter

namespace MinervaOrder.VakarIndexed

open VakarFamilies

abbrev Values (Γ : Type) (A : Γ → Type) := Comprehension Γ A
abbrev Worlds (Γ : Type) (A : Γ → Type) := Comprehension Γ (fun γ => Set (A γ))

/-- The context extension induced by the pointwise adjunction unit. -/
def unitMap {Γ : Type} {A : Γ → Type} (x : Values Γ A) : Worlds Γ A := ⟨x.1, {x.2}⟩

/-- The canonical comprehension map q, retaining its dependent tail value. -/
def lift {X Y : Type} (r : X → Y) (T : Y → Type)
    (x : Comprehension X (T ∘ r)) : Comprehension Y T := ⟨r x.1, x.2⟩

abbrev Input {Γ : Type} {A : Γ → Type} (T : Worlds Γ A → Type)
    (H : Comprehension (Worlds Γ A) T → Algebra) :=
  Section (reindex H (lift unitMap T))

/-- The source's maps before imposing laws, including the unpadded instances. -/
structure Maps where
  plain : {Γ : Type} → (A : Γ → Type) → (H : Worlds Γ A → Algebra) →
    Section (reindex H unitMap) → Section H
  dependent : {Γ : Type} → (A : Γ → Type) → (T : Worlds Γ A → Type) →
    (H : Comprehension (Worlds Γ A) T → Algebra) → Input T H → Section H

/-- The ordinary free/forgetful comparison square, at every base context. -/
def Agreement (E : Maps) : Prop :=
  ∀ {Γ : Type} (A : Γ → Type) (K : Γ → Algebra)
    (b : Section (reindex (fun x : Worlds Γ A => K x.1) unitMap))
    (γ : Γ) (S : Set (A γ)),
    E.plain A (fun x => K x.1) b ⟨γ, S⟩ () =
      ordinary (K γ) (fun a => b ⟨γ, a⟩ ()) S

def arrow {Γ : Type} {A I : Γ → Type} (g : ∀ γ, I γ → Set (A γ)) :
    Values Γ I → Worlds Γ A := fun x => ⟨x.1, g x.1 x.2⟩

/-- The actual unpadded extension determines the source-composition context map. -/
def extendedArrow (E : Maps) {Γ : Type} {A I : Γ → Type}
    (g : ∀ γ, I γ → Set (A γ)) (x : Worlds Γ I) : Worlds Γ A :=
  ⟨x.1, E.plain I (fun y => free (A y.1)) (fun y _ => g y.1 y.2) x ()⟩

theorem extendedArrow_unit (E : Maps) (h : Agreement E)
    {Γ : Type} {A I : Γ → Type} (g : ∀ γ, I γ → Set (A γ)) (x : Values Γ I) :
    extendedArrow E g (unitMap x) = arrow g x := by
  rcases x with ⟨γ, i⟩
  change (⟨γ, E.plain I (fun y => free (A y.1)) (fun y _ => g y.1 y.2)
    ⟨γ, {i}⟩ ()⟩ : Worlds Γ A) = ⟨γ, g γ i⟩
  rw [h I (fun γ => free (A γ)), ordinary_singleton]

/-- Equality transport in comprehension is part of the context comparison. -/
theorem comprehension_transport {X : Type} (T : X → Type) {x y : X}
    (h : x = y) (t : T x) :
    (⟨x, t⟩ : Comprehension X T) = ⟨y, cast (congrArg T h) t⟩ := by
  cases h
  rfl

/-- The source q_g with its input tail transported from T[d eta] to T[g]. -/
def innerLift {Γ : Type} {A I : Γ → Type} (T : Worlds Γ A → Type)
    (g : Values Γ I → Worlds Γ A) (d : Worlds Γ I → Worlds Γ A)
    (hd : ∀ x, d (unitMap x) = g x)
    (x : Comprehension (Values Γ I) ((T ∘ d) ∘ unitMap)) :
    Comprehension (Worlds Γ A) T :=
  ⟨g x.1, cast (congrArg T (hd x.1)) x.2⟩

theorem outer_inner {Γ : Type} {A I : Γ → Type} (T : Worlds Γ A → Type)
    (g : Values Γ I → Worlds Γ A) (d : Worlds Γ I → Worlds Γ A)
    (hd : ∀ x, d (unitMap x) = g x)
    (x : Comprehension (Values Γ I) ((T ∘ d) ∘ unitMap)) :
    lift d T (lift unitMap (T ∘ d) x) = innerLift T g d hd x :=
  comprehension_transport T (hd x.1) x.2

/-- Transport the substituted section into the actual outer input homset. -/
def stage {Γ : Type} {A I : Γ → Type} (T : Worlds Γ A → Type)
    (H : Comprehension (Worlds Γ A) T → Algebra)
    (g : Values Γ I → Worlds Γ A) (d : Worlds Γ I → Worlds Γ A)
    (hd : ∀ x, d (unitMap x) = g x) (s : Section H) :
    Input (T ∘ d) (reindex H (lift d T)) := fun x u =>
  cast (congrArg (fun z => (H z).Carrier) (outer_inner T g d hd x).symm)
    (s (innerLift T g d hd x) u)

private theorem transport_section {X : Type} (H : X → Algebra) (s : Section H)
    {x y : X} (h : x = y) (u : Unit) :
    cast (congrArg (fun z => (H z).Carrier) h.symm) (s y u) = s x u := by
  cases h
  rfl

theorem stage_reindex {Γ : Type} {A I : Γ → Type} (T : Worlds Γ A → Type)
    (H : Comprehension (Worlds Γ A) T → Algebra)
    (g : Values Γ I → Worlds Γ A) (d : Worlds Γ I → Worlds Γ A)
    (hd : ∀ x, d (unitMap x) = g x) (s : Section H) :
    stage T H g d hd s = reindexSection (reindexSection s (lift d T))
      (lift unitMap (T ∘ d)) := by
  funext x u
  exact transport_section H s (outer_inner T g d hd x) u

/-- Definition 5.3.2's extension data on the fixed split families/EM model.
All small base contexts, dependent inputs, and trailing families are quantified.
No syntax, type universe, or equivalence of weak presentations is postulated. -/
structure SourceDKE extends Maps where
  agrees : Agreement toMaps
  plain_unit : ∀ {Γ : Type} (A : Γ → Type) (H : Worlds Γ A → Algebra)
    (b : Section (reindex H unitMap)), reindexSection (plain A H b) unitMap = b
  unit : ∀ {Γ : Type} (A : Γ → Type) (T : Worlds Γ A → Type)
    (H : Comprehension (Worlds Γ A) T → Algebra) (b : Input T H),
    reindexSection (dependent A T H b) (lift unitMap T) = b
  comp : ∀ {Γ : Type} (A I : Γ → Type) (T : Worlds Γ A → Type)
    (H : Comprehension (Worlds Γ A) T → Algebra) (b : Input T H)
    (g : ∀ γ, I γ → Set (A γ)),
    reindexSection (dependent A T H b) (lift (extendedArrow toMaps g) T) =
      dependent I (T ∘ extendedArrow toMaps g)
        (reindex H (lift (extendedArrow toMaps g) T))
        (stage T H (arrow g) (extendedArrow toMaps g)
          (extendedArrow_unit toMaps agrees g) (dependent A T H b))

/-- Restrict only the maps, preserving both distinct context arities. -/
def restrictMaps (E : Maps) : VakarAdapter.ExtensionMaps where
  plain K b := E.plain (fun _ : Unit => _) (fun _ => K) b
  padded H b := E.dependent (fun _ : Unit => _) (fun _ => Unit) H b

private theorem terminal_stage {I A : Type} (H : Padded (Set A) → Algebra)
    (g : I → Set A) (d : Set I → Set A) (hd : ∀ i, d {i} = g i) (s : Section H) :
    VakarAdapter.stage H g d hd s =
      reindexSection (reindexSection s (paddedMap d)) (paddedMap (fun i : I => {i})) := by
  funext x u
  exact transport_section H s (congrArg (fun W => (⟨⟨x.1.1, W⟩, x.2⟩ : Padded (Set A)))
    (hd x.1.2)) u

/-- Checked restriction from all-context source data to the finite proof's adapter. -/
def restrict (E : SourceDKE) : VakarAdapter.SourceDKE where
  toExtensionMaps := restrictMaps E.toMaps
  agrees := by
    intro A K b S
    exact E.agrees (fun _ : Unit => A) (fun _ => K) b () S
  unit H b := E.unit (fun _ : Unit => _) (fun _ => Unit) H b
  comp := by
    intro I A H b g
    rw [terminal_stage]
    have h := E.comp (fun _ : Unit => A) (fun _ : Unit => I)
      (fun _ => Unit) H b (fun _ => g)
    rw [stage_reindex] at h
    exact h

/-- The all-context split powerset/families extension structure is impossible. -/
theorem no_indexed_dke : IsEmpty SourceDKE :=
  ⟨fun E => VakarAdapter.no_source_dke.false (restrict E)⟩

end MinervaOrder.VakarIndexed

/-- info: 'MinervaOrder.VakarIndexed.extendedArrow_unit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarIndexed.extendedArrow_unit

/-- info: 'MinervaOrder.VakarIndexed.comprehension_transport' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.VakarIndexed.comprehension_transport

/-- info: 'MinervaOrder.VakarIndexed.outer_inner' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.VakarIndexed.outer_inner

/-- info: 'MinervaOrder.VakarIndexed.stage_reindex' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarIndexed.stage_reindex

/-- info: 'MinervaOrder.VakarIndexed.no_indexed_dke' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarIndexed.no_indexed_dke

/-- info: 'MinervaOrder.VakarIndexed.restrictMaps' does not depend on any axioms -/
#guard_msgs in
#print axioms MinervaOrder.VakarIndexed.restrictMaps

/-- info: 'MinervaOrder.VakarIndexed.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.VakarIndexed.restrict
