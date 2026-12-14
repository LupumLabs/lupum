import MinervaOrder.FutureEvidenceAssignment
import MinervaOrder.FutureEvidenceTailSubstitution

/-!
# Coherent finite choices over supported assignments

The preceding assignment bounds a choice at every future witness. Restriction
keeps both numbers, so the finite index stays tied to that same witness.
-/

namespace MinervaOrder.FutureEvidence.Assignment

open CategoryTheory FunctorToTypesSlice RestrictedEvidence Refinement

universe u

variable {C : Type u} [Category.{u} C] {A : C ⥤ Type u}

structure Selection {c : C} {R : Behavior A c} (bound : Assignment R) where
  values : Assignment R
  bounded : ∀ {d : C} (f : c ⟶ d) (a : A.obj d) (member : a ∈ R.app f),
    values.app f a member ≤ bound.app f a member

namespace Selection

@[ext]
theorem ext {c : C} {R : Behavior A c} {bound : Assignment R}
    {s t : Selection bound} (values : s.values = t.values) : s = t := by
  cases s
  cases t
  cases values
  rfl

def app {c d : C} {R : Behavior A c} {bound : Assignment R}
    (s : Selection bound) (f : c ⟶ d) (a : A.obj d) (member : a ∈ R.app f) :
    Fin (bound.app f a member + 1) :=
  ⟨s.values.app f a member, Nat.lt_succ_of_le (s.bounded f a member)⟩

theorem app_coherent {c d e : C} {R : Behavior A c} {bound : Assignment R}
    (s : Selection bound) (f : c ⟶ d) (g : d ⟶ e) (a : A.obj d) (member : a ∈ R.app f) :
    Fin.cast (congrArg (· + 1) (bound.coherent f g a member))
      (s.app (f ≫ g) (A.map g a) (R.transport f g member)) = s.app f a member :=
  Fin.ext (s.values.coherent f g a member)

def read {c : C} {R : Behavior A c} {bound : Assignment R}
    (s : Selection bound) (w : (support A).obj ⟨c, R⟩) : Fin (lookup bound w + 1) :=
  s.app (𝟙 c) w.val w.property

def world {c d : C} {R : Behavior A c} {S : Behavior A d}
    (h : c ⟶ d) (same : R.restrict h = S) {bound : Assignment R}
    (s : Selection bound) : Selection (Assignment.world h same bound) where
  values := Assignment.world h same s.values
  bounded f a _ := s.bounded (h ≫ f) a _

def restrict {c : C} {R S : Behavior A c} (incl : S.Included R)
    {bound : Assignment R} (s : Selection bound) : Selection (Assignment.restrict incl bound) where
  values := Assignment.restrict incl s.values
  bounded f a member := s.bounded f a (incl _ f member)

theorem read_restrict {c : C} {R S : Behavior A c} (incl : S.Included R)
    {bound : Assignment R} (s : Selection bound) (w : (support A).obj ⟨c, S⟩) :
    (s.restrict incl).read w = s.read (inc incl w) := rfl

def zero {c : C} {R : Behavior A c} (bound : Assignment R) : Selection bound where
  values := { app _ _ _ := 0, coherent _ _ _ _ := rfl }
  bounded _ _ _ := Nat.zero_le _

def diagonal {c : C} {R : Behavior A c} (bound : Assignment R) : Selection bound where
  values := bound
  bounded _ _ _ := Nat.le_refl _

theorem read_zero {c : C} {R : Behavior A c} (bound : Assignment R)
    (w : (support A).obj ⟨c, R⟩) : ((zero bound).read w).val = 0 := rfl

theorem read_diagonal {c : C} {R : Behavior A c} (bound : Assignment R)
    (w : (support A).obj ⟨c, R⟩) : ((diagonal bound).read w).val = lookup bound w := rfl

abbrev Context {c : C} (R : Behavior A c) := Σ bound : Assignment R, Selection bound

private theorem context_ext {c : C} {R : Behavior A c} {s t : Context R}
    (bound : s.1 = t.1) (values : s.2.values = t.2.values) : s = t := by
  rcases s with ⟨bound₁, s⟩
  rcases t with ⟨bound₂, t⟩
  dsimp only at bound values
  subst bound₂
  exact Sigma.ext rfl (heq_of_eq (ext values))

def context (A : C ⥤ Type u) : (FutureEvidence.diagram A).Elements ⥤ Type u where
  obj x := Context x.2
  map {_ _} h := ↾fun s => ⟨Assignment.world h.val h.property s.1, s.2.world h.val h.property⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro s
    apply context_ext
    · apply Assignment.ext
      intro d f a member
      exact s.1.app_congr (Category.id_comp f)
    · apply Assignment.ext
      intro d f a member
      exact s.2.values.app_congr (Category.id_comp f)
  map_comp h k := by
    apply ConcreteCategory.hom_ext
    intro s
    apply context_ext
    · apply Assignment.ext
      intro d f a member
      exact s.1.app_congr (Category.assoc h.val k.val f)
    · apply Assignment.ext
      intro d f a member
      exact s.2.values.app_congr (Category.assoc h.val k.val f)

def tail (A : C ⥤ Type u) : NegativeTail (context A) where
  restriction := {
    app p := ↾fun s => ⟨Assignment.restrict p.2.included s.1, s.2.restrict p.2.included⟩
    naturality _ _ _ := rfl }
  identity _ _ _ := rfl
  composition _ _ _ := rfl

def boundProjection (A : C ⥤ Type u) : NegativeMap (tail A) (assignTail A) where
  map := { app _ := ↾Sigma.fst, naturality _ _ _ := rfl }
  preserves := rfl

def valuesProjection (A : C ⥤ Type u) : NegativeMap (tail A) (assignTail A) where
  map := { app _ := ↾fun s => s.2.values, naturality _ _ _ := rfl }
  preserves := rfl

theorem restrict_bound (c : C) (p : Refinement A c) (s : Context p.upper) :
    ((tail A).restriction.app ⟨c, p⟩ s).1 = Assignment.restrict p.included s.1 := rfl

theorem restrict_read (c : C) (p : Refinement A c) (s : Context p.upper)
    (w : (support A).obj ⟨c, p.lower⟩) :
    ((tail A).restriction.app ⟨c, p⟩ s).2.read w = s.2.read (inc p.included w) := rfl

theorem read_map {x y : (FutureEvidence.diagram A).Elements} (h : x ⟶ y)
    (s : (context A).obj x) (w : (support A).obj x) :
    (((context A).map h s).2.read ((support A).map h w)).val = (s.2.read w).val :=
  lookup_map h s.2.values w

theorem read_bound_map {x y : (FutureEvidence.diagram A).Elements} (h : x ⟶ y)
    (s : (context A).obj x) (w : (support A).obj x) :
    lookup ((context A).map h s).1 ((support A).map h w) = lookup s.1 w :=
  lookup_map h s.1 w

theorem read_cast_map {x y : (FutureEvidence.diagram A).Elements} (h : x ⟶ y)
    (s : (context A).obj x) (w : (support A).obj x) :
    Fin.cast (congrArg (· + 1) (read_bound_map h s w))
      (((context A).map h s).2.read ((support A).map h w)) = s.2.read w :=
  Fin.ext (read_map h s w)

theorem read_zero_bound {c : C} {R : Behavior A c} {bound : Assignment R}
    (s : Selection bound) (w : (support A).obj ⟨c, R⟩) (bound_zero : lookup bound w = 0) :
    Fin.cast (congrArg (· + 1) bound_zero) (s.read w) = (0 : Fin 1) := by
  apply Fin.ext
  have bounded : lookup s.values w ≤ lookup bound w := s.bounded (𝟙 c) w.val w.property
  rw [bound_zero] at bounded
  exact Nat.eq_zero_of_le_zero bounded

end Selection
end MinervaOrder.FutureEvidence.Assignment

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.ext

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.app' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.app

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.app_coherent' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.app_coherent

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.read' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.read

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.world' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.world

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.restrict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.restrict

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.read_restrict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.read_restrict

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.zero

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.diagonal' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.diagonal

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.read_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.read_zero

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.read_diagonal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.read_diagonal

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.Context' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.Context

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.context' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.context

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.tail

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.boundProjection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.boundProjection

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.valuesProjection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.valuesProjection

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.restrict_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.restrict_bound

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.restrict_read' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.restrict_read

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.read_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.read_map

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.read_bound_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.read_bound_map

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.read_cast_map' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.read_cast_map

/-- info: 'MinervaOrder.FutureEvidence.Assignment.Selection.read_zero_bound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Assignment.Selection.read_zero_bound
