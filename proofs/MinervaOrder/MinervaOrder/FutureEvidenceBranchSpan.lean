import MinervaOrder.FutureEvidenceExhaustiveSearch

/-!
# Branch factorization and the support quotient of enumerable spans

Enumerable displays are stable under pure pullback, and search satisfies the
Beck-Chevalley equation for the pullback square as an equality of programs.

Every strict program `k : D ⟶ T A` has a branch object: the pairs of an input
and one of its current results. Its input projection is enumerable, and `k` is
the search of the input projection followed by the output projection. The order
of programs is inclusion of branch objects.

A span with an enumerable left leg denotes the program that searches the left
leg and projects along the right leg. The denotation reads the support of the
span at every world: the pairs of an input and an output joined by some apex
element. Two spans denote the same program exactly when they have the same
support, and one denotation is below another exactly under inclusion of
supports. Every program is the denotation of its branch span, and composition
of spans by pure pullback denotes Kleisli composition.

The consequence for program design is direct. A witness held at the apex of a
span is not an observation of the denoted program. It survives only when the
right leg returns it.

Boundary: the base category has world arrows only, as in
`FutureEvidenceExhaustiveSearch`.
-/

namespace MinervaOrder.FutureEvidence

open CategoryTheory

universe u

variable {C : Type u} [Category.{u} C] {A B D E X : C ⥤ Type u}

/-- The pure pullback of two value maps, as a diagram of pairs. -/
def purePullback (g : X ⟶ A) (p : E ⟶ A) : C ⥤ Type u where
  obj c := {xe : X.obj c × E.obj c // g.app c xe.1 = p.app c xe.2}
  map f := ↾fun s => ⟨(X.map f s.1.1, E.map f s.1.2), by
    rw [g.naturality_apply, p.naturality_apply, s.2]⟩
  map_id c := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    exact Prod.ext (X.map_id_apply c s.1.1) (E.map_id_apply c s.1.2)
  map_comp f h := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    exact Prod.ext (X.map_comp_apply f h s.1.1) (E.map_comp_apply f h s.1.2)

/-- The projection of the pullback to the substituting diagram. -/
def purePullback.fst (g : X ⟶ A) (p : E ⟶ A) : purePullback g p ⟶ X where
  app _ := ↾fun s => s.1.1
  naturality _ _ _ := rfl

/-- The projection of the pullback to the display. -/
def purePullback.snd (g : X ⟶ A) (p : E ⟶ A) : purePullback g p ⟶ E where
  app _ := ↾fun s => s.1.2
  naturality _ _ _ := rfl

theorem purePullback.condition (g : X ⟶ A) (p : E ⟶ A) :
    purePullback.fst g p ≫ g = purePullback.snd g p ≫ p := by
  ext c s
  exact s.2

namespace Enumeration

open Program

/-- Enumerable displays are stable under pure pullback. The fiber over `x` is the fiber of
the display over the image of `x`. -/
def pullback (g : X ⟶ A) {p : E ⟶ A} (enum : Enumeration p) :
    Enumeration (purePullback.fst g p) where
  fiber c x := (enum.fiber c (g.app c x)).attach.map
    ⟨fun e => ⟨(x, e.1), ((enum.mem_fiber c _ e.1).mp e.2).symm⟩, by
      intro e e' same
      apply Subtype.ext
      exact congrArg (fun s : (purePullback g p).obj c => s.1.2) same⟩
  mem_fiber c x s := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨e, -, rfl⟩
      rfl
    · intro same
      change s.1.1 = x at same
      subst same
      refine ⟨⟨s.1.2, (enum.mem_fiber c _ _).mpr s.2.symm⟩, Finset.mem_attach _ _, ?_⟩
      rfl

/-- Beck-Chevalley for search, as an equality of programs: search the pulled-back display and
project to the display, or substitute and search. -/
theorem pullback_search (g : X ⟶ A) {p : E ⟶ A} (enum : Enumeration p) :
    (enum.pullback g).search ⋆ pure (purePullback.snd g p) = g ≫ enum.search := by
  apply ext_mem
  intro c d x f e
  rw [star_pure, mem_map]
  change _ ↔ e ∈ (enum.search.app c (g.app c x)).app f
  rw [mem_search]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [mem_search] at hs
    change s.1.1 = X.map f x at hs
    change p.app d s.1.2 = A.map f (g.app c x)
    rw [← s.2, hs, g.naturality_apply]
  · intro same
    have condition : g.app d (X.map f x) = p.app d e := by
      rw [same, g.naturality_apply]
    refine ⟨⟨(X.map f x, e), condition⟩, ?_, rfl⟩
    rw [mem_search]
    rfl

end Enumeration

namespace Program

/-- The branch object of a program: an input together with one of its current results. -/
def branch (k : Program D A) : C ⥤ Type u where
  obj c := {xa : D.obj c × A.obj c // xa.2 ∈ (k.app c xa.1).app (𝟙 c)}
  map {c d} f := ↾fun s => ⟨(D.map f s.1.1, A.map f s.1.2), by
    rw [app_current]
    have step := (k.app c s.1.1).transport (𝟙 c) f s.2
    rwa [Category.id_comp] at step⟩
  map_id c := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    exact Prod.ext (D.map_id_apply c s.1.1) (A.map_id_apply c s.1.2)
  map_comp f h := by
    apply ConcreteCategory.hom_ext
    intro s
    apply Subtype.ext
    exact Prod.ext (D.map_comp_apply f h s.1.1) (A.map_comp_apply f h s.1.2)

/-- The input projection of the branch object. -/
def branchInput (k : Program D A) : k.branch ⟶ D where
  app _ := ↾fun s => s.1.1
  naturality _ _ _ := rfl

/-- The output projection of the branch object. -/
def branchOutput (k : Program D A) : k.branch ⟶ A where
  app _ := ↾fun s => s.1.2
  naturality _ _ _ := rfl

/-- The input projection of the branch object is enumerable: the fiber over an input is its
current component. -/
def branchEnumeration (k : Program D A) : Enumeration k.branchInput where
  fiber c x := ((k.app c x).app (𝟙 c)).attach.map
    ⟨fun a => ⟨(x, a.1), a.2⟩, by
      intro a a' same
      apply Subtype.ext
      exact congrArg (fun s : k.branch.obj c => s.1.2) same⟩
  mem_fiber c x s := by
    rw [Finset.mem_map]
    constructor
    · rintro ⟨a, -, rfl⟩
      rfl
    · intro same
      change s.1.1 = x at same
      subst same
      exact ⟨⟨s.1.2, s.2⟩, Finset.mem_attach _ _, rfl⟩

/-- Canonical branch factorization: a program is the search of its branch input projection
followed by the branch output projection. -/
theorem branch_factorization (k : Program D A) :
    k.branchEnumeration.search ⋆ pure k.branchOutput = k := by
  apply ext_mem
  intro c d x f a
  rw [star_pure, mem_map]
  constructor
  · rintro ⟨s, hs, rfl⟩
    rw [Enumeration.mem_search] at hs
    change s.1.1 = D.map f x at hs
    have member := s.2
    rw [hs, app_current] at member
    exact member
  · intro member
    have current : a ∈ (k.app d (D.map f x)).app (𝟙 d) := by rwa [app_current]
    refine ⟨⟨(D.map f x, a), current⟩, ?_, rfl⟩
    rw [Enumeration.mem_search]
    rfl

/-- The order of programs is inclusion of current components. World naturality rebuilds
every future component from the current components at the future worlds. -/
theorem le_iff_current (k l : Program D A) :
    Le k l ↔ ∀ (c : C) (x : D.obj c), (k.app c x).app (𝟙 c) ⊆ (l.app c x).app (𝟙 c) := by
  constructor
  · intro below c x
    exact below c x c (𝟙 c)
  · intro current c x d f
    rw [← app_current k x f, ← app_current l x f]
    exact current d (D.map f x)

end Program

/-- A span of value diagrams with an enumerable left leg. -/
structure EnumerableSpan (D A : C ⥤ Type u) where
  apex : C ⥤ Type u
  left : apex ⟶ D
  right : apex ⟶ A
  enumeration : Enumeration left

namespace EnumerableSpan

open Program

/-- The denoted program: search the left leg, project along the right leg. -/
noncomputable def den (S : EnumerableSpan D A) : Program D A :=
  S.enumeration.search ⋆ pure S.right

/-- The support of a span at a world: the pairs joined by some apex element. -/
def Supports (S : EnumerableSpan D A) (c : C) (x : D.obj c) (a : A.obj c) : Prop :=
  ∃ e : S.apex.obj c, S.left.app c e = x ∧ S.right.app c e = a

/-- The denotation at a future arrow is the support at the future world over the
transported input. -/
theorem mem_den (S : EnumerableSpan D A) {c d : C} (x : D.obj c) (f : c ⟶ d) (a : A.obj d) :
    a ∈ (S.den.app c x).app f ↔ S.Supports d (D.map f x) a := by
  change a ∈ ((S.enumeration.search ⋆ pure S.right).app c x).app f ↔ _
  rw [star_pure, mem_map]
  constructor
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, (S.enumeration.mem_search x f e).mp he, rfl⟩
  · rintro ⟨e, he, rfl⟩
    exact ⟨e, (S.enumeration.mem_search x f e).mpr he, rfl⟩

/-- The current component of the denotation is the support. -/
theorem mem_den_current (S : EnumerableSpan D A) {c : C} (x : D.obj c) (a : A.obj c) :
    a ∈ (S.den.app c x).app (𝟙 c) ↔ S.Supports c x a := by
  rw [mem_den, D.map_id_apply]

/-- One denotation is below another exactly under inclusion of supports. -/
theorem den_le_iff (S S' : EnumerableSpan D A) :
    Le S.den S'.den ↔ ∀ (c : C) (x : D.obj c) (a : A.obj c),
      S.Supports c x a → S'.Supports c x a := by
  rw [le_iff_current]
  constructor
  · intro below c x a supported
    exact (S'.mem_den_current x a).mp (below c x ((S.mem_den_current x a).mpr supported))
  · intro included c x a member
    exact (S'.mem_den_current x a).mpr (included c x a ((S.mem_den_current x a).mp member))

/-- Two spans denote the same program exactly when they have the same support. The apex and
its witnesses are not observable. -/
theorem den_eq_iff (S S' : EnumerableSpan D A) :
    S.den = S'.den ↔ ∀ (c : C) (x : D.obj c) (a : A.obj c),
      S.Supports c x a ↔ S'.Supports c x a := by
  constructor
  · intro same c x a
    rw [← S.mem_den_current, ← S'.mem_den_current, same]
  · intro same
    exact Le.antisymm ((den_le_iff S S').mpr fun c x a => (same c x a).mp)
      ((den_le_iff S' S).mpr fun c x a => (same c x a).mpr)

/-- The branch span of a program. -/
def ofProgram (k : Program D A) : EnumerableSpan D A :=
  ⟨k.branch, k.branchInput, k.branchOutput, k.branchEnumeration⟩

/-- Every program is the denotation of its branch span. -/
theorem den_ofProgram (k : Program D A) : (ofProgram k).den = k := k.branch_factorization

/-- The support of the branch span is the current component of the program. -/
theorem ofProgram_supports (k : Program D A) (c : C) (x : D.obj c) (a : A.obj c) :
    (ofProgram k).Supports c x a ↔ a ∈ (k.app c x).app (𝟙 c) := by
  rw [← mem_den_current, den_ofProgram]

/-- A span has the same denotation as the branch span of its denotation. The branch span is
the normal form of the support quotient. -/
theorem den_ofProgram_den (S : EnumerableSpan D A) : (ofProgram S.den).den = S.den :=
  den_ofProgram S.den

/-- The identity span. -/
def id (D : C ⥤ Type u) : EnumerableSpan D D := ⟨D, 𝟙 D, 𝟙 D, Enumeration.id D⟩

/-- The identity span denotes the unit program. -/
theorem den_id (D : C ⥤ Type u) : (id D).den = pure (𝟙 D) := by
  change (Enumeration.id D).search ⋆ pure (𝟙 D) = pure (𝟙 D)
  rw [Enumeration.id_search, pure_star]
  rfl

/-- Composition of spans by pure pullback. The left leg is enumerable by pullback stability
and closure under composition. -/
noncomputable def comp (S : EnumerableSpan D A) (S' : EnumerableSpan A B) :
    EnumerableSpan D B where
  apex := purePullback S.right S'.left
  left := purePullback.fst S.right S'.left ≫ S.left
  right := purePullback.snd S.right S'.left ≫ S'.right
  enumeration := (S'.enumeration.pullback S.right).comp S.enumeration

/-- The support of a composite span is the relational composite of the supports. -/
theorem comp_supports (S : EnumerableSpan D A) (S' : EnumerableSpan A B) (c : C)
    (x : D.obj c) (b : B.obj c) :
    (S.comp S').Supports c x b ↔ ∃ a, S.Supports c x a ∧ S'.Supports c a b := by
  constructor
  · rintro ⟨s, hx, hb⟩
    exact ⟨S.right.app c s.1.1, ⟨s.1.1, hx, rfl⟩, ⟨s.1.2, s.2.symm, hb⟩⟩
  · rintro ⟨a, ⟨e, hx, ha⟩, ⟨e', ha', hb⟩⟩
    exact ⟨⟨(e, e'), ha.trans ha'.symm⟩, hx, hb⟩

/-- Composition of spans denotes Kleisli composition. -/
theorem den_comp (S : EnumerableSpan D A) (S' : EnumerableSpan A B) :
    (S.comp S').den = S.den ⋆ S'.den := by
  apply ext_mem
  intro c d x f b
  rw [mem_den, comp_supports, mem_star]
  constructor
  · rintro ⟨a, first, second⟩
    exact ⟨a, (S.mem_den x f a).mpr first, (S'.mem_den_current a b).mpr second⟩
  · rintro ⟨a, first, second⟩
    exact ⟨a, (S.mem_den x f a).mp first, (S'.mem_den_current a b).mp second⟩

end EnumerableSpan

end MinervaOrder.FutureEvidence

/-- info: 'MinervaOrder.FutureEvidence.purePullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.purePullback

/-- info: 'MinervaOrder.FutureEvidence.purePullback.fst' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.purePullback.fst

/-- info: 'MinervaOrder.FutureEvidence.purePullback.snd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.purePullback.snd

/-- info: 'MinervaOrder.FutureEvidence.purePullback.condition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.purePullback.condition

/-- info: 'MinervaOrder.FutureEvidence.Enumeration.pullback' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Enumeration.pullback

/-- info: 'MinervaOrder.FutureEvidence.Enumeration.pullback_search' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Enumeration.pullback_search

/-- info: 'MinervaOrder.FutureEvidence.Program.branch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.branch

/-- info: 'MinervaOrder.FutureEvidence.Program.branchInput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.branchInput

/-- info: 'MinervaOrder.FutureEvidence.Program.branchOutput' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.branchOutput

/-- info: 'MinervaOrder.FutureEvidence.Program.branchEnumeration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.branchEnumeration

/-- info: 'MinervaOrder.FutureEvidence.Program.branch_factorization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.branch_factorization

/-- info: 'MinervaOrder.FutureEvidence.Program.le_iff_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.Program.le_iff_current

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.den

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.Supports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.Supports

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.mem_den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.mem_den

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.mem_den_current' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.mem_den_current

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.den_le_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.den_le_iff

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.den_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.den_eq_iff

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.ofProgram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.ofProgram

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.den_ofProgram' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.den_ofProgram

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.ofProgram_supports' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.ofProgram_supports

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.den_ofProgram_den' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.den_ofProgram_den

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.id

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.den_id' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.den_id

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.comp

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.comp_supports' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.comp_supports

/-- info: 'MinervaOrder.FutureEvidence.EnumerableSpan.den_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms MinervaOrder.FutureEvidence.EnumerableSpan.den_comp
