/-!
# A model of the Lean import-boundary policy

Standalone, core Lean 4.31.0 only. Check with plain `lean Model.lean` (no Lake, no imports).

Contents:

1. Reachability over an arbitrary edge relation, and the constraint shapes of hypothesis H2:
   `noPath A B` and `closedIn r S`, plus the direct-edge shape `noEdge A B`.
2. Non-expressibility: a cover lemma, and two instances on three vertices. The direct-edge
   whitelist (used by most hand-written closures) and the "only the root may import X" rule
   (used by the nested-assignment closure) cannot be stated by `noPath`/`closedIn` sets.
   2b. The repair: one guarded-path shape covers `noPath`, `closedIn`, `noEdge` and both
   counterexample rules.
3. Monotonicity (H5): every conjunction of `noPath`, `closedIn` and `noEdge` survives the
   removal of edges and of vertices; exact import lists and positive reachability do not.
4. Lanes (H1, H4): a lane relation bounds reachability by its reflexive-transitive closure;
   it can prove "no public root reaches an optional leaf" only when that closure separates
   their lanes, and it cannot when they share a lane whose relation is reflexive.
   4b. The proposed statement (edge predicate, public roots, guarded closures) is antitone,
   and no set of guarded constraints states an exact import list.
5. Executable layer: the script's eight lanes and thirteen target classes as data, checked
   against the script's own regression fixtures; closure certificates with a soundness
   proof; exhaustive searches: H2 expressibility on three and four vertices, monotonicity,
   and lanes against the public-roots property on four vertices.

Nothing here uses `sorry`; `#print axioms` lines at the end report the footprint.
-/

namespace BoundaryPolicy

/-! ## 1. Reachability and constraint shapes -/

section Reach
variable {V : Type}

/-- Reflexive-transitive reachability along `E`. -/
inductive Reach (E : V → V → Prop) : V → V → Prop
  | refl (a : V) : Reach E a a
  | step {a b c : V} : E a b → Reach E b c → Reach E a c

theorem Reach.trans {E : V → V → Prop} {a b c : V} :
    Reach E a b → Reach E b c → Reach E a c := by
  intro h1 h2
  induction h1 with
  | refl => exact h2
  | step e _ ih => exact Reach.step e (ih h2)

theorem Reach.single {E : V → V → Prop} {a b : V} (e : E a b) : Reach E a b :=
  Reach.step e (Reach.refl b)

theorem Reach.mono {E F : V → V → Prop} (h : ∀ a b, E a b → F a b) {a b : V} :
    Reach E a b → Reach F a b := by
  intro r
  induction r with
  | refl => exact Reach.refl _
  | step e _ ih => exact Reach.step (h _ _ e) ih

/-- Induction principle used with decidable predicates on finite vertex sets. -/
theorem Reach.closed {E : V → V → Prop} (Q : V → V → Prop) (hrefl : ∀ a, Q a a)
    (hstep : ∀ a b c, E a b → Q b c → Q a c) {a b : V} : Reach E a b → Q a b := by
  intro r
  induction r with
  | refl a => exact hrefl a
  | step e _ ih => exact hstep _ _ _ e ih

/-- The constraint shapes. `noPath` and `closedIn` are H2's two shapes; `noEdge` is the
direct-edge shape that H2's repair adds. -/
inductive Shape (V : Type) where
  | noPath (A B : V → Prop)
  | closedIn (r : V) (S : V → Prop)
  | noEdge (A B : V → Prop)

def Shape.Sat (E : V → V → Prop) : Shape V → Prop
  | .noPath A B => ∀ a b, A a → B b → ¬ Reach E a b
  | .closedIn r S => ∀ v, Reach E r v → S v
  | .noEdge A B => ∀ a b, A a → B b → ¬ E a b

/-- A shape built from the two reachability forms only. -/
def Shape.IsReach : Shape V → Prop
  | .noPath _ _ => True
  | .closedIn _ _ => True
  | .noEdge _ _ => False

/-- `P` is stated exactly by a finite set of H2's two shapes. -/
def ReachExpressible (P : (V → V → Prop) → Prop) : Prop :=
  ∃ cs : List (Shape V), (∀ c ∈ cs, c.IsReach) ∧ ∀ E, (P E ↔ ∀ c ∈ cs, c.Sat E)

end Reach

/-! ## 2. Non-expressibility -/

section Cover
variable {V : Type}

/-- Cover lemma. A reachability shape that a graph `G` violates is violated by one reachable
pair of `G`. If every reachable pair of `G` is reachable in some graph satisfying `P`, while
`G` itself does not satisfy `P`, then no set of reachability shapes states `P`. -/
theorem not_reachExpressible_of_cover (P : (V → V → Prop) → Prop) (G : V → V → Prop)
    (Hs : List (V → V → Prop)) (hG : ¬ P G) (hHs : ∀ H ∈ Hs, P H)
    (hcover : ∀ a b, Reach G a b → ∃ H ∈ Hs, Reach H a b) : ¬ ReachExpressible P := by
  intro ⟨cs, hreach, hiff⟩
  have hnot : ¬ ∀ c ∈ cs, c.Sat G := fun h => hG ((hiff G).2 h)
  apply hnot
  intro c hc
  match c, hreach c hc with
  | .noPath A B, _ =>
    intro a b ha hb r
    obtain ⟨H, hH, rH⟩ := hcover a b r
    exact ((hiff H).1 (hHs H hH) (.noPath A B) hc) a b ha hb rH
  | .closedIn x S, _ =>
    intro v r
    obtain ⟨H, hH, rH⟩ := hcover x v r
    exact ((hiff H).1 (hHs H hH) (.closedIn x S) hc) v rH

end Cover

/-- Edge relations on `Fin n` given by Boolean tables. -/
abbrev BRel (n : Nat) := Fin n → Fin n → Bool

abbrev BRel.toProp {n : Nat} (g : BRel n) : Fin n → Fin n → Prop := fun a b => g a b = true

/-- Three named vertices: a root `r`, an intermediate `y`, a target `x`. -/
def vr : Fin 3 := 0
def vy : Fin 3 := 1
def vx : Fin 3 := 2

def g_rx : BRel 3 := fun a b => a == vr && b == vx
def g_ry : BRel 3 := fun a b => a == vr && b == vy
def g_yx : BRel 3 := fun a b => a == vy && b == vx
def g_ryx : BRel 3 := fun a b => g_ry a b || g_yx a b

theorem reach_ryx_cover (a b : Fin 3) (r : Reach g_ryx.toProp a b) :
    a = b ∨ (g_rx a b = true) ∨ (g_ry a b = true) ∨ (g_yx a b = true) := by
  refine Reach.closed (E := g_ryx.toProp)
    (fun a b => a = b ∨ (g_rx a b = true) ∨ (g_ry a b = true) ∨ (g_yx a b = true))
    (fun a => Or.inl rfl) ?_ r
  intro a b c e q
  revert a b c
  unfold BRel.toProp
  decide

theorem reach_rx_cover (a b : Fin 3) (r : Reach g_rx.toProp a b) :
    a = b ∨ g_rx a b = true := by
  refine Reach.closed (E := g_rx.toProp) (fun a b => a = b ∨ g_rx a b = true)
    (fun a => Or.inl rfl) ?_ r
  intro a b c e q
  revert a b c
  unfold BRel.toProp
  decide

theorem g_rx_eq : ∀ a b : Fin 3, g_rx a b = true → a = vr ∧ b = vx := by decide
theorem g_rx_into_x : ∀ y : Fin 3, g_rx y vx = true → y = vr := by decide
theorem g_ry_not_into_x : ∀ y : Fin 3, g_ry y vx = false := by decide
theorem g_yx_r_leaf : ∀ b : Fin 3, g_yx vr b = false := by decide

/-- The direct-edge whitelist rule: `r` must not import `x` directly (it may reach `x`
through other modules). Every profile, Vave and prepared-denial closure has rules of this
kind (`case "$source:$dependency"` with an error default). -/
def NoDirectEdge (E : Fin 3 → Fin 3 → Prop) : Prop := ¬ E vr vx

theorem noDirectEdge_not_reachExpressible : ¬ ReachExpressible NoDirectEdge := by
  apply not_reachExpressible_of_cover NoDirectEdge g_rx.toProp [g_ryx.toProp]
  · intro h; exact h (by decide)
  · intro H hH
    simp only [List.mem_singleton] at hH
    subst hH
    intro h; exact absurd h (by decide)
  · intro a b r
    refine ⟨g_ryx.toProp, List.mem_singleton.2 rfl, ?_⟩
    rcases reach_rx_cover a b r with h | h
    · subst h; exact Reach.refl _
    · obtain ⟨ha, hb⟩ := g_rx_eq a b h
      subst ha; subst hb
      exact Reach.step (b := vy) (by decide) (Reach.single (by decide))

/-- The nested-assignment rule for `NestedSuppliedTransportSubstitution.lean`: only the
closure's root may import `x`; no other module of the closure may (the script tests
`[ "$source" != "$root" ]`). Equivalently: no path of length two or more from `r` to `x`. -/
def OnlyRootImports (E : Fin 3 → Fin 3 → Prop) : Prop := ∀ y, Reach E vr y → E y vx → y = vr

theorem onlyRootImports_not_reachExpressible : ¬ ReachExpressible OnlyRootImports := by
  apply not_reachExpressible_of_cover OnlyRootImports g_ryx.toProp
    [g_rx.toProp, g_ry.toProp, g_yx.toProp]
  · intro h
    have := h vy (Reach.single (by decide)) (by decide)
    exact absurd this (by decide)
  · intro H hH
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hH
    rcases hH with h | h | h <;> subst h <;> intro y ry e
    · exact g_rx_into_x y e
    · exact absurd e (by simp [BRel.toProp, g_ry_not_into_x y])
    · refine Reach.closed (E := g_yx.toProp) (fun a b => a = vr → b = vr) (fun _ h => h)
        ?_ ry rfl
      intro a b c e' _ ha
      subst ha
      exact absurd e' (by simp [BRel.toProp, g_yx_r_leaf b])
  · intro a b r
    rcases reach_ryx_cover a b r with h | h | h | h
    · subst h; exact ⟨g_rx.toProp, by simp, Reach.refl _⟩
    · exact ⟨g_rx.toProp, by simp, Reach.single h⟩
    · exact ⟨g_ry.toProp, by simp, Reach.single h⟩
    · exact ⟨g_yx.toProp, by simp, Reach.single h⟩

/-! ## 2b. The repair: one guarded-path shape

`Guarded A B T F`: no path from `A` to `B` of length at least one whose edges before the last
lie in a fixed edge set `T` and whose last edge lies in a fixed edge set `F`. With `T` and `F`
total it is `noPath` (minus the length-zero case); with `T` empty it is `noEdge`; the
"only the root may import `x`" rule takes `F` = edges not leaving the root; a closure that stops
at an edge (the profile closures' `continue` edges, the nested-assignment recursion cut) drops
that edge from `T`. Every shape of this kind is antitone (section 3). -/

section Guarded
variable {V : Type}

inductive GPath (E T F : V → V → Prop) : V → V → Prop
  | last {a b : V} : E a b → F a b → GPath E T F a b
  | step {a b c : V} : E a b → T a b → GPath E T F b c → GPath E T F a c

def Guarded (A B : V → Prop) (T F : V → V → Prop) (E : V → V → Prop) : Prop :=
  ∀ a b, A a → B b → ¬ GPath E T F a b

theorem gpath_top_iff {E F : V → V → Prop} {a b : V} :
    GPath E (fun _ _ => True) F a b ↔ ∃ y, Reach E a y ∧ E y b ∧ F y b := by
  constructor
  · intro h
    induction h with
    | last e f => exact ⟨_, Reach.refl _, e, f⟩
    | step e _ _ ih =>
      obtain ⟨y, r, e', f'⟩ := ih
      exact ⟨y, Reach.step e r, e', f'⟩
  · intro ⟨y, r, e, f⟩
    induction r with
    | refl => exact GPath.last e f
    | step e' _ ih => exact GPath.step e' trivial (ih e f)

theorem gpath_mono {E E' T F : V → V → Prop} (h : ∀ a b, E' a b → E a b) {a b : V} :
    GPath E' T F a b → GPath E T F a b := by
  intro g
  induction g with
  | last e f => exact GPath.last (h _ _ e) f
  | step e t _ ih => exact GPath.step (h _ _ e) t ih

theorem guarded_antitone {A B : V → Prop} {T F E E' : V → V → Prop}
    (h : ∀ a b, E' a b → E a b) : Guarded A B T F E → Guarded A B T F E' :=
  fun hg a b ha hb g => hg a b ha hb (gpath_mono h g)

/-- `noEdge` is the guarded shape with an empty traversal set. -/
theorem noEdge_iff_guarded (A B : V → Prop) (E : V → V → Prop) :
    (Shape.noEdge A B).Sat E ↔ Guarded A B (fun _ _ => False) (fun _ _ => True) E := by
  constructor
  · intro h a b ha hb g
    cases g with
    | last e _ => exact h a b ha hb e
    | step _ t _ => exact t
  · intro h a b ha hb e
    exact h a b ha hb (GPath.last e trivial)

theorem reach_last {E : V → V → Prop} {a c b : V} (e : E a c) (r : Reach E c b) :
    ∃ y, Reach E a y ∧ E y b := by
  induction r generalizing a with
  | refl => exact ⟨a, Reach.refl a, e⟩
  | step e2 _ ih =>
    obtain ⟨y, ry, ey⟩ := ih e2
    exact ⟨y, Reach.step e ry, ey⟩

/-- `noPath` is the guarded shape with total edge sets, plus disjointness for length zero. -/
theorem noPath_iff_guarded (A B : V → Prop) (E : V → V → Prop) :
    (Shape.noPath A B).Sat E ↔
      (∀ a, A a → ¬ B a) ∧ Guarded A B (fun _ _ => True) (fun _ _ => True) E := by
  constructor
  · intro h
    refine ⟨fun a ha hb => h a a ha hb (Reach.refl a), fun a b ha hb g => ?_⟩
    obtain ⟨y, r, e, _⟩ := gpath_top_iff.1 g
    exact h a b ha hb (Reach.trans r (Reach.single e))
  · intro ⟨h0, h⟩ a b ha hb r
    cases r with
    | refl => exact h0 a ha hb
    | step e r' =>
      apply h a b ha hb
      obtain ⟨y, ry, ey⟩ := reach_last e r'
      exact gpath_top_iff.2 ⟨y, ry, ey, trivial⟩

/-- `closedIn` is `noPath` from the root to the complement. -/
theorem closedIn_iff_noPath (r : V) (S : V → Prop) (E : V → V → Prop) :
    (Shape.closedIn r S).Sat E ↔ (Shape.noPath (· = r) (fun v => ¬ S v)).Sat E := by
  constructor
  · intro h a b ha hb reach
    subst ha
    exact hb (h b reach)
  · intro h v reach
    exact Classical.byContradiction fun hv => h r v rfl hv reach

end Guarded

/-- The three-vertex rules of section 2 are guarded shapes. -/
theorem noDirectEdge_guarded (E : Fin 3 → Fin 3 → Prop) :
    NoDirectEdge E ↔ Guarded (· = vr) (· = vx) (fun _ _ => False) (fun _ _ => True) E := by
  rw [← noEdge_iff_guarded]
  constructor
  · intro h a b ha hb e; subst ha; subst hb; exact h e
  · intro h e; exact h vr vx rfl rfl e

theorem onlyRootImports_guarded (E : Fin 3 → Fin 3 → Prop) :
    OnlyRootImports E ↔ Guarded (· = vr) (· = vx) (fun _ _ => True) (fun a _ => a ≠ vr) E := by
  constructor
  · intro h a b ha hb g
    subst ha; subst hb
    obtain ⟨y, r, e, f⟩ := gpath_top_iff.1 g
    exact f (h y r e)
  · intro h y r e
    exact Classical.byContradiction fun hy => h vr vx rfl rfl (gpath_top_iff.2 ⟨y, r, e, hy⟩)

/-! ## 3. Monotonicity (H5) -/

section Mono
variable {V : Type}

/-- Every shape is antitone in the edge relation: a subgraph of a passing graph passes. -/
theorem Shape.sat_antitone {E F : V → V → Prop} (hFE : ∀ a b, F a b → E a b) :
    ∀ c : Shape V, c.Sat E → c.Sat F
  | .noPath _ _, h => fun a b ha hb r => h a b ha hb (Reach.mono hFE r)
  | .closedIn _ _, h => fun v r => h v (Reach.mono hFE r)
  | .noEdge _ _, h => fun a b ha hb e => h a b ha hb (hFE a b e)

/-- Removing a vertex `w` (with all its edges) is a subgraph. -/
def removeVertex (E : V → V → Prop) (w : V) : V → V → Prop := fun a b => E a b ∧ a ≠ w ∧ b ≠ w

theorem Shape.sat_removeVertex {E : V → V → Prop} (w : V) (c : Shape V) (h : c.Sat E) :
    c.Sat (removeVertex E w) :=
  c.sat_antitone (fun _ _ h => h.1) h

/-- An exact direct-import list for `u` (the script's `check_owned_imports`). -/
def ExactImports (u : V) (X : V → Prop) (E : V → V → Prop) : Prop := ∀ v, E u v ↔ X v

/-- A positive reachability requirement (the live-cut check that a provider was reached by
the native sequence audit). -/
def MustReach (r t : V) (E : V → V → Prop) : Prop := Reach E r t

theorem exactImports_not_antitone :
    ∃ (E F : Fin 2 → Fin 2 → Prop), (∀ a b, F a b → E a b) ∧
      ExactImports 0 (fun v => v = 1) E ∧ ¬ ExactImports 0 (fun v => v = 1) F := by
  refine ⟨fun a b => a = 0 ∧ b = 1, fun _ _ => False, fun _ _ h => h.elim, ?_, ?_⟩
  · intro v; exact ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  · intro h; exact (h 1).2 rfl

theorem mustReach_not_antitone :
    ∃ (E F : Fin 2 → Fin 2 → Prop), (∀ a b, F a b → E a b) ∧
      MustReach 0 1 E ∧ ¬ MustReach 0 1 F := by
  refine ⟨fun a b => a = 0 ∧ b = 1, fun _ _ => False, fun _ _ h => h.elim,
    Reach.single ⟨rfl, rfl⟩, ?_⟩
  intro r
  have : (0 : Fin 2) = 1 := Reach.closed (E := fun _ _ => False) (fun a b => a = b)
    (fun _ => rfl) (fun _ _ _ e _ => e.elim) r
  exact absurd this (by decide)

end Mono

/-! ## 4. Lanes: what a lane relation can and cannot prove (H1, H4) -/

section Lanes
variable {V L : Type}

structure LanePolicy (V L : Type) where
  lane : V → L
  allowed : L → L → Prop

/-- The lane policy holds on a graph when every edge is allowed between the lanes of its ends. -/
def LanePolicy.Holds (p : LanePolicy V L) (E : V → V → Prop) : Prop :=
  ∀ a b, E a b → p.allowed (p.lane a) (p.lane b)

/-- Reachability in the graph is bounded by reachability in the lane relation. -/
theorem LanePolicy.reach_lane (p : LanePolicy V L) {E : V → V → Prop} (h : p.Holds E)
    {a b : V} (r : Reach E a b) : Reach p.allowed (p.lane a) (p.lane b) := by
  induction r with
  | refl => exact Reach.refl _
  | step e _ ih => exact Reach.step (h _ _ e) ih

/-- H4 under its stated assumption: if the reflexive-transitive closure of the lane relation
never leads from a public root's lane to an optional leaf's lane, the lane check alone
guarantees that no public root reaches an optional leaf. -/
theorem LanePolicy.public_roots_safe (p : LanePolicy V L) (Root Leaf : V → Prop)
    (hsep : ∀ r l, Root r → Leaf l → ¬ Reach p.allowed (p.lane r) (p.lane l))
    {E : V → V → Prop} (h : p.Holds E) : ∀ r l, Root r → Leaf l → ¬ Reach E r l :=
  fun r l hr hl reach => hsep r l hr hl (p.reach_lane h reach)

/-- The converse direction for one step: when a root's lane may import a leaf's lane, some
graph passes the lane check and has the root import the leaf. The real tree has this case:
`Minerva/Minerva/Affect.lean` (a public Lake root) and
`Minerva/Minerva/Affect/Geometry/VertexDescent.lean` (an optional leaf) are both in the
`semantic` lane, and `semantic` may import `semantic`. -/
theorem LanePolicy.cannot_protect (p : LanePolicy V L) (r l : V)
    (h : p.allowed (p.lane r) (p.lane l)) :
    ∃ E : V → V → Prop, p.Holds E ∧ Reach E r l :=
  ⟨fun a b => a = r ∧ b = l, fun _ _ ⟨ha, hb⟩ => ha ▸ hb ▸ h, Reach.single ⟨rfl, rfl⟩⟩

/-- An exact import list is never implied by a lane policy whose relation allows an extra
target: the extra edge passes the lanes and breaks the list (H1's "change detection"). -/
theorem LanePolicy.misses_exact (p : LanePolicy V L) (u w : V) (X : V → Prop) (hw : ¬ X w)
    (E : V → V → Prop) (hE : p.Holds E) (hallow : p.allowed (p.lane u) (p.lane w)) :
    p.Holds (fun a b => E a b ∨ (a = u ∧ b = w)) ∧
      ¬ ExactImports u X (fun a b => E a b ∨ (a = u ∧ b = w)) := by
  refine ⟨?_, ?_⟩
  · intro a b h
    rcases h with h | ⟨ha, hb⟩
    · exact hE a b h
    · subst ha; subst hb; exact hallow
  · intro hx
    exact hw ((hx w).1 (Or.inr ⟨rfl, rfl⟩))

end Lanes

/-! ## 4b. The proposed statement

The smallest statement found that keeps every named boundary of the script (see README):
an edge predicate (the lane relation, plus class rules with named exceptions), public roots
that never reach optional leaves, and a list of guarded-path constraints (the closures). It
is antitone, so removing an import or a leaf never breaks it (H5 holds for it), and each of
its parts is checked over the compiler's direct-import graph alone (H6 holds for it). -/

section Minimal
variable {V : Type}

structure GuardedSpec (V : Type) where
  A : V → Prop
  B : V → Prop
  T : V → V → Prop
  F : V → V → Prop

structure MinimalPolicy (V : Type) where
  edgeOk : V → V → Prop
  root : V → Prop
  leaf : V → Prop
  closures : List (GuardedSpec V)

def MinimalPolicy.Holds (p : MinimalPolicy V) (E : V → V → Prop) : Prop :=
  (∀ a b, E a b → p.edgeOk a b) ∧
  (∀ r l, p.root r → p.leaf l → ¬ Reach E r l) ∧
  (∀ c ∈ p.closures, Guarded c.A c.B c.T c.F E)

theorem MinimalPolicy.antitone (p : MinimalPolicy V) {E E' : V → V → Prop}
    (hsub : ∀ a b, E' a b → E a b) (h : p.Holds E) : p.Holds E' :=
  ⟨fun a b e => h.1 a b (hsub a b e),
   fun r l hr hl reach => h.2.1 r l hr hl (Reach.mono hsub reach),
   fun c hc => guarded_antitone hsub (h.2.2 c hc)⟩

/-- Public roots never reaching optional leaves is itself a guarded constraint (with a
root-leaf disjointness side condition), so the statement could keep a single shape. -/
theorem publicRoots_iff_guarded (root leaf : V → Prop) (E : V → V → Prop) :
    (∀ r l, root r → leaf l → ¬ Reach E r l) ↔
      (∀ r, root r → ¬ leaf r) ∧ Guarded root leaf (fun _ _ => True) (fun _ _ => True) E :=
  noPath_iff_guarded root leaf E

end Minimal

/-- No set of guarded constraints states an exact import list. This covers the table-driven
closure checks (`DENSE_PRODUCTION_IMPORTS` and the other heredocs, resolved by the two
hand-written module resolvers): they freeze every edge of a closure, which no antitone
shape set can do. -/
theorem exactImports_not_guarded :
    ¬ ∃ cs : List (GuardedSpec (Fin 2)), ∀ E : Fin 2 → Fin 2 → Prop,
      ExactImports 0 (fun v => v = 1) E ↔ ∀ c ∈ cs, Guarded c.A c.B c.T c.F E := by
  intro ⟨cs, h⟩
  obtain ⟨E, F, hFE, hE, hF⟩ := exactImports_not_antitone
  exact hF ((h F).2 fun c hc => guarded_antitone hFE ((h E).1 hE c hc))

/-! ## 5. Executable layer -/

/-! ### 5a. The script's lanes (`check_source_dependencies`, lines 254 to 346 on dev) -/

/-- Source lanes, selected by path; `research` is supplied by the caller for `Experiments`. -/
inductive Lane where
  | semantic | research | chainContraction | petri | petriFoundation
  | process | transition | transitionFoundation
  deriving DecidableEq, Repr, Inhabited

/-- Target classes, by resolved path. -/
inductive Cls where
  | core            -- the toolchain's `src/lean`
  | mathlib         -- `.lake/packages/mathlib`
  | chainContraction -- `Minerva/Minerva/Experiments/ChainContraction/*`
  | experiments     -- other `Experiments/*` and `Experiments.lean`
  | petri           -- `Minerva/Minerva/Petri/*`, `Petri.lean`
  | petriNet        -- `MinervaOrder/MinervaOrder/PetriNet.lean`
  | process         -- `Minerva/Minerva/Process/*`, `Process.lean`
  | transition      -- `Minerva/Minerva/Transition/*`, `Transition.lean`
  | spine           -- the four `MinervaOrder/MinervaOrder/Spine*.lean` foundations
  | verification    -- `Minerva/Minerva/Verification.lean`, `Verification/*`
  | dcbpvSpec       -- `challenges/dCBPVplus/Specification.lean`
  | semantic        -- any other file under the two semantic roots
  | other           -- everything else (extracts, Vav, Issy, Aeneas, other packages, ...)
  deriving DecidableEq, Repr, Inhabited

/-- The lane relation exactly as the script applies it to one compiler-parsed edge.
`fromModel` is true only for `challenges/dCBPVplus/ExistingModel.lean`, the one source the
script lets import the challenge specification (a source-specific exception, not a lane). -/
def laneAllows (l : Lane) (c : Cls) (fromModel : Bool := false) : Bool :=
  match l with
  | .chainContraction => c == .core || c == .mathlib || c == .chainContraction
  | .petri => c == .core || c == .mathlib || c == .petriNet || c == .petri
  | .petriFoundation => c == .core || c == .mathlib || c == .petriNet
  | .process => c == .core || c == .mathlib || c == .transition || c == .process || c == .spine
  | .transition => c == .core || c == .mathlib || c == .transition || c == .spine
  | .transitionFoundation => c == .core || c == .mathlib || c == .spine
  | .semantic | .research =>
    match c with
    | .experiments | .chainContraction => l == .research
    | .dcbpvSpec => fromModel
    | .verification | .other => false
    | _ => true

def allLanes : List Lane :=
  [.semantic, .research, .chainContraction, .petri, .petriFoundation, .process, .transition,
   .transitionFoundation]

def allCls : List Cls :=
  [.core, .mathlib, .chainContraction, .experiments, .petri, .petriNet, .process, .transition,
   .spine, .verification, .dcbpvSpec, .semantic, .other]

/-- The script's regression fixtures (`tests/import-boundary`, dev lines 8682 to 8784), as
(fixture target classes, lane, expected verdict). `transition.lean` imports
`Minerva.Transition.Matching`; `semantic.lean` imports `Minerva` and a `MinervaOrder` file;
`verification.lean` a Verification module; `extracted.lean` and `description.lean`
generated carriers; `forbidden.lean` Aeneas; `experiment*.lean` research modules;
`process.lean` two Process modules; `petri.lean` a Petri module; `commented.lean` Mathlib. -/
def fixtures : List (String × List Cls × Lane × Bool) :=
  let fx : List (String × List Cls) :=
    [("commented", [.mathlib]), ("semantic", [.semantic, .semantic]),
     ("experiment", [.experiments]), ("experiment-root", [.experiments]),
     ("forbidden", [.other]), ("verification", [.verification]), ("extracted", [.other]),
     ("description", [.other]), ("transition", [.transition]),
     ("process", [.process, .process]), ("petri", [.petri])]
  let get (n : String) : List Cls := (fx.lookup n).getD []
  [("commented", get "commented", .semantic, true),
   ("semantic", get "semantic", .semantic, true),
   ("experiment", get "experiment", .research, true),
   ("experiment-root", get "experiment-root", .research, true)] ++
  (["forbidden", "verification", "extracted", "description", "experiment", "experiment-root"].map
    fun n => (n, get n, .semantic, false)) ++
  (["forbidden", "verification", "extracted", "description"].map
    fun n => (n, get n, .research, false)) ++
  [("transition", get "transition", .transition, true),
   ("transition", get "transition", .process, true),
   ("transition", get "transition", .transitionFoundation, false)] ++
  (["semantic", "forbidden", "verification", "extracted", "description", "experiment",
    "experiment-root"].map fun n => (n, get n, .transition, false)) ++
  [("process", get "process", .process, true), ("petri", get "petri", .petri, true)] ++
  (["process", "semantic", "forbidden", "verification", "extracted", "description",
    "experiment", "experiment-root"].map fun n => (n, get n, .petri, false)) ++
  [("petri", get "petri", .petriFoundation, false)] ++
  (["semantic", "forbidden", "verification", "extracted", "description", "experiment",
    "experiment-root"].map fun n => (n, get n, .process, false)) ++
  [("process", get "process", .transition, false)]

def fixtureVerdict (cs : List Cls) (l : Lane) : Bool := cs.all (laneAllows l ·)

-- The model agrees with every regression fixture the script runs (43 lane checks).
#guard fixtures.all fun (_, cs, l, ok) => fixtureVerdict cs l == ok
#guard fixtures.length == 43

/-- The lane relation is reflexive on every lane's own class, which is why lanes cannot
separate two modules of one lane (H4). -/
def ownClass : Lane → Cls
  | .semantic => .semantic | .research => .experiments | .chainContraction => .chainContraction
  | .petri => .petri | .petriFoundation => .petriNet | .process => .process
  | .transition => .transition | .transitionFoundation => .spine

#guard allLanes.all fun l => laneAllows l (ownClass l)

-- Size of the relation: allowed (lane, class) pairs out of 8 × 13 = 104.
#guard ((allLanes.flatMap fun l => allCls.filter (laneAllows l ·)).length) == 40

/-! ### 5b. Closure certificates -/

/-- A finite graph as an edge list over `Nat`. -/
abbrev Graph := List (Nat × Nat)

def Graph.E (g : Graph) : Nat → Nat → Prop := fun a b => (a, b) ∈ g

/-- A closure certificate: `S` contains the roots and is closed under the edges. -/
def isClosedCert (g : Graph) (roots S : List Nat) : Bool :=
  roots.all (S.contains ·) && g.all fun (a, b) => !S.contains a || S.contains b

theorem isClosedCert_sound {g : Graph} {roots S : List Nat} (h : isClosedCert g roots S = true)
    {r v : Nat} (hr : r ∈ roots) (reach : Reach g.E r v) : v ∈ S := by
  unfold isClosedCert at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hroots, hedges⟩ := h
  have hS : ∀ a b, (a, b) ∈ g → a ∈ S → b ∈ S := by
    intro a b hab ha
    have := hedges (a, b) hab
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this with h | h
    · simp at h; exact absurd ha h
    · simpa [List.contains_iff_mem] using h
  have hr' : r ∈ S := by simpa [List.contains_iff_mem] using hroots r hr
  clear hroots hr hedges
  induction reach with
  | refl => exact hr'
  | step e _ ih => exact ih (hS _ _ e hr')

/-- "No public root reaches an optional leaf", checked from a certificate. -/
def publicRootsCert (g : Graph) (roots leaves S : List Nat) : Bool :=
  isClosedCert g roots S && leaves.all fun l => !S.contains l

theorem publicRootsCert_sound {g : Graph} {roots leaves S : List Nat}
    (h : publicRootsCert g roots leaves S = true) :
    ∀ r ∈ roots, ∀ l ∈ leaves, ¬ Reach g.E r l := by
  intro r hr l hl reach
  unfold publicRootsCert at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  have hv := isClosedCert_sound h.1 hr reach
  have := h.2 l hl
  simp at this
  exact this hv

/-- A breadth-first closure with fuel; it produces the certificate, which is then checked. -/
def closure (g : Graph) (roots : List Nat) : Nat → List Nat → List Nat
  | 0, seen => seen
  | fuel + 1, seen =>
    let next := g.filterMap fun (a, b) => if seen.contains a && !seen.contains b then some b else none
    if next.isEmpty then seen else closure g roots fuel (seen ++ next.eraseDups)

def reachSet (g : Graph) (roots : List Nat) : List Nat :=
  closure g roots (g.length + 1) roots.eraseDups

/-- Whether some root reaches some leaf: decided by computing and checking a certificate. -/
def publicRootsOk (g : Graph) (roots leaves : List Nat) : Bool :=
  publicRootsCert g roots leaves (reachSet g roots)

#guard publicRootsOk [(0, 1), (1, 2)] [0] [3] = true
#guard publicRootsOk [(0, 1), (1, 2)] [0] [2] = false

/-! ### 5c. Exhaustive H2 expressibility on small vertex sets

`P` is stated by some set of reachability shapes over fixed sets iff it equals the set of
graphs satisfying every reachability shape that all `P`-graphs satisfy. On `n` vertices this
is finite: graphs are edge subsets, shapes range over subsets. The procedure below returns the
graphs that satisfy that strongest theory but not `P`; an empty answer means expressible. -/

def bits (n : Nat) : List (List Bool) :=
  match n with
  | 0 => [[]]
  | k + 1 => (bits k).flatMap fun bs => [false :: bs, true :: bs]

def pairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun a => (List.range n).filterMap fun b => if a ≠ b then some (a, b) else none

/-- All loop-free graphs on `n` vertices. -/
def graphs (n : Nat) : List Graph :=
  (bits (n * (n - 1))).map fun bs => ((pairs n).zip bs).filterMap fun (e, b) => if b then some e else none

def subsets (n : Nat) : List (List Nat) :=
  (bits n).map fun bs => ((List.range n).zip bs).filterMap fun (v, b) => if b then some v else none

def reaches (g : Graph) (a b : Nat) : Bool := (reachSet g [a]).contains b

def acyclic (g : Graph) : Bool := g.all fun (a, b) => !reaches g b a

/-- Reachability shapes over fixed sets, Boolean form. -/
inductive BShape where
  | noPath (A B : List Nat)
  | closedIn (r : Nat) (S : List Nat)
  deriving Repr

def BShape.sat (g : Graph) : BShape → Bool
  | .noPath A B => A.all fun a => B.all fun b => !reaches g a b
  | .closedIn r S => (reachSet g [r]).all (S.contains ·)

def shapes (n : Nat) : List BShape :=
  ((subsets n).flatMap fun A => (subsets n).map fun B => BShape.noPath A B) ++
  ((List.range n).flatMap fun r => (subsets n).map fun S => BShape.closedIn r S)

/-- Graphs (acyclic, as import graphs are) that satisfy every reachability shape true of all
acyclic `P`-graphs, but not `P`. -/
def separating (n : Nat) (P : Graph → Bool) : List Graph :=
  let gs := (graphs n).filter acyclic
  let good := gs.filter P
  let theory := (shapes n).filter fun s => good.all (s.sat ·)
  gs.filter fun g => !P g && theory.all (·.sat g)

/-- No direct edge 0 → 2. -/
def pNoDirect (g : Graph) : Bool := !g.contains (0, 2)
/-- Only the root 0 may import 2 within 0's closure. -/
def pOnlyRoot (g : Graph) : Bool := (reachSet g [0]).all fun y => !g.contains (y, 2) || y == 0
/-- Closure of 0 inside {0, 1}: a `closedIn` shape, so expressible. -/
def pClosed (g : Graph) : Bool := (reachSet g [0]).all ([0, 1].contains ·)
/-- The script's recursion cut (`RecursiveSuppliedPacketModelSubstitutionExamples` and
`RecursivePacketReturnViews`): root 0 may import 1 only directly; 1 is checked as its own
root (closure in {1, 3}); the rest of 0's closure, without the edge 0 → 1, stays in {0, 2}. -/
def pCut (g : Graph) : Bool :=
  let g' := g.filter (· != (0, 1))
  (reachSet g' [0]).all ([0, 2].contains ·) && (reachSet g [1]).all ([1, 3].contains ·)

-- H2 on three and four vertices. Each separating graph satisfies every reachability shape
-- that all passing graphs satisfy, yet fails the rule: no shape set states the rule.
#guard (separating 3 pNoDirect).length == 8
#guard (separating 3 pNoDirect).contains [(0, 2)]
#guard separating 3 pOnlyRoot == [[(0, 1), (1, 2)], [(0, 1), (0, 2), (1, 2)]]
#guard (separating 4 pCut).contains [(0, 3)]
#guard (separating 4 pCut).contains [(0, 2), (2, 1)]
-- Controls: rules that are themselves reachability shapes are recovered exactly.
#guard (separating 3 pClosed).isEmpty
#guard (separating 4 pClosed).isEmpty
def pNoPath (g : Graph) : Bool := !reaches g 0 3 && !reaches g 1 3
#guard (separating 4 pNoPath).isEmpty

/-! ### 5d. Exhaustive searches for monotonicity (H5) and the public-roots property (H4) -/

def subgraphs (g : Graph) : List Graph :=
  (bits g.length).map fun bs => (g.zip bs).filterMap fun (e, b) => if b then some e else none

/-- The first pair (graph, subgraph) on `n` vertices, both acyclic, where the graph passes
and the subgraph fails; `none` means the rule is antitone there. -/
def antitoneWitness (n : Nat) (P : Graph → Bool) : Option (Graph × Graph) :=
  ((graphs n).filter fun g => acyclic g && P g).findSome? fun g =>
    (subgraphs g).find? (fun h => !P h) |>.map (g, ·)

/-- An exact direct-import list: 0 imports exactly {1}. -/
def pExact (g : Graph) : Bool := (g.filter (·.1 == 0)).map (·.2) == [1]
/-- A positive reachability requirement: 0 reaches 2. -/
def pMustReach (g : Graph) : Bool := reaches g 0 2
/-- A file inventory: vertex 3 exists (has an edge) exactly when enrolled; here it must. -/
def pInventory (g : Graph) : Bool := g.any fun (a, b) => a == 3 || b == 3

#guard antitoneWitness 3 pExact == some ([(0, 1)], [])
#guard antitoneWitness 3 pMustReach == some ([(0, 2)], [])
#guard (antitoneWitness 4 pInventory).isSome
#guard antitoneWitness 3 pNoDirect == none
#guard antitoneWitness 3 pOnlyRoot == none
#guard antitoneWitness 4 pCut == none
#guard antitoneWitness 4 pClosed == none

/-- Lanes on four vertices: 0 is a public root and 3 an optional leaf, both `semantic`, as
`Minerva/Minerva/Affect.lean` and `Affect/Geometry/VertexDescent.lean` are; 1 is `semantic`,
2 is outside the lane domain (a Verification module, which no lane constrains). -/
def laneOf4 : Nat → Option Lane | 0 | 1 | 3 => some .semantic | _ => none
def clsOf4 : Nat → Cls | 2 => .verification | _ => .semantic
def pLanes4 (g : Graph) : Bool :=
  g.all fun (a, b) => match laneOf4 a with | some l => laneAllows l (clsOf4 b) | none => true
def pPublic4 (g : Graph) : Bool := publicRootsOk g [0] [3]

/-- Acyclic graphs on four vertices that pass the lanes and fail the public-roots check. -/
def h4Separating : List Graph :=
  (graphs 4).filter fun g => acyclic g && pLanes4 g && !pPublic4 g

#guard h4Separating.contains [(0, 3)]
#guard h4Separating.contains [(0, 1), (1, 3)]
-- The Verification module may import the semantic leaf; 0 cannot import 2 (lane refusal),
-- so a path through 2 needs another root. Count of separating graphs, for the record:
#guard h4Separating.length == 72
#guard (h4Separating.filter (·.length == 1)) == [[(0, 3)]]

end BoundaryPolicy

#print axioms BoundaryPolicy.noDirectEdge_not_reachExpressible
#print axioms BoundaryPolicy.onlyRootImports_not_reachExpressible
#print axioms BoundaryPolicy.LanePolicy.public_roots_safe
#print axioms BoundaryPolicy.LanePolicy.cannot_protect
#print axioms BoundaryPolicy.LanePolicy.misses_exact
#print axioms BoundaryPolicy.Shape.sat_antitone
#print axioms BoundaryPolicy.exactImports_not_antitone
#print axioms BoundaryPolicy.mustReach_not_antitone
#print axioms BoundaryPolicy.publicRootsCert_sound
#print axioms BoundaryPolicy.guarded_antitone
#print axioms BoundaryPolicy.noEdge_iff_guarded
#print axioms BoundaryPolicy.noPath_iff_guarded
#print axioms BoundaryPolicy.closedIn_iff_noPath
#print axioms BoundaryPolicy.noDirectEdge_guarded
#print axioms BoundaryPolicy.onlyRootImports_guarded
#print axioms BoundaryPolicy.MinimalPolicy.antitone
#print axioms BoundaryPolicy.publicRoots_iff_guarded
#print axioms BoundaryPolicy.exactImports_not_guarded
