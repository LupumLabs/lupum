import MinervaOrder.HistoryTree

/-!
Sparse admission for two represented evaluations of a shared history-tree interval.
Each expansion uses the RFC history-tree split at its absolute interval. An opaque
root certifies a value at its interval and may be refined by a represented expansion
with that value. The checker compares cached roots and never opens an opaque root.
-/

namespace Minerva.Experiments.HistoryTreeSplice

open MinervaOrder.HistoryTree (splitCount splitCount_pos splitCount_lt)

universe u

variable {α : Type u} {node : α → α → α}

/-- The absolute position of the prescribed split of `[lo, hi)`. -/
abbrev split (lo hi : ℕ) : ℕ := lo + splitCount (hi - lo)

private theorem lt_split (lo hi : ℕ) : lo < split lo hi :=
  Nat.lt_add_of_pos_right (splitCount_pos _)

private theorem split_lt {lo hi : ℕ} (wide : 2 ≤ hi - lo) : split lo hi < hi := by
  have smaller := splitCount_lt wide
  dsimp [split]
  omega

/-- The indices are the absolute endpoints and the cached root digest. The branch
constructor checks the cache against the ordered digests of its canonical children. -/
inductive PartialTree (node : α → α → α) : ℕ → ℕ → α → Type u
  | opaque {lo hi : ℕ} (nonempty : lo < hi) (value : α) : PartialTree node lo hi value
  | branch {lo hi : ℕ} {leftValue rightValue : α} (wide : 2 ≤ hi - lo) (value : α)
      (left : PartialTree node lo (split lo hi) leftValue)
      (right : PartialTree node (split lo hi) hi rightValue)
      (evaluates : node leftValue rightValue = value) : PartialTree node lo hi value

namespace PartialTree

variable {lo hi i j : ℕ} {x y value : α}

/-- Compute the cache when constructing a branch from evaluated children. -/
def join (wide : 2 ≤ hi - lo) (left : PartialTree node lo (split lo hi) x)
    (right : PartialTree node (split lo hi) hi y) : PartialTree node lo hi (node x y) :=
  .branch wide (node x y) left right rfl

theorem nonempty (tree : PartialTree node lo hi value) : lo < hi := by
  cases tree with
  | «opaque» nonempty _ => exact nonempty
  | branch wide _ _ _ _ => omega

/-- Subtree occurrences stop at the frontier, including opaque non-singletons. -/
inductive Occurs (subtree : PartialTree node i j value) :
    {lo hi : ℕ} → {root : α} → PartialTree node lo hi root → Prop
  | here : Occurs subtree subtree
  | left {lo hi : ℕ} {x y root : α} {wide : 2 ≤ hi - lo}
      {l : PartialTree node lo (split lo hi) x} {r : PartialTree node (split lo hi) hi y}
      {evaluates : node x y = root} :
      Occurs subtree l → Occurs subtree (.branch wide root l r evaluates)
  | right {lo hi : ℕ} {x y root : α} {wide : 2 ≤ hi - lo}
      {l : PartialTree node lo (split lo hi) x} {r : PartialTree node (split lo hi) hi y}
      {evaluates : node x y = root} :
      Occurs subtree r → Occurs subtree (.branch wide root l r evaluates)

theorem Occurs.bounds {subtree : PartialTree node i j value} {root : α}
    {tree : PartialTree node lo hi root} (occurs : Occurs subtree tree) :
    lo ≤ i ∧ i < j ∧ j ≤ hi := by
  induction occurs with
  | here => exact ⟨le_rfl, subtree.nonempty, le_rfl⟩
  | @left lower upper _ _ _ wide _ _ _ _ ih =>
    exact ⟨ih.1, ih.2.1, ih.2.2.trans (split_lt wide).le⟩
  | @right lower upper _ _ _ _ _ _ _ _ ih =>
    exact ⟨(lt_split lower upper).le.trans ih.1, ih.2.1, ih.2.2⟩

/-- All represented roots at named intervals, including roots computed by joins. -/
def Represents (tree : PartialTree node lo hi value) (i j : ℕ) (x : α) : Prop :=
  ∃ subtree : PartialTree node i j x, Occurs subtree tree

theorem Represents.root (tree : PartialTree node lo hi value) : Represents tree lo hi value :=
  ⟨tree, .here⟩

/-- Canonical children occupy disjoint proper subintervals, so a name selects
at most one occurrence in a represented evaluation. -/
theorem Occurs.value_unique {first : PartialTree node i j x} {second : PartialTree node i j y}
    {tree : PartialTree node lo hi value} (a : Occurs first tree) (b : Occurs second tree) :
    x = y := by
  induction a with
  | here =>
    cases b with
    | here => rfl
    | @left _ _ _ _ _ wide _ _ _ inside =>
      have bounds := inside.bounds
      have proper := split_lt wide
      omega
    | @right lower upper _ _ _ _ _ _ _ inside =>
      have bounds := inside.bounds
      have proper := lt_split i j
      omega
  | @left lower upper _ _ _ wide _ _ _ a ih =>
    cases b with
    | here =>
      have bounds := a.bounds
      have proper := split_lt wide
      omega
    | left b => exact ih b
    | right b =>
      have ba := a.bounds
      have bb := b.bounds
      omega
  | @right lower upper _ _ _ _ _ _ _ a ih =>
    cases b with
    | here =>
      have bounds := a.bounds
      have proper := lt_split i j
      omega
    | left b =>
      have ba := a.bounds
      have bb := b.bounds
      omega
    | right b => exact ih b

theorem Represents.value_unique {tree : PartialTree node lo hi value}
    (a : Represents tree i j x) (b : Represents tree i j y) : x = y := by
  obtain ⟨_, a⟩ := a
  obtain ⟨_, b⟩ := b
  exact a.value_unique b

/-- An expansion of the first trace, preserving its represented digests. -/
inductive Refines : {lo hi : ℕ} → {x y : α} →
    PartialTree node lo hi x → PartialTree node lo hi y → Prop
  | opaque {lo hi : ℕ} {x y : α} {nonempty : lo < hi} {q : PartialTree node lo hi y}
      (agree : x = y) : Refines (.opaque nonempty x) q
  | branch {lo hi : ℕ} {x y lx rx ly ry : α} {wide : 2 ≤ hi - lo}
      {lp : PartialTree node lo (split lo hi) lx} {rp : PartialTree node (split lo hi) hi rx}
      {lq : PartialTree node lo (split lo hi) ly} {rq : PartialTree node (split lo hi) hi ry}
      {pEval : node lx rx = x} {qEval : node ly ry = y} :
      Refines lp lq → Refines rp rq →
      Refines (.branch wide x lp rp pEval) (.branch wide y lq rq qEval)

theorem Refines.refl (p : PartialTree node lo hi value) : Refines p p := by
  induction p with
  | «opaque» => exact .opaque rfl
  | branch _ _ _ _ _ ihL ihR => exact .branch ihL ihR

theorem Refines.root_eq {p : PartialTree node lo hi x} {q : PartialTree node lo hi y}
    (refined : Refines p q) : x = y := by
  induction refined with
  | «opaque» agree => exact agree
  | @branch _ _ _ _ _ _ _ _ _ _ _ _ _ pEval qEval _ _ leftEq rightEq =>
    exact pEval.symm.trans ((congrArg₂ node leftEq rightEq).trans qEval)

theorem Refines.represents {p : PartialTree node lo hi x} {q : PartialTree node lo hi y}
    (refined : Refines p q) {v : α} (rep : Represents p i j v) : Represents q i j v := by
  obtain ⟨subtree, occurs⟩ := rep
  induction refined with
  | «opaque» agree =>
    cases occurs
    rw [agree]
    exact .root _
  | @branch _ _ _ _ _ _ _ _ wide _ _ _ _ pEval qEval left right ihL ihR =>
    cases occurs with
    | here =>
      have agree := (Refines.branch (wide := wide) (pEval := pEval)
        (qEval := qEval) left right).root_eq
      rw [agree]
      exact .root _
    | left inside =>
      obtain ⟨t, h⟩ := ihL inside
      exact ⟨t, .left h⟩
    | right inside =>
      obtain ⟨t, h⟩ := ihR inside
      exact ⟨t, .right h⟩

/-- Equality restricted to intervals represented by both evaluations. -/
def Agrees (p : PartialTree node lo hi x) (q : PartialTree node lo hi y) : Prop :=
  ∀ i j a b, Represents p i j a → Represents q i j b → a = b

/-- Positive evidence is a common represented refinement, cached at the first root. -/
structure CommonRefinement (p : PartialTree node lo hi x) (q : PartialTree node lo hi y) where
  tree : PartialTree node lo hi x
  first : Refines p tree
  second : Refines q tree

theorem CommonRefinement.agrees {p : PartialTree node lo hi x} {q : PartialTree node lo hi y}
    (merged : CommonRefinement p q) : Agrees p q := by
  intro i j a b left right
  exact (merged.first.represents left).value_unique (merged.second.represents right)


theorem Occurs.trans {subtree : PartialTree node i j value} {middle : PartialTree node lo hi x}
    {lo' hi' : ℕ} {z : α} {tree : PartialTree node lo' hi' z}
    (inside : Occurs subtree middle) (outside : Occurs middle tree) : Occurs subtree tree := by
  induction outside with
  | here => exact inside
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

/-- The ordered child digests of a branch represented at an identified interval. -/
inductive BranchAt (tree : PartialTree node lo hi value) (i j : ℕ) (children : α × α) : Prop
  | intro {wide : 2 ≤ j - i} {root : α}
      {l : PartialTree node i (split i j) children.1} {r : PartialTree node (split i j) j children.2}
      {evaluates : node children.1 children.2 = root} :
      Occurs (.branch wide root l r evaluates) tree → BranchAt tree i j children

theorem BranchAt.left_value {tree : PartialTree node lo hi value} {children : α × α}
    (branch : BranchAt tree i j children) : Represents tree i (split i j) children.1 := by
  cases branch with
  | intro found => exact ⟨_, (Occurs.left .here).trans found⟩

theorem BranchAt.right_value {tree : PartialTree node lo hi value} {children : α × α}
    (branch : BranchAt tree i j children) : Represents tree (split i j) j children.2 := by
  cases branch with
  | intro found => exact ⟨_, (Occurs.right .here).trans found⟩

theorem BranchAt.lift {subtree : PartialTree node lo hi value} {lo' hi' : ℕ} {v : α}
    {tree : PartialTree node lo' hi' v} {children : α × α}
    (branch : BranchAt subtree i j children) (inside : Occurs subtree tree) :
    BranchAt tree i j children := by
  cases branch with
  | intro found => exact .intro (found.trans inside)

/-- A common named branch with different represented ordered children and equal
outputs of the deterministic binary operation. -/
structure Collision (p : PartialTree node lo hi x) (q : PartialTree node lo hi y) where
  lo : ℕ
  hi : ℕ
  first : α × α
  second : α × α
  firstBranch : BranchAt p lo hi first
  secondBranch : BranchAt q lo hi second
  distinct : first ≠ second
  sameParent : node first.1 first.2 = node second.1 second.2

private def Collision.lift {p : PartialTree node lo hi x} {q : PartialTree node lo hi y}
    {lo' hi' : ℕ} {x' y' : α} {p' : PartialTree node lo' hi' x'} {q' : PartialTree node lo' hi' y'}
    (collision : Collision p q) (first : Occurs p p') (second : Occurs q q') : Collision p' q' :=
  { lo := collision.lo, hi := collision.hi, first := collision.first, second := collision.second,
    firstBranch := collision.firstBranch.lift first,
    secondBranch := collision.secondBranch.lift second,
    distinct := collision.distinct, sameParent := collision.sameParent }

private def Collision.here {wide : 2 ≤ hi - lo} {lx rx ly ry : α}
    {lp : PartialTree node lo (split lo hi) lx} {rp : PartialTree node (split lo hi) hi rx}
    {lq : PartialTree node lo (split lo hi) ly} {rq : PartialTree node (split lo hi) hi ry}
    {pEval : node lx rx = x} {qEval : node ly ry = y}
    (agree : x = y) (different : (lx, rx) ≠ (ly, ry)) :
    Collision (.branch wide x lp rp pEval) (.branch wide y lq rq qEval) :=
  { lo := lo, hi := hi, first := (lx, rx), second := (ly, ry),
    firstBranch := .intro .here, secondBranch := .intro .here,
    distinct := different, sameParent := pEval.trans (agree.trans qEval.symm) }

theorem Collision.not_agrees {p : PartialTree node lo hi x} {q : PartialTree node lo hi y}
    (collision : Collision p q) : ¬ Agrees p q := by
  intro agrees
  exact collision.distinct (Prod.ext
    (agrees _ _ _ _ collision.firstBranch.left_value collision.secondBranch.left_value)
    (agrees _ _ _ _ collision.firstBranch.right_value collision.secondBranch.right_value))

/-- A comparison fails either at the root or at a child of an equal represented
branch. In the latter case the failure packages the ordered collision. -/
inductive Disagreement (p : PartialTree node lo hi x) (q : PartialTree node lo hi y) : Type u
  | root (different : x ≠ y)
  | below (collision : Collision p q)

theorem Disagreement.not_agrees {p : PartialTree node lo hi x} {q : PartialTree node lo hi y}
    (failure : Disagreement p q) : ¬ Agrees p q := by
  cases failure with
  | root different => exact fun agrees => different (agrees _ _ _ _ (.root p) (.root q))
  | below collision => exact collision.not_agrees

private def refineOpaque {nonempty : lo < hi} (q : PartialTree node lo hi y) (agree : x = y) :
    CommonRefinement (.opaque nonempty x) q := by
  cases agree
  exact ⟨q, .opaque rfl, .refl q⟩

/-- Compare cached roots, then recurse only at jointly expanded nodes. A successful
check returns the common refinement using the first trace's parent caches. -/
def check [DecidableEq α] {lo hi : ℕ} {x y : α} (p : PartialTree node lo hi x) (q : PartialTree node lo hi y) :
    Sum (Disagreement p q) (CommonRefinement p q) :=
  if agree : x = y then
    match p, q with
    | .opaque _ _, q => .inr (refineOpaque q agree)
    | .branch wide value l r evaluates, .opaque _ _ =>
      .inr ⟨.branch wide value l r evaluates, .refl _, .opaque agree.symm⟩
    | .branch wide _ lp rp pEval, .branch _ _ lq rq _ =>
      match check lp lq with
      | .inl (.root different) =>
        .inl (.below (.here agree (fun equal => different (congrArg Prod.fst equal))))
      | .inl (.below collision) => .inl (.below (collision.lift (.left .here) (.left .here)))
      | .inr left =>
        match check rp rq with
        | .inl (.root different) =>
          .inl (.below (.here agree (fun equal => different (congrArg Prod.snd equal))))
        | .inl (.below collision) => .inl (.below (collision.lift (.right .here) (.right .here)))
        | .inr right =>
          .inr ⟨.branch wide _ left.tree right.tree pEval,
            .branch left.first right.first, .branch left.second right.second⟩
  else .inl (.root agree)
termination_by structural p

/-- Success decides exact agreement at all jointly represented interval names. -/
theorem check_success_iff_agrees [DecidableEq α]
    (p : PartialTree node lo hi x) (q : PartialTree node lo hi y) :
    (check p q).isRight = true ↔ Agrees p q := by
  cases check p q with
  | inl failure => simp [failure.not_agrees]
  | inr merged => simp [merged.agrees]

/-- For two traces with the same authenticated root, the negative outcome is a
represented collision between ordered child pairs at one prescribed interval. -/
def checkShared [DecidableEq α] (p q : PartialTree node lo hi value) :
    Sum (Collision p q) (CommonRefinement p q) :=
  match check p q with
  | .inl (.root different) => (different rfl).elim
  | .inl (.below collision) => .inl collision
  | .inr merged => .inr merged

theorem checkShared_success_iff_agrees [DecidableEq α] (p q : PartialTree node lo hi value) :
    (checkShared p q).isRight = true ↔ Agrees p q := by
  cases checkShared p q with
  | inl collision => simp [collision.not_agrees]
  | inr merged => simp [merged.agrees]

/-- Injectivity on ordered pairs rules out any conflict at an equal shared root. -/
theorem checkShared_success_of_injective [DecidableEq α] (p q : PartialTree node lo hi value)
    (injective : Function.Injective (fun children : α × α => node children.1 children.2)) :
    (checkShared p q).isRight = true := by
  cases checkShared p q with
  | inl collision => exact (collision.distinct (injective collision.sameParent)).elim
  | inr _ => rfl

end PartialTree


/-- One opaque interval inside a canonical evaluation, with represented siblings
on the path to its enclosing root. -/
inductive Context (node : α → α → α) (i j : ℕ) : ℕ → ℕ → Type u
  | hole : Context node i j i j
  | left {lo hi : ℕ} (wide : 2 ≤ hi - lo)
      (inside : Context node i j lo (split lo hi)) {value : α}
      (sibling : PartialTree node (split lo hi) hi value) : Context node i j lo hi
  | right {lo hi : ℕ} (wide : 2 ≤ hi - lo) {value : α}
      (sibling : PartialTree node lo (split lo hi) value)
      (inside : Context node i j (split lo hi) hi) : Context node i j lo hi

namespace Context

variable {lo hi i j : ℕ} {x y : α}

/-- Evaluate the enclosing root from the value at the hole. -/
def eval : {lo hi : ℕ} → Context node i j lo hi → α → α
  | _, _, .hole, x => x
  | _, _, @Context.left _ _ _ _ _ _ _ inside value _, x => node (eval inside x) value
  | _, _, @Context.right _ _ _ _ _ _ _ value _ inside, x => node value (eval inside x)

/-- Insert the represented evaluation at the hole and retain the other branches. -/
def plug : {lo hi : ℕ} → (ctx : Context node i j lo hi) →
    PartialTree node i j x → PartialTree node lo hi (ctx.eval x)
  | _, _, .hole, atHole => atHole
  | _, _, .left wide inside sibling, atHole => .join wide (plug inside atHole) sibling
  | _, _, .right wide sibling inside, atHole => .join wide sibling (plug inside atHole)

theorem plug_refines (ctx : Context node i j lo hi) {p : PartialTree node i j x}
    {q : PartialTree node i j y} (refined : p.Refines q) : (ctx.plug p).Refines (ctx.plug q) := by
  induction ctx with
  | hole => exact refined
  | left wide inside sibling ih => exact .branch ih (.refl sibling)
  | right wide sibling inside ih => exact .branch (.refl sibling) ih

/-- An equal-valued refinement preserves the enclosing evaluation and all existing
represented roots. Any represented later siblings in the context are retained. -/
theorem replace_opaque (ctx : Context node i j lo hi) (nonempty : i < j)
    (expanded : PartialTree node i j y) (same : x = y) :
    ctx.eval x = ctx.eval y ∧ (ctx.plug (.opaque nonempty x)).Refines (ctx.plug expanded) :=
  ⟨congrArg ctx.eval same, ctx.plug_refines (.opaque same)⟩

end Context

/-- Seeds carry both their interval name and digest. -/
abbrev Seeds (α : Type u) := ℕ → ℕ → α → Prop

/-- Provenance from named seeds by forward canonical joins. -/
inductive Derives (node : α → α → α) (seeds : Seeds α) : ℕ → ℕ → α → Prop
  | seed {lo hi : ℕ} {value : α} (nonempty : lo < hi) (available : seeds lo hi value) :
      Derives node seeds lo hi value
  | join {lo hi : ℕ} {x y : α} (wide : 2 ≤ hi - lo)
      (left : Derives node seeds lo (split lo hi) x)
      (right : Derives node seeds (split lo hi) hi y) : Derives node seeds lo hi (node x y)

namespace Derives

variable {seeds atoms : Seeds α} {lo hi : ℕ} {value : α}

/-- Replacing each opaque seed with a same-name, same-value derivation preserves
all enclosing roots, including derived output words. -/
theorem substitute (root : Derives node seeds lo hi value)
    (expand : ∀ i j x, seeds i j x → Derives node atoms i j x) :
    Derives node atoms lo hi value := by
  induction root with
  | seed _ available => exact expand _ _ _ available
  | join wide _ _ ihL ihR => exact .join wide ihL ihR

theorem has_seed (root : Derives node seeds lo hi value) :
    ∃ i j x, lo ≤ i ∧ i < j ∧ j ≤ hi ∧ seeds i j x := by
  induction root with
  | seed nonempty available => exact ⟨_, _, _, le_rfl, nonempty, le_rfl, available⟩
  | join wide _ _ ihL _ =>
    obtain ⟨i, j, x, hlo, hlt, hhi, available⟩ := ihL
    exact ⟨i, j, x, hlo, hlt, hhi.trans (split_lt wide).le, available⟩

end Derives

/-- Endpoint-and-value uniqueness for overlapping atoms. This admits an opaque
multi-leaf atom and makes no assumptions about openings below it. -/
def DisjointAtoms (atoms : Seeds α) : Prop :=
  ∀ i j k l x y, atoms i j x → atoms k l y → i < l → k < j → i = k ∧ j = l ∧ x = y

/-- Consistency quantifies over all forward derivations, including intervals
which were absent from both initial represented trees. -/
def ClosureConsistent (node : α → α → α) (seeds : Seeds α) : Prop :=
  ∀ i j x y, Derives node seeds i j x → Derives node seeds i j y → x = y

/-- Forward evaluation of any named interval is deterministic over disjoint atoms. -/
theorem closure_consistent_of_disjoint_atoms {atoms : Seeds α}
    (disjoint : DisjointAtoms atoms) : ClosureConsistent node atoms := by
  intro i j x y a b
  induction a generalizing y with
  | seed nonempty available =>
    cases b with
    | seed _ other => exact (disjoint _ _ _ _ _ _ available other nonempty nonempty).2.2
    | join wide left _ =>
      obtain ⟨k, l, _, low, nonempty', high, atom⟩ := left.has_seed
      have proper := split_lt wide
      have names := disjoint _ _ k l _ _ available atom (by omega) (by omega)
      omega
  | join wide left _ ihL ihR =>
    cases b with
    | seed _ available =>
      obtain ⟨k, l, _, low, nonempty, high, atom⟩ := left.has_seed
      have proper := split_lt wide
      have names := disjoint k l _ _ _ _ atom available (by omega) (by omega)
      omega
    | join _ otherL otherR => exact congrArg₂ node (ihL _ otherL) (ihR _ otherR)

theorem closure_consistent_of_atom_support {seeds atoms : Seeds α} (disjoint : DisjointAtoms atoms)
    (expand : ∀ i j x, seeds i j x → Derives node atoms i j x) : ClosureConsistent node seeds := by
  intro i j x y first second
  exact closure_consistent_of_disjoint_atoms disjoint i j x y
    (first.substitute expand) (second.substitute expand)

/-- Read forward-derivable digests in the supplied order of the direct shape. -/
theorem exists_output_derivations {seeds : Seeds α} (shape : List (ℕ × ℕ))
    (covered : ∀ interval ∈ shape, ∃ x, Derives node seeds interval.1 interval.2 x) :
    ∃ words, List.Forall₂ (fun interval x => Derives node seeds interval.1 interval.2 x) shape words := by
  induction shape with
  | nil => exact ⟨[], .nil⟩
  | cons interval rest ih =>
    obtain ⟨x, root⟩ := covered interval (List.mem_cons_self ..)
    obtain ⟨words, roots⟩ := ih (fun j h => covered j (List.mem_cons_of_mem _ h))
    exact ⟨x :: words, .cons root roots⟩

/-- Provenance for the exact same ordered output vector survives seed refinement. -/
theorem transport_output_derivations {seeds atoms : Seeds α} {shape : List (ℕ × ℕ)}
    {words : List α}
    (output : List.Forall₂ (fun interval x => Derives node seeds interval.1 interval.2 x) shape words)
    (expand : ∀ i j x, seeds i j x → Derives node atoms i j x) :
    List.Forall₂ (fun interval x => Derives node atoms interval.1 interval.2 x) shape words := by
  induction output with
  | nil => exact .nil
  | cons root _ ih => exact .cons (root.substitute expand) ih


namespace PartialTree

variable {lo hi : ℕ} {x y : α}

/-- The opaque interval/value pairs at the frontier of a represented evaluation. -/
def Frontier (tree : PartialTree node lo hi x) : Seeds α :=
  fun i j v => ∃ nonempty : i < j, Occurs (.opaque nonempty v) tree

theorem Frontier.represents {tree : PartialTree node lo hi x} {i j : ℕ} {v : α}
    (atom : tree.Frontier i j v) : tree.Represents i j v := by
  obtain ⟨nonempty, inside⟩ := atom
  exact ⟨.opaque nonempty v, inside⟩

theorem frontier_disjoint (tree : PartialTree node lo hi x) : DisjointAtoms tree.Frontier := by
  induction tree with
  | «opaque» =>
    rintro i j k l a b ⟨_, first⟩ ⟨_, second⟩ _ _
    cases first
    cases second
    exact ⟨rfl, rfl, rfl⟩
  | branch _ _ _ _ _ ihL ihR =>
    rintro i j k l a b ⟨leftValid, first⟩ ⟨rightValid, second⟩ overlapL overlapR
    cases first with
    | left first =>
      cases second with
      | left second => exact ihL _ _ _ _ _ _ ⟨leftValid, first⟩ ⟨rightValid, second⟩ overlapL overlapR
      | right second =>
        have firstBounds := first.bounds
        have secondBounds := second.bounds
        omega
    | right first =>
      cases second with
      | left second =>
        have firstBounds := first.bounds
        have secondBounds := second.bounds
        omega
      | right second => exact ihR _ _ _ _ _ _ ⟨leftValid, first⟩ ⟨rightValid, second⟩ overlapL overlapR

theorem root_derives_from_frontier (tree : PartialTree node lo hi x) :
    Derives node tree.Frontier lo hi x := by
  induction tree with
  | «opaque» nonempty value => exact .seed nonempty ⟨nonempty, .here⟩
  | branch wide _ _ _ evaluates ihL ihR =>
    cases evaluates
    refine .join wide (ihL.substitute ?_) (ihR.substitute ?_)
    · rintro i j v ⟨nonempty, inside⟩
      exact .seed nonempty ⟨nonempty, .left inside⟩
    · rintro i j v ⟨nonempty, inside⟩
      exact .seed nonempty ⟨nonempty, .right inside⟩

theorem Represents.derives_from_frontier {tree : PartialTree node lo hi x} {i j : ℕ} {v : α}
    (represented : tree.Represents i j v) : Derives node tree.Frontier i j v := by
  obtain ⟨subtree, inside⟩ := represented
  refine subtree.root_derives_from_frontier.substitute ?_
  rintro a b d ⟨nonempty, atom⟩
  exact .seed nonempty ⟨nonempty, atom.trans inside⟩

/-- Closure here starts from exactly the two represented shared-tree frontiers. -/
def JointFrontier (p : PartialTree node lo hi x) (q : PartialTree node lo hi y) : Seeds α :=
  fun i j v => p.Frontier i j v ∨ q.Frontier i j v

theorem CommonRefinement.closure_consistent {p : PartialTree node lo hi x}
    {q : PartialTree node lo hi y} (merged : CommonRefinement p q) :
    ClosureConsistent node (JointFrontier p q) := by
  apply closure_consistent_of_atom_support merged.tree.frontier_disjoint
  rintro i j v (first | second)
  · exact (merged.first.represents first.represents).derives_from_frontier
  · exact (merged.second.represents second.represents).derives_from_frontier

theorem agrees_of_joint_frontier_consistent {p : PartialTree node lo hi x}
    {q : PartialTree node lo hi y} (consistent : ClosureConsistent node (JointFrontier p q)) :
    Agrees p q := by
  intro i j a b first second
  exact consistent i j a b
    (first.derives_from_frontier.substitute (fun _ _ _ h =>
      have ⟨nonempty, _⟩ := h
      .seed nonempty (Or.inl h)))
    (second.derives_from_frontier.substitute (fun _ _ _ h =>
      have ⟨nonempty, _⟩ := h
      .seed nonempty (Or.inr h)))

/-- Sparse comparison is exact for the full forward closure of these two
shared-tree frontiers, even at interval names absent from both traces. -/
theorem check_success_iff_joint_frontier_consistent [DecidableEq α]
    (p : PartialTree node lo hi x) (q : PartialTree node lo hi y) :
    (check p q).isRight = true ↔ ClosureConsistent node (JointFrontier p q) := by
  cases check p q with
  | inl failure =>
    have inconsistent : ¬ ClosureConsistent node (JointFrontier p q) :=
      fun h => failure.not_agrees (agrees_of_joint_frontier_consistent h)
    simp [inconsistent]
  | inr merged => simp [merged.closure_consistent]

end PartialTree

end Minerva.Experiments.HistoryTreeSplice

/-- info: 'Minerva.Experiments.HistoryTreeSplice.PartialTree.check' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.PartialTree.check

/--
info: 'Minerva.Experiments.HistoryTreeSplice.PartialTree.check_success_iff_agrees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.PartialTree.check_success_iff_agrees

/-- info: 'Minerva.Experiments.HistoryTreeSplice.PartialTree.checkShared' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.PartialTree.checkShared

/--
info: 'Minerva.Experiments.HistoryTreeSplice.PartialTree.checkShared_success_iff_agrees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.PartialTree.checkShared_success_iff_agrees

/-- info: 'Minerva.Experiments.HistoryTreeSplice.PartialTree.checkShared_success_of_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.PartialTree.checkShared_success_of_injective

/-- info: 'Minerva.Experiments.HistoryTreeSplice.Context.replace_opaque' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.Context.replace_opaque

/--
info: 'Minerva.Experiments.HistoryTreeSplice.closure_consistent_of_disjoint_atoms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.closure_consistent_of_disjoint_atoms

/--
info: 'Minerva.Experiments.HistoryTreeSplice.closure_consistent_of_atom_support' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.closure_consistent_of_atom_support

/-- info: 'Minerva.Experiments.HistoryTreeSplice.exists_output_derivations' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.exists_output_derivations

/-- info: 'Minerva.Experiments.HistoryTreeSplice.transport_output_derivations' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.transport_output_derivations

/--
info: 'Minerva.Experiments.HistoryTreeSplice.PartialTree.frontier_disjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.PartialTree.frontier_disjoint

/--
info: 'Minerva.Experiments.HistoryTreeSplice.PartialTree.check_success_iff_joint_frontier_consistent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms Minerva.Experiments.HistoryTreeSplice.PartialTree.check_success_iff_joint_frontier_consistent
