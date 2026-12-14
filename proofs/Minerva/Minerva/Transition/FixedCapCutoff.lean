import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Minerva.Transition.FixedCapNormal
import Minerva.Transition.ComparisonGraph

set_option autoImplicit false

/-! # Short fixed-cap separators on reachable typed pairs

Graph edges use the concrete joint derivative under one typed command and
one public reply. A last command can distinguish without a further reply.
Shortening preserves the observed channel and both truth values.
-/

namespace Minerva.Transition.FixedCapCutoff

open TypedExitTesting PairedRowSpend FixedCapHistory FixedCapNormal

universe i
variable {I : Interface.{i}} {b : Nat} {v : I.View}

abbrev StatePair (I : Interface.{i}) (b : Nat) := Σ v : I.View, Node I b v × Node I b v

def pair (L R : Node I b v) : StatePair I b := ⟨v, L, R⟩

noncomputable def child (p : Pricing I) (n : StatePair I b) (a : I.Command n.1) (r : I.Response a) :
    StatePair I b := pair (FixedCapNormal.next p n.2.1 a r) (FixedCapNormal.next p n.2.2 a r)

def Edge (p : Pricing I) (n n' : StatePair I b) : Prop :=
  ∃ (a : I.Command n.1) (r : I.Response a), child p n a r = n'

/-- Use the destination node as the path label. A path step certifies that
some single typed command and reply realize this joint transition. -/
noncomputable def jump (p : Pricing I) (n n' : StatePair I b) : Option (StatePair I b) := by
  classical exact if Edge p n n' then some n' else none

def go (_ _ : StatePair I b) : ComparisonGraph.Kind := .go

noncomputable def path (p : Pricing I) (n : StatePair I b) (w : List (StatePair I b)) :=
  ComparisonGraph.apath go (jump p) n w

private theorem path_cons (p : Pricing I) (s y t : StatePair I b) (w : List (StatePair I b)) :
    path p s (y :: w) = some t ↔ Edge p s y ∧ path p y w = some t := by
  classical
  by_cases h : Edge p s y <;> simp [path, ComparisonGraph.apath, go, jump, h]

def observe (p : Pricing I) (n : StatePair I b) (q : Query I n.1) :
    Channel I.Terminal × Prop × Prop := (q.channel, Eval p n.2.1 q, Eval p n.2.2 q)

private theorem observe_follow (p : Pricing I) (n : StatePair I b) (a : I.Command n.1)
    (r : I.Response a) (q : Query I (I.next r)) :
    observe p n (.follow a r q) = observe p (child p n a r) q :=
  Prod.ext rfl (Prod.ext (propext (eval_follow n.2.1 a r q)) (propext (eval_follow n.2.2 a r q)))

/-- Depth of the last probe after all selected replies. -/
def tipDepth : {v : I.View} → Query I v → Nat
  | _, .sourceAt _ _ | _, .withinAfter _ => 1
  | _, .follow _ _ q => tipDepth q
  | _, _ => 0

theorem tipDepth_le_one (q : Query I v) : tipDepth q ≤ 1 := by
  induction q with
  | follow _ _ _ ih => exact ih
  | _ => simp [tipDepth]

private theorem unroll (p : Pricing I) (q : Query I v) (L R : Node I b v) :
    ∃ (w : List (StatePair I b)) (t : StatePair I b) (last : Query I t.1),
      path p (pair L R) w = some t ∧ last.depth = tipDepth q ∧
      observe p (pair L R) q = observe p t last := by
  induction q with
  | live => exact ⟨[], pair L R, .live, rfl, rfl, rfl⟩
  | within => exact ⟨[], pair L R, .within, rfl, rfl, rfl⟩
  | seen z => exact ⟨[], pair L R, .seen z, rfl, rfl, rfl⟩
  | sourceAt a z => exact ⟨[], pair L R, .sourceAt a z, rfl, rfl, rfl⟩
  | withinAfter a => exact ⟨[], pair L R, .withinAfter a, rfl, rfl, rfl⟩
  | follow a r q ih =>
    let y := child p (pair L R) a r
    obtain ⟨w, t, last, run, len, eq⟩ := ih (FixedCapNormal.next p L a r) (FixedCapNormal.next p R a r)
    exact ⟨y :: w, t, last, (path_cons ..).2 ⟨⟨a, r, rfl⟩, run⟩, len,
      (observe_follow p (pair L R) a r q).trans eq⟩

private theorem prepend (p : Pricing I) (w : List (StatePair I b)) (s t : StatePair I b)
    (q : Query I t.1) (run : path p s w = some t) :
    ∃ q' : Query I s.1, q'.depth = w.length + q.depth ∧ observe p s q' = observe p t q := by
  induction w generalizing s with
  | nil =>
    have same := Option.some.inj run
    subst t
    exact ⟨q, (Nat.zero_add _).symm, rfl⟩
  | cons y w ih =>
    obtain ⟨⟨a, r, rfl⟩, tail⟩ := (path_cons ..).1 run
    obtain ⟨q', len, obs⟩ := ih (child p s a r) tail
    refine ⟨.follow a r q', ?_, (observe_follow p s a r q').trans obs⟩
    change q'.depth + 1 = w.length + 1 + q.depth
    omega

abbrev Reachable (p : Pricing I) (s : StatePair I b) :=
  {t : StatePair I b // ComparisonGraph.Reach go (jump p) s t}

noncomputable def reachableCount (p : Pricing I) (s : StatePair I b) : Nat :=
  Nat.card (Reachable p s)

theorem reachable_child (p : Pricing I) (s x y : StatePair I b)
    (atX : ComparisonGraph.Reach go (jump p) s x) (edge : Edge p x y) :
    ComparisonGraph.Reach go (jump p) s y := by
  obtain ⟨w, run⟩ := atX
  refine ⟨w ++ [y], ?_⟩
  rw [ComparisonGraph.apath_append, run, Option.bind_some]
  exact (path_cons ..).2 ⟨edge, rfl⟩

theorem reachable_invariant (p : Pricing I) (s : StatePair I b) (inv : StatePair I b → Prop)
    (initial : inv s) (closed : ∀ x y, inv x → Edge p x y → inv y)
    (x : Reachable p s) : inv x.val := by
  obtain ⟨w, run⟩ := x.property
  change path p s w = some x.val at run
  induction w generalizing s with
  | nil =>
    exact (Option.some.inj run) ▸ initial
  | cons y w ih =>
    obtain ⟨edge, tail⟩ := (path_cons ..).1 run
    exact ih y (closed s y initial edge) ⟨x.val, w, tail⟩ tail

private noncomputable def liftJump (p : Pricing I) (s : StatePair I b) (x : Reachable p s)
    (y : StatePair I b) : Option (Reachable p s) := by
  classical exact if h : Edge p x.val y then some ⟨y, reachable_child p s x y x.property h⟩ else none

private def liftGo (p : Pricing I) (s : StatePair I b) (_ : Reachable p s) (_ : StatePair I b) :
    ComparisonGraph.Kind := .go

private theorem map_path (p : Pricing I) (s : StatePair I b) (w : List (StatePair I b))
    (x : Reachable p s) :
    (ComparisonGraph.apath (liftGo p s) (liftJump p s) x w).map Subtype.val = path p x.val w := by
  classical
  induction w generalizing x with
  | nil => rfl
  | cons y tail ih =>
    by_cases h : Edge p x.val y
    · simpa only [ComparisonGraph.apath, liftGo, go, if_true, liftJump, dif_pos h,
        Option.bind_some, path, jump, if_pos h] using
        ih ⟨y, reachable_child p s x y x.property h⟩
    · simp [ComparisonGraph.apath, liftGo, go, liftJump, path, jump, h]

private theorem short_path (p : Pricing I) (s t : StatePair I b) [Finite (Reachable p s)]
    (w : List (StatePair I b)) (run : path p s w = some t) :
    ∃ w', path p s w' = some t ∧ w'.length < reachableCount p s := by
  classical
  letI := Fintype.ofFinite (Reachable p s)
  let start : Reachable p s := ⟨s, [], rfl⟩
  obtain ⟨t', lifted, val⟩ := Option.map_eq_some_iff.1 ((map_path p s w start).trans run)
  obtain ⟨w', found, len⟩ := ComparisonGraph.exists_short_path (liftGo p s) (liftJump p s)
    start _ w t' rfl lifted
  refine ⟨w', ?_, ?_⟩
  · change path p start.val w' = some t
    rw [← map_path, found, Option.map_some, val]
  · rw [reachableCount, Nat.card_eq_fintype_card]
    exact Nat.lt_of_lt_of_le len (ComparisonGraph.reachCard_le_card ..)

instance finiteReachable [Fintype I.View] [∀ v, Fintype (I.State v)] [Fintype I.Terminal]
    (p : Pricing I) (s : StatePair I b) : Finite (Reachable p s) := by
  classical
  haveI : Fintype (StatePair I b) := by unfold StatePair Node PairedRowBudget.Peaks; infer_instance
  exact Subtype.finite

/-- The shortened query preserves its channel and both endpoint observations.
A verdict, previously seen reason, or current cap needs strictly fewer actions
than the reachable-pair count. A last action may require the full count. -/
theorem shorten (p : Pricing I) (s : StatePair I b) [Finite (Reachable p s)] (q : Query I s.1) :
    ∃ q' : Query I s.1, q'.depth < reachableCount p s + tipDepth q ∧
      observe p s q' = observe p s q := by
  obtain ⟨w, t, last, run, len, obs⟩ := unroll p q s.2.1 s.2.2
  obtain ⟨w', run', short⟩ := short_path p s t w run
  obtain ⟨q', depth, same⟩ := prepend p w' s t last run'
  exact ⟨q', by rw [depth, len]; exact Nat.add_lt_add_right short _, same.trans obs.symm⟩

theorem shorten_le (p : Pricing I) (s : StatePair I b) [Finite (Reachable p s)] (q : Query I s.1) :
    ∃ q' : Query I s.1, q'.depth ≤ reachableCount p s ∧ observe p s q' = observe p s q := by
  obtain ⟨q', lt, eq⟩ := shorten p s q
  have one := tipDepth_le_one q
  exact ⟨q', by omega, eq⟩

noncomputable def bound (p : Pricing I) (b : Nat) (F G : Residual I v) :=
  reachableCount p (pair (normalize b F) (normalize b G))

theorem bounded_agree_iff (p : Pricing I) (b : Nat) (F G : Residual I v)
    [Finite (Reachable p (pair (normalize b F) (normalize b G)))] :
    (∀ q : Query I v, q.depth ≤ bound p b F G → (q.Holds p b F ↔ q.Holds p b G)) ↔
      Agree p b F G := by
  refine ⟨fun localAgree q => ?_, fun h q _ => h q⟩
  let s := pair (normalize b F) (normalize b G)
  obtain ⟨q', depth, eq⟩ := shorten_le p s q
  have h := localAgree q' depth
  have l : Eval p (normalize b F) q' = Eval p (normalize b F) q := congrArg (fun x => x.2.1) eq
  have r : Eval p (normalize b G) q' = Eval p (normalize b G) q := congrArg (fun x => x.2.2) eq
  exact (eval_normalize F q).trans (l.symm.to_iff.trans ((eval_normalize F q').symm.trans
    (h.trans ((eval_normalize G q').trans (r.to_iff.trans (eval_normalize G q).symm)))))

theorem contextual_iff_bounded (p : Pricing I) (b : Nat) (H G : History I v)
    [∀ {w} (a : I.Command w), DecidableEq (I.Response a)]
    [Finite (Reachable p (pair (normalize b (root H)) (normalize b (root G))))] :
    Contextual p b H G ↔ ∀ q : Query I v, q.depth ≤ bound p b (root H) (root G) →
      (q.Holds p b (root H) ↔ q.Holds p b (root G)) :=
  (contextual_iff_queries ..).trans (bounded_agree_iff ..).symm

/-- A minimum-depth separating query exists and fits the reachable-pair bound. -/
theorem shortest_separator (p : Pricing I) (b : Nat) (F G : Residual I v)
    [Finite (Reachable p (pair (normalize b F) (normalize b G)))]
    (different : ¬ Agree p b F G) :
    ∃ q : Query I v, ¬ (q.Holds p b F ↔ q.Holds p b G) ∧ q.depth ≤ bound p b F G ∧
      ∀ other : Query I v, ¬ (other.Holds p b F ↔ other.Holds p b G) → q.depth ≤ other.depth := by
  classical
  have fail : ¬ ∀ q : Query I v, q.depth ≤ bound p b F G → (q.Holds p b F ↔ q.Holds p b G) :=
    fun h => different ((bounded_agree_iff ..).1 h)
  obtain ⟨someQuery, fails⟩ := not_forall.mp fail
  obtain ⟨limited, separates⟩ := Classical.not_imp.mp fails
  let bad (d : Nat) : Prop := ∃ q : Query I v, q.depth = d ∧ ¬ (q.Holds p b F ↔ q.Holds p b G)
  have existsDepth : ∃ d, bad d := ⟨_, someQuery, rfl, separates⟩
  obtain ⟨q, atMin, hit⟩ := Nat.find_spec existsDepth
  refine ⟨q, hit, ?_, ?_⟩
  · rw [atMin]
    exact Nat.le_trans (Nat.find_min' existsDepth ⟨someQuery, rfl, separates⟩) limited
  · intro other h
    rw [atMin]
    exact Nat.find_min' existsDepth ⟨other, rfl, h⟩

end Minerva.Transition.FixedCapCutoff

/-- info: 'Minerva.Transition.FixedCapCutoff.tipDepth_le_one' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCutoff.tipDepth_le_one

/-- info: 'Minerva.Transition.FixedCapCutoff.reachable_child' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCutoff.reachable_child

/-- info: 'Minerva.Transition.FixedCapCutoff.reachable_invariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCutoff.reachable_invariant

/-- info: 'Minerva.Transition.FixedCapCutoff.finiteReachable' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCutoff.finiteReachable

/-- info: 'Minerva.Transition.FixedCapCutoff.shorten' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCutoff.shorten

/-- info: 'Minerva.Transition.FixedCapCutoff.shorten_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCutoff.shorten_le

/-- info: 'Minerva.Transition.FixedCapCutoff.bounded_agree_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCutoff.bounded_agree_iff

/-- info: 'Minerva.Transition.FixedCapCutoff.contextual_iff_bounded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCutoff.contextual_iff_bounded

/-- info: 'Minerva.Transition.FixedCapCutoff.shortest_separator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.FixedCapCutoff.shortest_separator
