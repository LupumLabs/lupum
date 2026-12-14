import Minerva.Verification.DotMapRekey
import Minerva.Verification.DotFunCausalMerge
import Minerva.Verification.DotSetInplace
import Station.Observations

/-! The generated `DotFun` calls interpret a keyed family of children,
all using the original pair contexts. Missing keys denote empty stores.
The outer map traversal itself is a semantic model, not an extraction. -/

open Aeneas Aeneas.Std Result
open minerva metis.dot_fun.store.ExcludedTraitImpl_0

noncomputable section

namespace Minerva.Verification.DotMapRekey

open DotFunCausalMerge Station PeerRelativeSummary

local instance : LinearOrder Dot := dotOrder
local notation "readEntry" => DotFunCausalMergeEntries.read

variable {K V L W : Type} [DecidableEq K] [DecidableEq L]

def Cell.atKey (k : K) : Cell K V → Option V
  | .live x => if x.1 = k then some x.2 else none
  | _ => none

private theorem read_merge (a b : Cell K V) (k : K) :
    (a.merge b).atKey k =
      match a.atKey k with
      | some v => if (b.atKey k).isSome || !b.status.seen then some v else none
      | none => if a.status.seen then none else b.atKey k := by
  cases a <;> cases b <;> simp [Cell.merge, Cell.atKey, Cell.status, DotState.seen]
  all_goals split_ifs <;> simp_all

private theorem seen_merge (a b : Cell K V) :
    (a.merge b).status.seen = (a.status.seen || b.status.seen) := by
  cases a <;> cases b <;> simp [Cell.merge, Cell.status, DotState.seen]
  split_ifs <;> rfl

/-- A canonical child per key, with one global context. The common cell
enforces coverage and disjointness across children at every dot. -/
structure Represents (children : K → Store V) (ctx : WholeState)
    (s : Frame Dot K V) : Prop where
  canonical : ∀ k, Canonical (children k)
  contextCanonical : WholeCanonical ctx
  lookup : ∀ k d, readEntry d (children k).entries.entries = (s d).atKey k
  seen : ∀ d, contextRead ctx d = (s d).status.seen

private theorem Represents.unique {children : K → Store V} {ctx : WholeState}
    {a b : Frame Dot K V} (left : Represents children ctx a) (right : Represents children ctx b) :
    a = b := by
  funext d
  have seen := (left.seen d).symm.trans (right.seen d)
  have entry (k : K) := (left.lookup k d).symm.trans (right.lookup k d)
  cases ha : a d <;> cases hb : b d <;> simp [ha, hb, Cell.status, DotState.seen] at seen ⊢
  · next y => simpa [ha, hb, Cell.atKey] using entry y.1
  · next x => simpa [ha, hb, Cell.atKey] using entry x.1
  · next x y =>
      have held := entry y.1
      simp [ha, hb, Cell.atKey] at held
      exact Prod.ext held.1 held.2

/-- Equations for the actual generated calls, without assuming that the
Rust outer loop has been translated or that it visits absent keys. -/
def ChildCalls (clone : core.clone.Clone V) (left right out : K → Store V)
    (lc rc joined : WholeState) : Prop :=
  (∀ k, causal_merge_from clone (left k) lc (right k) rc = ok (out k) ∧
        causal_merge clone (left k) lc (right k) rc = ok (out k)) ∧
    metis.dot_set.algebra.dot_set_merge_from_extraction_root lc rc = ok joined

private theorem bit (ctx : WholeState) (valid : WholeCanonical ctx) (d : Dot) :
    contextRead ctx d = decide (taggedDot d ∈ (denoteWhole ctx).dots) := by
  have result := dot_set_contains_exact ctx valid d
  unfold metis.dot_set.dot_set_contains_extraction_root at result
  rw [context_read_exact, bind_tc_ok] at result
  exact congrArg Prod.snd (Result.ok.inj result)

/-- Both forms of the captured child merge return normally and implement
the keyed model. The context merge is shared by every child. -/
theorem captured_children (clone : core.clone.Clone V) (normal : ∀ v, clone.clone v = ok v)
    {left right : K → Store V} {lc rc : WholeState} {a b : Frame Dot K V}
    (ha : Represents left lc a) (hb : Represents right rc b) :
    ∃ out joined, ChildCalls clone left right out lc rc joined ∧
      Represents out joined (merge a b) := by
  choose out inplace pureCall canonical reads using fun k =>
    merge_payload_spec clone normal (left k) (right k) lc rc (ha.canonical k) (hb.canonical k)
  obtain ⟨joined, call, valid, den⟩ :=
    WP.spec_imp_exists (DotSetInplace.merge_from_spec lc rc ha.contextCanonical hb.contextCanonical)
  refine ⟨out, joined, ⟨fun k => ⟨inplace k, pureCall k⟩, call⟩, ⟨canonical, valid, ?_, ?_⟩⟩
  · intro k d
    rw [reads k]
    simp only [keep, ha.lookup, hb.lookup, ha.seen, hb.seen, merge, read_merge]
    rfl
  · intro d
    change contextRead joined d = ((a d).merge (b d)).status.seen
    rw [seen_merge, ← ha.seen, ← hb.seen, bit joined valid, bit lc ha.contextCanonical,
      bit rc hb.contextCanonical, den]
    simp [pure.FrameSupport.merge]

/-- Read the pair criterion directly on the two returned families. The
projected inputs must already have been regrouped under their new keys. -/
theorem captured_pair_iff (source : core.clone.Clone V) (target : core.clone.Clone W)
    (sourceNormal : ∀ v, source.clone v = ok v) (targetNormal : ∀ w, target.clone w = ok w)
    (f : Dot → K × V → L × W)
    {left right : K → Store V} {left' right' : L → Store W}
    {lc rc : WholeState} {a b : Frame Dot K V}
    (ha : Represents left lc a) (hb : Represents right rc b)
    (ha' : Represents left' lc (project f a)) (hb' : Represents right' rc (project f b)) :
    ∃ out out' joined,
      ChildCalls source left right out lc rc joined ∧
      ChildCalls target left' right' out' lc rc joined ∧
      Represents out joined (merge a b) ∧
      (Represents out' joined (project f (merge a b)) ↔ SameKeyTests f a b) := by
  obtain ⟨out, joined, calls, valid⟩ := captured_children source sourceNormal ha hb
  obtain ⟨out', joined', calls', valid'⟩ := captured_children target targetNormal ha' hb'
  have same : joined = joined' := Result.ok.inj (calls.2.symm.trans calls'.2)
  subst joined'
  refine ⟨out, out', joined, calls, calls', valid, ?_⟩
  rw [← pair_iff]
  exact ⟨fun repr => repr.unique valid', fun square => square.symm ▸ valid'⟩

end Minerva.Verification.DotMapRekey

/-- info: 'Minerva.Verification.DotMapRekey.captured_children' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.captured_children

/-- info: 'Minerva.Verification.DotMapRekey.captured_pair_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.captured_pair_iff
