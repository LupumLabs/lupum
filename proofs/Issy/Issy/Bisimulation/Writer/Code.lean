import Issy.Bisimulation.Writer.Layout
import Issy.Bisimulation.Readout

/-! Semantics of the shared atom-free fragment emitted by Or. -/

namespace Issy.Bisimulation.Writer

open Aeneas Aeneas.Std MinervaOrder.Spine Readout

abbrev Term := Formula ℕ
abbrev Buffer := Slice Node

/-- Truth on every system and modal depth. Conjunction association and
the presence of a trailing truth node are immaterial to both. -/
structure Same (φ ψ : Term) : Prop where
  height : depth φ = depth ψ
  truth : ∀ (T : LTS ℕ ℕ) x, Sat T x φ ↔ Sat T x ψ

/-- Each edge points strictly backwards in the actual node buffer. -/
inductive Represents (v : Buffer) : ℕ → Term → Prop where
  | tt {i} : v.val[i]? = some .True → Represents v i .tt
  | neg {i j φ} : v.val[i]? = some (.Not j) → j.val < i →
      Represents v j.val φ → Represents v i (.neg φ)
  | and {i j k φ ψ} : v.val[i]? = some (.And j k) → j.val < i → k.val < i →
      Represents v j.val φ → Represents v k.val ψ → Represents v i (.and φ ψ)
  | dia {i l j φ} : v.val[i]? = some (.Diamond l j) → j.val < i →
      Represents v j.val φ → Represents v i (.dia l.val φ)
  | equiv {i φ ψ} : Represents v i φ → Same φ ψ → Represents v i ψ

/-- Unfold the actual indices. Unused cases totalize the function on
malformed and out-of-fragment buffers, which cannot satisfy Represents. -/
def unfoldAt (v : Buffer) (i : ℕ) : Term :=
  let body (j : Std.Usize) := if _h : j.val < i then unfoldAt v j.val else .tt
  match v.val[i]? with
  | some (.Not j) => .neg (body j)
  | some (.And j k) => .and (body j) (body k)
  | some (.Diamond l j) => .dia l.val (body j)
  | _ => .tt
termination_by i

variable {v w u : Buffer} {i n m p : ℕ} {φ : Term}

theorem Represents.sound (h : Represents v i φ) : Same (unfoldAt v i) φ := by
  induction h with
  | tt atI =>
    rw [unfoldAt, atI]
    exact ⟨rfl, fun _ _ => Iff.rfl⟩
  | neg atI lt _ ih =>
    rw [unfoldAt]
    simp only [atI, dif_pos lt]
    exact ⟨ih.height, fun T x => not_congr (ih.truth T x)⟩
  | and atI lt gt _ _ ih jh =>
    rw [unfoldAt]
    simp only [atI, dif_pos lt, dif_pos gt]
    exact ⟨congrArg₂ max ih.height jh.height, fun T x => and_congr (ih.truth T x) (jh.truth T x)⟩
  | dia atI lt _ ih =>
    rw [unfoldAt]
    simp only [atI, dif_pos lt]
    exact ⟨congrArg Nat.succ ih.height, fun T _ =>
      exists_congr fun y => and_congr Iff.rfl (ih.truth T y)⟩
  | equiv _ eq ih =>
    exact ⟨ih.height.trans eq.height, fun T x => (ih.truth T x).trans (eq.truth T x)⟩

/-- Prefix extension, tracking the entire initialized interval, including
nodes that cease to be the current accumulator. -/
structure Extends (v : Buffer) (n : ℕ) (w : Buffer) (m : ℕ) : Prop where
  length : w.length = v.length
  mono : n ≤ m
  keep : ∀ {i φ}, i < n → Represents v i φ → Represents w i φ
  wrote : ∀ j, n ≤ j → j < m → ∃ φ, Represents w j φ

theorem Extends.refl (v : Buffer) (n : ℕ) : Extends v n v n :=
  ⟨rfl, le_rfl, fun _ h => h, fun _ lo hi => False.elim (Nat.not_lt_of_le lo hi)⟩

theorem Extends.trans (a : Extends v n w m) (b : Extends w m u p) : Extends v n u p := by
  refine ⟨b.length.trans a.length, a.mono.trans b.mono,
    fun lt h => b.keep (lt.trans_le a.mono) (a.keep lt h), ?_⟩
  intro j lo hi
  rcases lt_or_ge j m with lt | ge
  · obtain ⟨ψ, ok⟩ := a.wrote j lo lt
    exact ⟨ψ, b.keep lt ok⟩
  · exact b.wrote j ge hi

theorem Represents.keep (h : Represents v i φ) (j : Std.Usize) (lt : i < j.val) (node : Node) :
    Represents (v.set j node) i φ := by
  have old {k a} (hk : k < j.val) (atK : v.val[k]? = some a) :
      (v.set j node).val[k]? = some a := by
    simp [Slice.set_val_eq, hk.ne', atK]
  induction h with
  | tt atI => exact .tt (old lt atI)
  | neg atI l _ ih => exact .neg (old lt atI) l (ih (l.trans lt))
  | and atI l r _ _ ih jh => exact .and (old lt atI) l r (ih (l.trans lt)) (jh (r.trans lt))
  | dia atI l _ ih => exact .dia (old lt atI) l (ih (l.trans lt))
  | equiv _ eq ih => exact .equiv (ih lt) eq

theorem Extends.push {j : Std.Usize} {node : Node}
    (h : Represents (v.set j node) j.val φ) :
    Extends v j.val (v.set j node) (j.val + 1) := by
  refine ⟨by simp, Nat.le_succ _, fun lt ok => ok.keep j lt node, ?_⟩
  intro k lo hi
  obtain rfl : k = j.val := by omega
  exact ⟨φ, h⟩

private theorem height_conj (xs : List Term) (n : ℕ) :
    depth (.conj xs) ≤ n ↔ ∀ ψ ∈ xs, depth ψ ≤ n := by
  induction xs with
  | nil => simp [Formula.conj, depth]
  | cons x xs ih =>
    change max (depth x) (depth (.conj xs)) ≤ n ↔ _
    simp [ih]

theorem Same.single (φ : Term) : Same φ (.conj [φ]) := by
  exact ⟨by simp [Formula.conj, depth], fun T x => by simp [sat_conj]⟩

theorem Same.snoc (xs : List Term) (φ : Term) :
    Same (.and (.conj xs) φ) (.conj (xs ++ [φ])) := by
  constructor
  · apply le_antisymm
    · rw [depth, max_le_iff, height_conj]
      have h := (height_conj (xs ++ [φ]) _).mp le_rfl
      exact ⟨fun ψ m => h ψ (by simp [m]), h φ (by simp)⟩
    · rw [height_conj, depth]
      intro ψ h
      simp only [List.mem_append, List.mem_singleton] at h
      rcases h with m | rfl
      · exact ((height_conj xs _).mp le_rfl ψ m).trans (le_max_left _ _)
      · exact le_max_right _ _
  · intro T x
    simp [sat_conj, or_imp, forall_and]

def orient (left : Bool) (φ : Term) : Term := if left then φ else .neg φ

def readRow (c : Row) (children : ℕ → Term) : Term :=
  orient c.from_left (.dia c.label.val
    (.conj ((List.range c.replies_len.val).map fun k => orient c.from_left (children k))))

/-- The ordered label charges in a node prefix. Multiplicity matters. -/
def modalLabels (v : Buffer) (n : ℕ) : List ℕ :=
  (v.val.take n).filterMap fun node =>
    match node with
    | .Diamond l _ | .Box l _ => some l.val
    | _ => none

/-- Each reachable row contributes one diamond in record order. -/
def rowLabels (s : Graph) (live : ℕ → Bool) (n : ℕ) : List ℕ :=
  (List.range n).filterMap fun i =>
    if live i then (s.challenges.val[i]?).map (fun c => c.label.val) else none

/-- The single-record contract needed by the outer traversal. -/
def WritesRecord : Prop :=
  ∀ (c : Row) (replies roots : Slice Std.Usize) (v : Buffer) (next : Std.Usize)
    (children : ℕ → Term),
    c.replies_start.val + c.replies_len.val ≤ replies.length →
    next.val + cost c ≤ v.length →
    0 < next.val → Represents v 0 .tt →
    (∀ k, k < c.replies_len.val →
      ∀ hk : c.replies_start.val + k < replies.length,
      let j := replies.val[c.replies_start.val + k].val
      ∃ hj : j < roots.length, roots.val[j].val < next.val ∧
        Represents v roots.val[j].val (children k)) →
    ∃ last w, or.bisimulation.write_record c replies roots v next = Result.ok (last, w) ∧
      last.val = next.val + cost c ∧ Extends v next.val w last.val ∧
      Represents w (last.val - 1) (readRow c children) ∧
      modalLabels w last.val = modalLabels v next.val ++ [c.label.val]

end Issy.Bisimulation.Writer

/-- info: 'Issy.Bisimulation.Writer.Represents.sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.Represents.sound

/-- info: 'Issy.Bisimulation.Writer.Extends.refl' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.Extends.refl

/-- info: 'Issy.Bisimulation.Writer.Extends.trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.Extends.trans

/-- info: 'Issy.Bisimulation.Writer.Represents.keep' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.Represents.keep

/-- info: 'Issy.Bisimulation.Writer.Extends.push' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.Extends.push

/-- info: 'Issy.Bisimulation.Writer.Same.single' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.Same.single

/-- info: 'Issy.Bisimulation.Writer.Same.snoc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Issy.Bisimulation.Writer.Same.snoc
