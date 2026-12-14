import Minerva.Transition.InfiniteRecording
import Mathlib.Data.Set.Finite.Lattice

set_option autoImplicit false

/-!
# Open languages of a labelled system with silent steps and endpoint marks

A `System` reads the canonical `MinervaOrder.Spine.LTS` over `Option A`. The label
`none` is silent; the label `some a` retains the letter `a`. `Reach` erases silent
steps and appends letters. `Open` is the open prefix language, and `Marked` gives one
endpoint language per mark. The premises of `WellFormed` hold at every reached state:
receptiveness against a common monitor, inputs only at quiescent states, silent
progress, finite branching, and a mark at each terminal state.

An infinite run is the existing `LTS.InfiniteRun` with a supplied `Recording` of its
labels. `Realizes` states that every finite prefix of `ω` is a retained prefix of the
run. Under finite branching and silent progress, `runs_iff_open` gives Koenig's lemma:
the infinite retained words are exactly the words with all finite prefixes open.
-/

namespace Minerva.Transition.OpenLanguage

open MinervaOrder.Spine

universe u v w

/-- A labelled system: `none` is the silent label, `input` names the external inputs,
and `mark` gives the endpoint letter of a state. -/
structure System (S : Type u) (A : Type v) (M : Type w) where
  lts : LTS S (Option A)
  input : A → Prop
  mark : S → Option M

/-- The retained word of the first `n` labels of a stream. -/
def Retained {A : Type v} (label : ℕ → Option A) (n : ℕ) : List A :=
  (List.range n).filterMap label

/-- Every finite prefix of `ω` is the retained word of a finite prefix of the stream. -/
def Realizes {A : Type v} (label : ℕ → Option A) (ω : ℕ → A) : Prop :=
  ∀ k, ∃ n, Retained label n = (List.range k).map ω

/-- The word `v` followed by the infinite word `ω`. -/
def prepend {A : Type v} : List A → (ℕ → A) → ℕ → A
  | [], ω => ω
  | a :: v, ω => fun k => Nat.casesOn k a (prepend v ω)

section Streams

variable {A : Type v}

/-! ## Retained words of streams -/

theorem retained_zero (label : ℕ → Option A) : Retained label 0 = [] := rfl

theorem retained_succ (label : ℕ → Option A) (n : ℕ) :
    Retained label (n + 1) = Retained label n ++ (label n).toList := by
  unfold Retained
  rw [List.range_succ, List.filterMap_append]
  cases h : label n <;> simp [h]

theorem retained_prefix (label : ℕ → Option A) {n m : ℕ} (h : n ≤ m) :
    Retained label n <+: Retained label m := by
  induction m with
  | zero =>
    obtain rfl := Nat.le_zero.mp h
    exact List.prefix_refl _
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with hlt | hge
    · rw [retained_succ]
      exact (ih (Nat.le_of_lt_succ hlt)).trans (List.prefix_append _ _)
    · obtain rfl : n = m + 1 := le_antisymm h hge
      exact List.prefix_refl _

theorem retained_length_succ (label : ℕ → Option A) (n : ℕ) :
    (Retained label (n + 1)).length ≤ (Retained label n).length + 1 := by
  rw [retained_succ, List.length_append]
  cases label n <;> simp

/-- Two retained prefixes of one stream agree where both are defined. -/
theorem retained_getElem (label : ℕ → Option A) {n m i : ℕ}
    (hn : i < (Retained label n).length) (hm : i < (Retained label m).length) :
    (Retained label n)[i] = (Retained label m)[i] := by
  rcases le_total n m with h | h
  · exact (retained_prefix label h).getElem hn
  · exact ((retained_prefix label h).getElem hm).symm

/-- A stream whose retained prefixes follow `ω` and grow without bound realizes `ω`. -/
theorem realizes_of_prefix {label : ℕ → Option A} {ω : ℕ → A}
    (hpre : ∀ n, Retained label n = (List.range (Retained label n).length).map ω)
    (hunb : ∀ k, ∃ n, k ≤ (Retained label n).length) : Realizes label ω := by
  classical
  intro k
  refine ⟨Nat.find (hunb k), ?_⟩
  have hk := Nat.find_spec (hunb k)
  have hmin : ∀ m < Nat.find (hunb k), ¬ k ≤ (Retained label m).length :=
    fun m hm => Nat.find_min (hunb k) hm
  have hlen : (Retained label (Nat.find (hunb k))).length = k := by
    generalize Nat.find (hunb k) = n0 at hk hmin ⊢
    cases n0 with
    | zero =>
      simp only [retained_zero, List.length_nil] at hk ⊢
      omega
    | succ n =>
      have h1 := hmin n (Nat.lt_succ_self n)
      have h2 := retained_length_succ label n
      omega
  rw [hpre, hlen]

/-- An unbounded stream determines the infinite word of its retained prefixes. -/
theorem exists_prefix_word {label : ℕ → Option A}
    (hunb : ∀ k, ∃ n, k ≤ (Retained label n).length) :
    ∃ ω : ℕ → A, ∀ n, Retained label n = (List.range (Retained label n).length).map ω := by
  choose N hN using fun k => hunb (k + 1)
  refine ⟨fun k => (Retained label (N k))[k]'(hN k), fun n => ?_⟩
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  rw [List.getElem_map, List.getElem_range]
  exact retained_getElem label hi (hN i)

theorem prepend_nil (ω : ℕ → A) : prepend [] ω = ω := rfl

theorem prepend_append (v v' : List A) (ω : ℕ → A) :
    prepend (v ++ v') ω = prepend v (prepend v' ω) := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    funext k
    cases k with
    | zero => rfl
    | succ k => exact congrFun ih k

theorem prepend_range (v : List A) (ω : ℕ → A) (k : ℕ) :
    (List.range (v.length + k)).map (prepend v ω) = v ++ (List.range k).map ω := by
  induction v with
  | nil => simp [prepend_nil]
  | cons a v ih =>
    rw [List.length_cons, show v.length + 1 + k = (v.length + k) + 1 by omega,
      List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
    exact congrArg (List.cons a) ih

theorem prepend_take (v : List A) (ω : ℕ → A) {k : ℕ} (hk : k ≤ v.length) :
    (List.range k).map (prepend v ω) = v.take k := by
  induction v generalizing k with
  | nil =>
    obtain rfl := Nat.le_zero.mp hk
    rfl
  | cons a v ih =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.take_succ_cons]
      exact congrArg (List.cons a) (ih (Nat.le_of_succ_le_succ hk))

/-- `v` follows `ω` from index `j`. -/
private def Follows (ω : ℕ → A) (j : ℕ) (v : List A) : Prop :=
  ∀ i (h : i < v.length), v[i] = ω (j + i)

private theorem follows_cons {ω : ℕ → A} {j : ℕ} {a : A} {v : List A} :
    Follows ω j (a :: v) ↔ a = ω j ∧ Follows ω (j + 1) v := by
  constructor
  · intro h
    refine ⟨h 0 (by simp), fun i hi => ?_⟩
    rw [show j + 1 + i = j + (i + 1) by omega]
    exact h (i + 1) (by simpa using hi)
  · rintro ⟨rfl, h⟩ i hi
    cases i with
    | zero => simp
    | succ i =>
      rw [show j + (i + 1) = j + 1 + i by omega]
      exact h i (by simpa using hi)

/-- A finite set of naturals has an upper bound. -/
private theorem bound_of_finite {T : Type u} {F : Set T} (hF : F.Finite) (f : T → ℕ) :
    ∃ B, ∀ t ∈ F, f t ≤ B := by
  obtain ⟨B, hB⟩ := Set.Finite.bddAbove (hF.image f)
  exact ⟨B, fun t ht => hB ⟨t, ht, rfl⟩⟩

end Streams

namespace System

variable {S : Type u} {A : Type v} {M : Type w} (X : System S A M)

/-- `X.Reach st w p`: from `st`, the retained word `w` leads to `p`. Silent steps are
erased; letter steps append their letter. -/
inductive Reach (st : S) : List A → S → Prop
  | nil : Reach st [] st
  | silent {w : List A} {p q : S} : Reach st w p → X.lts.step p none q → Reach st w q
  | letter {w : List A} {a : A} {p q : S} :
      Reach st w p → X.lts.step p (some a) q → Reach st (w ++ [a]) q

/-- `st` admits the word `w`. -/
def Open (st : S) (w : List A) : Prop := ∃ p, X.Reach st w p

/-- After `w`, the system can stop at a terminal state marked `m`. -/
def Marked (st : S) (w : List A) (m : M) : Prop :=
  ∃ p, X.Reach st w p ∧ X.lts.Terminal p ∧ X.mark p = some m

/-- No silent step leaves `p`. Terminal states are quiescent. -/
def Quiescent (p : S) : Prop := ∀ q, ¬ X.lts.step p none q

/-- `p` has a step on letter `a`. -/
def Enables (p : S) (a : A) : Prop := ∃ q, X.lts.step p (some a) q

/-- The silent steps of `X`. -/
def silent : LTS S Unit := ⟨fun p _ q => X.lts.step p none q⟩

/-- At a quiescent reached state, the legal letters after its word are exactly the
enabled inputs. -/
def Receptive (legal : List A → A → Prop) (st : S) : Prop :=
  ∀ w p, X.Reach st w p → X.Quiescent p → ∀ x, (legal w x ↔ X.input x ∧ X.Enables p x)

/-- A reached state that enables an input is quiescent: inputs occur at decision cuts. -/
def InputsAtCuts (st : S) : Prop :=
  ∀ w p, X.Reach st w p → ∀ x, X.input x → X.Enables p x → X.Quiescent p

/-- Every silent run from a reached state is finite. -/
def SilentProgress (st : S) : Prop := ∀ w p, X.Reach st w p → X.silent.MustComplete p

/-- A reached state has finitely many successors under each label. -/
def FiniteBranching (st : S) : Prop :=
  ∀ w p, X.Reach st w p → ∀ l, Set.Finite {q | X.lts.step p l q}

/-- A reached terminal state has a mark. -/
def MarkedTerminals (st : S) : Prop :=
  ∀ w p, X.Reach st w p → X.lts.Terminal p → (X.mark p).isSome

/-- The five premises for one side, at every reached state. -/
structure WellFormed (legal : List A → A → Prop) (st : S) : Prop where
  receptive : X.Receptive legal st
  cuts : X.InputsAtCuts st
  progress : X.SilentProgress st
  branching : X.FiniteBranching st
  marked : X.MarkedTerminals st

/-- `ω` is the retained word of an infinite run from `st`. -/
def Runs (st : S) (ω : ℕ → A) : Prop :=
  ∃ (run : X.lts.InfiniteRun st) (recording : InfiniteRecording.Recording run),
    Realizes recording.label ω

variable {X}

/-! ## Reachability -/

theorem Reach.trans {st p q : S} {w v : List A} (h : X.Reach st w p) (h' : X.Reach p v q) :
    X.Reach st (w ++ v) q := by
  induction h' with
  | nil => simpa using h
  | silent _ hs ih => exact .silent ih hs
  | letter _ hs ih =>
    rw [← List.append_assoc]
    exact .letter ih hs

/-- A reach on `w ++ v` passes through a state reached on `w`. -/
theorem Reach.split {st q : S} {w v : List A} (h : X.Reach st (w ++ v) q) :
    ∃ p, X.Reach st w p ∧ X.Reach p v q := by
  generalize hu : w ++ v = u at h
  induction h generalizing v with
  | nil =>
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hu
    exact ⟨st, .nil, .nil⟩
  | silent _ hs ih =>
    obtain ⟨p, hp, hpv⟩ := ih hu
    exact ⟨p, hp, .silent hpv hs⟩
  | @letter u a p0 q0 h0 hs ih =>
    rcases List.eq_nil_or_concat' v with rfl | ⟨v', b, rfl⟩
    · rw [List.append_nil] at hu
      subst hu
      exact ⟨q0, .letter h0 hs, .nil⟩
    · rw [← List.append_assoc] at hu
      obtain ⟨hu', hb⟩ := List.append_inj' hu rfl
      obtain rfl := List.singleton_inj.mp hb
      obtain ⟨p, hp, hpv⟩ := ih hu'
      exact ⟨p, hp, .letter hpv hs⟩

/-- The last letter of a reach on `w ++ [a]` leaves a state reached on `w`. -/
theorem Reach.last {st q : S} {w : List A} {a : A} (h : X.Reach st (w ++ [a]) q) :
    ∃ p, X.Reach st w p ∧ X.Enables p a := by
  generalize hu : w ++ [a] = u at h
  induction h with
  | nil => exact absurd hu (by simp)
  | silent _ _ ih => exact ih hu
  | @letter u b p0 q0 h0 hs _ =>
    obtain ⟨rfl, hb⟩ := List.append_inj' hu rfl
    obtain rfl := List.singleton_inj.mp hb
    exact ⟨p0, h0, q0, hs⟩

/-- The open language is closed under prefixes. -/
theorem Open.prefix {st : S} {w v : List A} (h : X.Open st (w ++ v)) : X.Open st w := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨p, hp, -⟩ := hq.split
  exact ⟨p, hp⟩

theorem Open.of_prefix {st : S} {w v : List A} (hp : w <+: v) (h : X.Open st v) :
    X.Open st w := by
  obtain ⟨t, rfl⟩ := hp
  exact h.prefix

/-- Each reach is a labelled path of the underlying system with the same retained word. -/
theorem Reach.path {st q : S} {w : List A} (h : X.Reach st w q) :
    ∃ u, X.lts.Path u st q ∧ u.filterMap id = w := by
  induction h with
  | nil => exact ⟨[], .nil st, rfl⟩
  | silent _ hs ih =>
    obtain ⟨u, hu, rfl⟩ := ih
    exact ⟨u ++ [none], hu.snoc hs, by simp⟩
  | @letter w a p q _ hs ih =>
    obtain ⟨u, hu, rfl⟩ := ih
    exact ⟨u ++ [some a], hu.snoc hs, by simp⟩

/-- Along a stream of steps, silent progress at a state forces a later letter. -/
theorem exists_letter {state : ℕ → S} {label : ℕ → Option A}
    (step : ∀ n, X.lts.step (state n) (label n) (state (n + 1))) (n : ℕ)
    (h : X.silent.MustComplete (state n)) : ∃ m, (label (n + m)).isSome := by
  suffices key : ∀ q, X.silent.MustComplete q → ∀ n, state n = q →
      ∃ m, (label (n + m)).isSome from key _ h n rfl
  intro q hq
  induction hq with
  | intro q _ ih =>
    intro n hn
    cases hl : label n with
    | some a => exact ⟨0, by simp [hl]⟩
    | none =>
      have hs := step n
      rw [hl, hn] at hs
      obtain ⟨m, hm⟩ := ih (state (n + 1)) ⟨(), hs⟩ (n + 1) rfl
      exact ⟨m + 1, by rwa [show n + (m + 1) = n + 1 + m by omega]⟩

/-- Along a stream of steps with silent progress at every state, the retained word grows
without bound. -/
theorem retained_unbounded {state : ℕ → S} {label : ℕ → Option A}
    (step : ∀ n, X.lts.step (state n) (label n) (state (n + 1)))
    (hp : ∀ n, X.silent.MustComplete (state n)) :
    ∀ k, ∃ n, k ≤ (Retained label n).length := by
  intro k
  induction k with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨n, hn⟩ := ih
    obtain ⟨m, hm⟩ := exists_letter step n (hp n)
    refine ⟨n + m + 1, ?_⟩
    have hle := (retained_prefix label (Nat.le_add_right n m)).length_le
    rw [retained_succ, List.length_append]
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp hm
    rw [ha]
    simp only [Option.toList_some, List.length_singleton]
    omega

/-! ## Infinite runs -/

/-- The first `n` steps of a recorded run reach its `n`-th state on the retained word. -/
theorem reach_retained {st : S} (run : X.lts.InfiniteRun st)
    (recording : InfiniteRecording.Recording run) (n : ℕ) :
    X.Reach st (Retained recording.label n) (run.state n) := by
  induction n with
  | zero =>
    rw [retained_zero, run.start]
    exact .nil
  | succ n ih =>
    rw [retained_succ]
    have hs := recording.step n
    cases h : recording.label n with
    | none =>
      rw [h] at hs
      simpa using Reach.silent ih hs
    | some a =>
      rw [h] at hs
      exact .letter ih hs

/-- Every finite prefix of an infinite retained word is open. -/
theorem Runs.open {st : S} {ω : ℕ → A} (h : X.Runs st ω) (k : ℕ) :
    X.Open st ((List.range k).map ω) := by
  obtain ⟨run, recording, hr⟩ := h
  obtain ⟨n, hn⟩ := hr k
  exact ⟨run.state n, hn ▸ reach_retained run recording n⟩

/-- A stream of steps from `st` as a run with its recording. -/
theorem runs_of_stream {st : S} {ω : ℕ → A} (state : ℕ → S) (label : ℕ → Option A)
    (start : state 0 = st) (step : ∀ n, X.lts.step (state n) (label n) (state (n + 1)))
    (hr : Realizes label ω) : X.Runs st ω :=
  ⟨⟨state, start, fun n => ⟨label n, step n⟩⟩, ⟨label, step⟩, hr⟩

/-- One step in front of an infinite run. -/
theorem Runs.cons {p q : S} {l : Option A} {ω : ℕ → A} (hs : X.lts.step p l q)
    (h : X.Runs q ω) : X.Runs p (prepend l.toList ω) := by
  obtain ⟨run, recording, hr⟩ := h
  let state : ℕ → S := fun n => Nat.casesOn n p run.state
  let label : ℕ → Option A := fun n => Nat.casesOn n l recording.label
  have hret : ∀ n, Retained label (n + 1) = l.toList ++ Retained recording.label n := by
    intro n
    unfold Retained
    rw [List.range_succ_eq_map, List.filterMap_cons, List.filterMap_map]
    cases l <;> rfl
  refine runs_of_stream state label rfl (fun n => ?_) fun k => ?_
  · cases n with
    | zero =>
      show X.lts.step p l (run.state 0)
      rw [run.start]
      exact hs
    | succ n => exact recording.step n
  · cases l with
    | none =>
      obtain ⟨n, hn⟩ := hr k
      exact ⟨n + 1, by rw [hret, hn]; rfl⟩
    | some a =>
      cases k with
      | zero => exact ⟨0, rfl⟩
      | succ k =>
        obtain ⟨n, hn⟩ := hr k
        refine ⟨n + 1, ?_⟩
        rw [hret, hn, List.range_succ_eq_map, List.map_cons, List.map_map]
        rfl

/-- A reach in front of an infinite run. -/
theorem Runs.of_reach {st p : S} {v : List A} {ω : ℕ → A} (hv : X.Reach st v p)
    (h : X.Runs p ω) : X.Runs st (prepend v ω) := by
  induction hv generalizing ω with
  | nil => exact h
  | silent _ hs ih => exact ih (h.cons hs)
  | @letter w a p0 q _ hs ih =>
    rw [prepend_append]
    exact ih (h.cons hs)

/-! ## Koenig's lemma -/

variable (X) in
/-- A path of exactly `N` steps from `q` whose retained word follows `ω` from `j`. -/
private def Ext (ω : ℕ → A) (q : S) (j N : ℕ) : Prop :=
  ∃ u p, X.lts.Path u q p ∧ u.length = N ∧ Follows ω j (u.filterMap id)

private theorem ext_zero (ω : ℕ → A) (q : S) (j : ℕ) : X.Ext ω q j 0 :=
  ⟨[], q, .nil q, rfl, fun i h => absurd h (by simp)⟩

private theorem ext_succ {ω : ℕ → A} {q : S} {j N : ℕ} :
    X.Ext ω q j (N + 1) ↔ ∃ q', (X.lts.step q none q' ∧ X.Ext ω q' j N) ∨
      (X.lts.step q (some (ω j)) q' ∧ X.Ext ω q' (j + 1) N) := by
  constructor
  · rintro ⟨u, p, hu, hlen, hf⟩
    cases u with
    | nil => simp at hlen
    | cons l u =>
      obtain ⟨q', hs, hu'⟩ := (LTS.Path.cons_iff X.lts).mp hu
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      cases l with
      | none => exact ⟨q', Or.inl ⟨hs, u, p, hu', hlen, by simpa using hf⟩⟩
      | some a =>
        change Follows ω j (a :: u.filterMap id) at hf
        rw [follows_cons] at hf
        obtain ⟨rfl, hf⟩ := hf
        exact ⟨q', Or.inr ⟨hs, u, p, hu', hlen, hf⟩⟩
  · rintro ⟨q', ⟨hs, u, p, hu, hlen, hf⟩ | ⟨hs, u, p, hu, hlen, hf⟩⟩
    · exact ⟨none :: u, p, .cons hs hu, by simp [hlen], by simpa using hf⟩
    · refine ⟨some (ω j) :: u, p, .cons hs hu, by simp [hlen], ?_⟩
      change Follows ω j (ω j :: u.filterMap id)
      rw [follows_cons]
      exact ⟨rfl, hf⟩

private theorem ext_mono {ω : ℕ → A} {q : S} {j N M : ℕ} (h : X.Ext ω q j N) (hMN : M ≤ N) :
    X.Ext ω q j M := by
  induction M generalizing q j N with
  | zero => exact ext_zero ω q j
  | succ M ih =>
    obtain ⟨N, rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
    obtain ⟨q', ⟨hs, he⟩ | ⟨hs, he⟩⟩ := ext_succ.mp h
    · exact ext_succ.mpr ⟨q', Or.inl ⟨hs, ih he (by omega)⟩⟩
    · exact ext_succ.mpr ⟨q', Or.inr ⟨hs, ih he (by omega)⟩⟩

/-- A state with paths of every length along `ω` has a successor with the same property:
it has finitely many successors on the two labels that follow `ω`. -/
private theorem good_child {ω : ℕ → A} {q : S} {j : ℕ}
    (h1 : Set.Finite {q' | X.lts.step q none q'})
    (h2 : Set.Finite {q' | X.lts.step q (some (ω j)) q'})
    (hg : ∀ N, X.Ext ω q j N) :
    ∃ q', (X.lts.step q none q' ∧ ∀ N, X.Ext ω q' j N) ∨
      (X.lts.step q (some (ω j)) q' ∧ ∀ N, X.Ext ω q' (j + 1) N) := by
  classical
  by_contra hno
  simp only [not_exists, not_or, not_and, not_forall] at hno
  let f1 : S → ℕ := fun q' =>
    if hs : X.lts.step q none q' then Classical.choose ((hno q').1 hs) else 0
  let f2 : S → ℕ := fun q' =>
    if hs : X.lts.step q (some (ω j)) q' then Classical.choose ((hno q').2 hs) else 0
  obtain ⟨B1, hB1⟩ := bound_of_finite h1 f1
  obtain ⟨B2, hB2⟩ := bound_of_finite h2 f2
  obtain ⟨q', ⟨hs, he⟩ | ⟨hs, he⟩⟩ := ext_succ.mp (hg (max B1 B2 + 1))
  · have hb : f1 q' ≤ B1 := hB1 q' hs
    have hn := Classical.choose_spec ((hno q').1 hs)
    simp only [f1, dif_pos hs] at hb
    exact hn (ext_mono he (by omega))
  · have hb : f2 q' ≤ B2 := hB2 q' hs
    have hn := Classical.choose_spec ((hno q').2 hs)
    simp only [f2, dif_pos hs] at hb
    exact hn (ext_mono he (by omega))

/-- Koenig's lemma for open languages: under finite branching and silent progress, a word
whose finite prefixes are all open is the retained word of an infinite run. -/
theorem runs_of_open {st : S} {ω : ℕ → A} (hb : X.FiniteBranching st)
    (hp : X.SilentProgress st) (ho : ∀ k, X.Open st ((List.range k).map ω)) :
    X.Runs st ω := by
  classical
  let Node := {c : S × ℕ // X.Reach st ((List.range c.2).map ω) c.1 ∧ ∀ N, X.Ext ω c.1 c.2 N}
  have root : ∀ N, X.Ext ω st 0 N := by
    intro N
    obtain ⟨p, hp⟩ := ho N
    obtain ⟨u, hu, hw⟩ := hp.path
    have hlen : N ≤ u.length := by
      have := List.length_filterMap_le id u
      rw [hw, List.length_map, List.length_range] at this
      exact this
    refine ext_mono ⟨u, p, hu, rfl, fun i hi => ?_⟩ hlen
    simp only [hw, List.getElem_map, List.getElem_range, Nat.zero_add]
  have child : ∀ c : Node, ∃ (l : Option A) (c' : Node), X.lts.step c.1.1 l c'.1.1 ∧
      ((l = none ∧ c'.1.2 = c.1.2) ∨ (l = some (ω c.1.2) ∧ c'.1.2 = c.1.2 + 1)) := by
    rintro ⟨⟨q, j⟩, hr, hg⟩
    obtain ⟨q', ⟨hs, hg'⟩ | ⟨hs, hg'⟩⟩ :=
      good_child (hb _ _ hr none) (hb _ _ hr (some (ω j))) hg
    · exact ⟨none, ⟨⟨q', j⟩, .silent hr hs, hg'⟩, hs, Or.inl ⟨rfl, rfl⟩⟩
    · refine ⟨some (ω j), ⟨⟨q', j + 1⟩, ?_, hg'⟩, hs, Or.inr ⟨rfl, rfl⟩⟩
      rw [List.range_succ, List.map_append, List.map_singleton]
      exact .letter hr hs
  choose lab nxt hstep hidx using child
  let start : Node := ⟨⟨st, 0⟩, .nil, root⟩
  let node : ℕ → Node := fun n => nxt^[n] start
  have hnode : ∀ n, node (n + 1) = nxt (node n) := fun n =>
    Function.iterate_succ_apply' nxt n start
  let state : ℕ → S := fun n => (node n).1.1
  let label : ℕ → Option A := fun n => lab (node n)
  have step : ∀ n, X.lts.step (state n) (label n) (state (n + 1)) := by
    intro n
    simp only [state, label, hnode]
    exact hstep (node n)
  have hret : ∀ n, Retained label n = (List.range (node n).1.2).map ω := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [retained_succ, ih, hnode]
      rcases hidx (node n) with ⟨hl, hj⟩ | ⟨hl, hj⟩
      · simp only [label, hl, hj, Option.toList_none, List.append_nil]
      · simp only [label, hl, hj, Option.toList_some, List.range_succ, List.map_append,
          List.map_singleton]
  have hlen : ∀ n, (Retained label n).length = (node n).1.2 := fun n => by
    rw [hret, List.length_map, List.length_range]
  refine runs_of_stream state label rfl step (realizes_of_prefix (fun n => ?_) ?_)
  · rw [hlen, hret]
  · exact retained_unbounded step fun n => hp _ _ (node n).2.1

/-- Under finite branching and silent progress, the infinite retained words are the
words with all finite prefixes open. -/
theorem runs_iff_open {st : S} {ω : ℕ → A} (hb : X.FiniteBranching st)
    (hp : X.SilentProgress st) : X.Runs st ω ↔ ∀ k, X.Open st ((List.range k).map ω) :=
  ⟨Runs.open, runs_of_open hb hp⟩

end System

/-! ## Language equality -/

/-- Two anchored systems admit the same finite words. -/
def OpenLanguagesEqual {S : Type u} {S' : Type w} {A : Type v} {M M' : Type*}
    (X : System S A M) (st : S) (Y : System S' A M') (st' : S') : Prop :=
  ∀ w, X.Open st w ↔ Y.Open st' w

/-- Two anchored systems have the same endpoint language for each mark. -/
def MarkedLanguagesEqual {S : Type u} {S' : Type w} {A : Type v} {M : Type*}
    (X : System S A M) (st : S) (Y : System S' A M) (st' : S') : Prop :=
  ∀ w m, X.Marked st w m ↔ Y.Marked st' w m

end Minerva.Transition.OpenLanguage

/-- info: 'Minerva.Transition.OpenLanguage.System' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System

/-- info: 'Minerva.Transition.OpenLanguage.Retained' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.Retained

/-- info: 'Minerva.Transition.OpenLanguage.Realizes' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.Realizes

/-- info: 'Minerva.Transition.OpenLanguage.prepend' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.prepend

/-- info: 'Minerva.Transition.OpenLanguage.retained_zero' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.retained_zero

/-- info: 'Minerva.Transition.OpenLanguage.retained_succ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.retained_succ

/-- info: 'Minerva.Transition.OpenLanguage.retained_prefix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.retained_prefix

/-- info: 'Minerva.Transition.OpenLanguage.retained_length_succ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.retained_length_succ

/-- info: 'Minerva.Transition.OpenLanguage.retained_getElem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.retained_getElem

/-- info: 'Minerva.Transition.OpenLanguage.realizes_of_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.realizes_of_prefix

/-- info: 'Minerva.Transition.OpenLanguage.exists_prefix_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.exists_prefix_word

/-- info: 'Minerva.Transition.OpenLanguage.prepend_nil' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.prepend_nil

/-- info: 'Minerva.Transition.OpenLanguage.prepend_append' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.prepend_append

/-- info: 'Minerva.Transition.OpenLanguage.prepend_range' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.prepend_range

/-- info: 'Minerva.Transition.OpenLanguage.prepend_take' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.prepend_take

/-- info: 'Minerva.Transition.OpenLanguage.System.Reach' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.Reach

/-- info: 'Minerva.Transition.OpenLanguage.System.Open' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.Open

/-- info: 'Minerva.Transition.OpenLanguage.System.Marked' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.Marked

/-- info: 'Minerva.Transition.OpenLanguage.System.Quiescent' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.Quiescent

/-- info: 'Minerva.Transition.OpenLanguage.System.Enables' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.Enables

/-- info: 'Minerva.Transition.OpenLanguage.System.silent' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.silent

/-- info: 'Minerva.Transition.OpenLanguage.System.Receptive' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.Receptive

/-- info: 'Minerva.Transition.OpenLanguage.System.InputsAtCuts' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.InputsAtCuts

/-- info: 'Minerva.Transition.OpenLanguage.System.SilentProgress' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.SilentProgress

/-- info: 'Minerva.Transition.OpenLanguage.System.FiniteBranching' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.FiniteBranching

/-- info: 'Minerva.Transition.OpenLanguage.System.MarkedTerminals' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.MarkedTerminals

/-- info: 'Minerva.Transition.OpenLanguage.System.WellFormed' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.WellFormed

/-- info: 'Minerva.Transition.OpenLanguage.System.Runs' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.Runs

/-- info: 'Minerva.Transition.OpenLanguage.System.Reach.trans' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.Reach.trans

/-- info: 'Minerva.Transition.OpenLanguage.System.Reach.split' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.Reach.split

/-- info: 'Minerva.Transition.OpenLanguage.System.Reach.last' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.Reach.last

/-- info: 'Minerva.Transition.OpenLanguage.System.Open.prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.Open.prefix

/-- info: 'Minerva.Transition.OpenLanguage.System.Open.of_prefix' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.Open.of_prefix

/-- info: 'Minerva.Transition.OpenLanguage.System.Reach.path' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.Reach.path

/-- info: 'Minerva.Transition.OpenLanguage.System.exists_letter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.exists_letter

/-- info: 'Minerva.Transition.OpenLanguage.System.retained_unbounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.retained_unbounded

/-- info: 'Minerva.Transition.OpenLanguage.System.reach_retained' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.reach_retained

/-- info: 'Minerva.Transition.OpenLanguage.System.Runs.open' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.Runs.open

/-- info: 'Minerva.Transition.OpenLanguage.System.runs_of_stream' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.runs_of_stream

/-- info: 'Minerva.Transition.OpenLanguage.System.Runs.cons' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.Runs.cons

/-- info: 'Minerva.Transition.OpenLanguage.System.Runs.of_reach' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.Runs.of_reach

/-- info: 'Minerva.Transition.OpenLanguage.System.runs_of_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.runs_of_open

/-- info: 'Minerva.Transition.OpenLanguage.System.runs_iff_open' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.System.runs_iff_open

/-- info: 'Minerva.Transition.OpenLanguage.OpenLanguagesEqual' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.OpenLanguagesEqual

/-- info: 'Minerva.Transition.OpenLanguage.MarkedLanguagesEqual' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.OpenLanguage.MarkedLanguagesEqual
