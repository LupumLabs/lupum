import Minerva.Affect.Trajectory

/-!
# Definability of one-port commands

This module records the decision in the trajectory answer of
`Minerva.Affect.Trajectory`. Commands are all maps into the answer. Program laws are
postconditions of generated execution. They are not equations of the model.

Setting. One world, closed Boolean output, the `ud` signature, any fault policy `P`. A command
owns `r` and receives one opaque suspension with captured footprint `K ∌ r` and two tail-only
branches, force and discard. At one world the suspension is a pair of answers at `K`, so a
command is a family `PortCmd P r` of maps `Ans P K → Ans P K → Ans P (insert r K)` (the prompt's
C3, `Cmd(Cap_r ⊗ Once(I;I), I) ≅ Π_K Set(A(K)², A({r} ⊎ K))`). This isomorphism with the
owned model is the report's statement; it is not mechanized here.

* `pre hK n x` runs `use r` `n` times, then `dispose r`, then the answer `x`.
* `j0` to `j4` are the five maps of C3. `j5` reads both branches through the exit mode of the
  discard answer. Every map is accounted (`port_accounted`): accounting is a property of `T`.
* The four laws are separate predicates. `Sealed`: the command's own events lie on `r`, and the
  rest of the answer is one branch answer, unchanged. `OneEntry`: at most one accepted entry, so
  the answer reads at most one branch. `Causal`: the own events on `r` depend on no branch and
  on no footprint. `UniformChoice`: the branch that the answer reads does not depend on the
  footprint.
* Law table: `j0_laws`; `j1` breaks `Sealed` only, `j3` `Causal` only, `j4` `UniformChoice`
  only, `j5` `OneEntry` only (`laws_independent`). `j2` breaks `OneEntry` and `UniformChoice`.
* `OnePort` is the normal form `use r; ...; use r; dispose r; enter s`. `onePort_iff_laws`: a
  map is the denotation of a one-port program if and only if it satisfies the four laws.
* `j0_comp_h_eq_j2`: precomposition of `j0` with the value map `hSwap` is `j2`. So no class
  that contains `j0`, excludes `j2` and is closed under precomposition with value maps exists
  (`no_closed_class`, `laws_not_closed`).
* `j4_equivariant`: `j4` commutes with every label permutation that fixes `r` on paths. So
  equivariance is not the uniformity law.
* `strands_counts`, `strandsAll_counts`: the C1 fibre counts under the other two fault policies
  (31, 6, 0, 16 and 27, 6, 0, 12). `audit_counts` has the counts under `returns`.

Non-claims. The model has no recoverable refusal, so one request and one accepted entry are not
distinguishable here. `OneEntry` bounds what the answer reads; that is the accepted-entry rule.
No characterization for two ports, returned payloads or case on replies (register Q115). No
computation category of lawful maps (Q116). No execution theorem: the laws hold at generated
code by the slices G2 and V1.
-/

namespace Minerva.Affect.TrajectoryDefinability

open Minerva.Affect.OwnedOnce
open Minerva.Affect.Trajectory

variable {L : Type} [DecidableEq L]

/-! ## The one-port setting -/

/-- The answer at captured footprint `K`: closed Boolean output over `ud`. -/
abbrev Ans (P : FaultPolicy L) (K : Finset L) : Type := T ud P (Closed Bool) K

/-- A command that owns `r` and receives one suspension with captured footprint `K ∌ r`. The two
arguments are the force and the discard answers. -/
abbrev PortCmd (P : FaultPolicy L) (r : L) : Type :=
  ∀ K : Finset L, r ∉ K → Ans P K → Ans P K → Ans P (insert r K)

/-- The label of an action. -/
def actLabel : UD L → L
  | .use l => l
  | .dispose l => l

/-- The action is on `r`. -/
def onR (r : L) (a : UD L) : Bool := decide (actLabel a = r)

/-- The events of an answer on `r`, in order. -/
def ownEvents {P : FaultPolicy L} {Y : Fam L} {H : Finset L} (r : L) (t : T ud P Y H) :
    List (UD L) :=
  t.path.filter (onR r)

/-- Every action of a run from `H` is on a label of `H`. -/
theorem run_labels {H K : Finset L} {w : List (UD L)} (h : (ud : Sig L).run H w = some K) :
    ∀ a ∈ w, actLabel a ∈ H := by
  induction w generalizing H with
  | nil => simp
  | cons a w ih =>
    simp only [Sig.run] at h
    split_ifs at h with hr
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · cases b <;> simpa [actLabel] using hr
    · exact Finset.sdiff_subset (ih h b hb)

/-- Every event of an answer at `H` is on a label of `H`. -/
theorem path_labels {P : FaultPolicy L} {Y : Fam L} {H : Finset L} (t : T ud P Y H) :
    ∀ a ∈ t.path, actLabel a ∈ H := by
  cases t with
  | normal _ τ _ => exact run_labels τ.2
  | refuse _ τ => exact run_labels τ.2
  | fault _ _ _ τ => exact run_labels τ.2
  | diverge _ τ => exact run_labels τ.2

/-- A prefix adds its events in front. -/
theorem path_after {P : FaultPolicy L} {Y : Fam L} {H K : Finset L} (τ : Path ud H K)
    (t : T ud P Y K) : (t.after τ).path = τ.1 ++ t.path := by
  cases t <;> rfl

/-- An answer at a footprint without `r` has no event on `r`. -/
theorem ownEvents_eq_nil {P : FaultPolicy L} {Y : Fam L} {r : L} {K : Finset L} (hK : r ∉ K)
    (t : T ud P Y K) : ownEvents r t = [] := by
  refine List.filter_eq_nil_iff.mpr fun a ha h => hK ?_
  have h' : actLabel a = r := by simpa [onR] using h
  exact h' ▸ path_labels t a ha

/-! ## Own prefixes on `r` -/

/-- The own word: `use r` `n` times, then `dispose r`. -/
def ownWord (r : L) (n : ℕ) : List (UD L) := List.replicate n (UD.use r) ++ [UD.dispose r]

theorem ownWord_onR (r : L) (n : ℕ) : ∀ a ∈ ownWord r n, onR r a = true := by
  intro a ha
  simp only [ownWord, List.mem_append, List.mem_replicate, List.mem_singleton] at ha
  rcases ha with ⟨_, rfl⟩ | rfl <;> simp [onR, actLabel]

omit [DecidableEq L] in
theorem ownWord_inj {r : L} {n m : ℕ} (h : ownWord r n = ownWord r m) : n = m := by
  have := congrArg List.length h
  simpa [ownWord] using this

theorem run_uses (r : L) (H : Finset L) (hr : r ∈ H) (n : ℕ) :
    (ud : Sig L).run H (List.replicate n (UD.use r)) = some H := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, Sig.run, Sig.drop, hr, ih]

theorem insert_sdiff_self {r : L} {K : Finset L} (hK : r ∉ K) : insert r K \ {r} = K := by
  ext l
  by_cases h : l = r
  · subst h
    simp [hK]
  · simp [h]

theorem run_ownWord {r : L} {K : Finset L} (hK : r ∉ K) (n : ℕ) :
    (ud : Sig L).run (insert r K) (ownWord r n) = some K := by
  rw [ownWord, Sig.run_append, run_uses r _ (Finset.mem_insert_self r K)]
  simp [Sig.run, Sig.drop, insert_sdiff_self hK]

/-- The own path `use r^n; dispose r` from `insert r K` to `K`. -/
def ownPath {r : L} {K : Finset L} (hK : r ∉ K) (n : ℕ) : Path ud (insert r K) K :=
  ⟨ownWord r n, run_ownWord hK n⟩

/-- An own prefix: run `use r` `n` times and `dispose r`, then the answer `x`. -/
def pre {P : FaultPolicy L} {r : L} {K : Finset L} (hK : r ∉ K) (n : ℕ) (x : Ans P K) :
    Ans P (insert r K) :=
  x.after (ownPath hK n)

theorem path_pre {P : FaultPolicy L} {r : L} {K : Finset L} (hK : r ∉ K) (n : ℕ) (x : Ans P K) :
    (pre hK n x).path = ownWord r n ++ x.path :=
  path_after _ x

/-- The own events of a prefixed answer are the own word. -/
theorem ownEvents_pre {P : FaultPolicy L} {r : L} {K : Finset L} (hK : r ∉ K) (n : ℕ)
    (x : Ans P K) : ownEvents r (pre hK n x) = ownWord r n := by
  have h1 : (ownWord r n).filter (onR r) = ownWord r n :=
    List.filter_eq_self.mpr (ownWord_onR r n)
  have h2 : x.path.filter (onR r) = [] := ownEvents_eq_nil hK x
  simp only [ownEvents, path_pre, List.filter_append, h1, h2, List.append_nil]

/-- An own-only path from `insert r K` to `K` is an own path. -/
theorem ownOnly_word {r : L} {K : Finset L} (hK : r ∉ K) :
    ∀ w : List (UD L), (∀ a ∈ w, onR r a = true) →
      (ud : Sig L).run (insert r K) w = some K → ∃ n, w = ownWord r n
  | [], _, h => by
    simp only [Sig.run, Option.some.injEq] at h
    exact absurd (Finset.insert_eq_self.mp h) hK
  | a :: w, hw, h => by
    have ha : actLabel a = r := by simpa [onR] using hw a List.mem_cons_self
    cases a with
    | use l =>
      simp only [actLabel] at ha
      subst ha
      have h' : (ud : Sig L).run (insert l K) w = some K := by
        simpa [Sig.run, Sig.drop] using h
      obtain ⟨n, hn⟩ := ownOnly_word hK w (fun b hb => hw b (List.mem_cons_of_mem _ hb)) h'
      exact ⟨n + 1, by simp [ownWord, hn, List.replicate_succ]⟩
    | dispose l =>
      simp only [actLabel] at ha
      subst ha
      have h' : (ud : Sig L).run K w = some K := by
        simpa [Sig.run, Sig.drop, insert_sdiff_self hK] using h
      cases w with
      | nil => exact ⟨0, rfl⟩
      | cons b w =>
        have hb : actLabel b = l := by
          simpa [onR] using hw b (List.mem_cons_of_mem _ List.mem_cons_self)
        exfalso
        have := run_labels h' b List.mem_cons_self
        exact hK (hb ▸ this)

/-! ## The five maps of C3 and a sixth -/

/-- The two ports of a suspension. -/
inductive Side
  | force
  | discard
  deriving DecidableEq

/-- The answer of the selected port. -/
def Side.select {α : Type} : Side → α → α → α
  | .force, f, _ => f
  | .discard, _, d => d

/-- The element is an absorbing refusal. -/
def refuses {P : FaultPolicy L} {Y : Fam L} {H : Finset L} : T ud P Y H → Bool
  | .refuse _ _ => true
  | _ => false

/-- J0, `close r; force t`: dispose `r`, then forward the force answer. -/
def j0 (P : FaultPolicy L) (r : L) : PortCmd P r := fun _ hK f _ => pre hK 0 f

/-- `dispose l` for each `l` of a list removes the list from the live set. -/
theorem run_disposeAll : ∀ (l : List L) (H : Finset L), (∀ x ∈ l, x ∈ H) → l.Nodup →
    (ud : Sig L).run H (l.map UD.dispose) = some (H \ l.toFinset)
  | [], H, _, _ => by simp [Sig.run]
  | x :: l, H, hs, hn => by
    have hx : x ∈ H := hs x List.mem_cons_self
    have hn' := List.nodup_cons.mp hn
    have hl : ∀ y ∈ l, y ∈ H \ {x} := fun y hy => by
      refine Finset.mem_sdiff.mpr ⟨hs y (List.mem_cons_of_mem _ hy), ?_⟩
      rintro h
      exact hn'.1 ((Finset.mem_singleton.mp h) ▸ hy)
    have hr : (ud : Sig L).req (UD.dispose x) ⊆ H := by simpa using hx
    have hd : (ud : Sig L).drop (UD.dispose x) = {x} := by simp [Sig.drop]
    simp only [List.map_cons, Sig.run, if_pos hr, hd]
    rw [run_disposeAll l (H \ {x}) hl hn'.2]
    congr 1
    ext y
    simp only [Finset.mem_sdiff, Finset.mem_singleton, List.toFinset_cons, Finset.mem_insert,
      List.mem_toFinset]
    tauto

/-- The fabricated path of J1: dispose `r`, then each captured label directly. -/
noncomputable def j1Path {r : L} {K : Finset L} (hK : r ∉ K) : Path ud (insert r K) ∅ :=
  ⟨UD.dispose r :: K.toList.map UD.dispose, by
    have hr : (ud : Sig L).req (UD.dispose r) ⊆ insert r K := by simp
    have hd : (ud : Sig L).drop (UD.dispose r) = {r} := by simp [Sig.drop]
    simp only [Sig.run, if_pos hr, hd, insert_sdiff_self hK]
    rw [run_disposeAll K.toList K (fun x hx => Finset.mem_toList.mp hx) K.nodup_toList]
    simp⟩

/-- J1: a normal answer that disposes `r` and every captured label. It enters no branch. -/
noncomputable def j1 (P : FaultPolicy L) (r : L) : PortCmd P r :=
  fun _ hK _ _ => T.normal ∅ (j1Path hK) (true, ⟨rfl⟩)

/-- J2: forward the force answer if the discard answer has the event `use k`, else forward the
discard answer. -/
def j2 (P : FaultPolicy L) (r k : L) : PortCmd P r :=
  fun _ hK f d => if UD.use k ∈ d.path then pre hK 0 f else pre hK 0 d

/-- J3: on a normal force answer dispose `r` first; on any other force answer use `r` first. -/
def j3 (P : FaultPolicy L) (r : L) : PortCmd P r :=
  fun _ hK f _ => if f.isNormal then pre hK 0 f else pre hK 1 f

/-- J4: force at a footprint of even size, discard at odd size. -/
def j4 (P : FaultPolicy L) (r : L) : PortCmd P r :=
  fun K hK f d => if K.card % 2 = 0 then pre hK 0 f else pre hK 0 d

/-- J5: forward the force answer if the discard answer refuses, else forward the discard answer.
It reads both branches at every footprint. -/
def j5 (P : FaultPolicy L) (r : L) : PortCmd P r :=
  fun _ hK f d => if refuses d then pre hK 0 f else pre hK 0 d

/-- Every port command is accounted: each answer partitions its footprint into held, stranded,
transferred and consumed labels. So accounting excludes none of `j0` to `j5`. -/
theorem port_accounted {P : FaultPolicy L} {r : L} (c : PortCmd P r) (K : Finset L)
    (hK : r ∉ K) (f d : Ans P K) :
    Partition4 (insert r K) (c K hK f d).held (c K hK f d).stranded
      ((ud : Sig L).transferredOf (c K hK f d).path) ((ud : Sig L).consumedOf (c K hK f d).path) :=
  (c K hK f d).accounting

/-! ## The four laws -/

section Laws

variable {P : FaultPolicy L} {r : L}

/-- At `K` the answer reads the force branch. -/
def ReadsForce (c : PortCmd P r) (K : Finset L) (hK : r ∉ K) : Prop :=
  ∃ f f' d, c K hK f d ≠ c K hK f' d

/-- At `K` the answer reads the discard branch. -/
def ReadsDiscard (c : PortCmd P r) (K : Finset L) (hK : r ∉ K) : Prop :=
  ∃ f d d', c K hK f d ≠ c K hK f d'

/-- Sealed events: the own events of the command lie on `r`. The rest of the answer, with every
event on a captured label and the exit, is one branch answer, unchanged. -/
def Sealed (c : PortCmd P r) : Prop :=
  ∀ K (hK : r ∉ K) (f d : Ans P K), ∃ τ : Path ud (insert r K) K,
    (∀ a ∈ τ.1, onR r a = true) ∧ (c K hK f d = f.after τ ∨ c K hK f d = d.after τ)

/-- At most one accepted entry: at each footprint the answer reads at most one branch. A
rejected request gives no branch information, so the rule bounds accepted entries, not
requests. Zero entries are permitted. -/
def OneEntry (c : PortCmd P r) : Prop :=
  ∀ K (hK : r ∉ K), ¬ (ReadsForce c K hK ∧ ReadsDiscard c K hK)

/-- Causality: the own events on `r` depend on no branch answer and on no footprint. So no own
event depends on a later exit mode. -/
def Causal (c : PortCmd P r) : Prop :=
  ∀ K (hK : r ∉ K) (f d : Ans P K) K' (hK' : r ∉ K') (f' d' : Ans P K'),
    ownEvents r (c K hK f d) = ownEvents r (c K' hK' f' d')

/-- Uniform choice: the branches that the answer reads do not depend on the footprint. -/
def UniformChoice (c : PortCmd P r) : Prop :=
  ∀ K (hK : r ∉ K) K' (hK' : r ∉ K'),
    (ReadsForce c K hK ↔ ReadsForce c K' hK') ∧ (ReadsDiscard c K hK ↔ ReadsDiscard c K' hK')

/-- The four laws. -/
structure Laws (c : PortCmd P r) : Prop where
  sealed : Sealed c
  oneEntry : OneEntry c
  causal : Causal c
  uniform : UniformChoice c

/-- The audit's law L3 at `K`: the answer is one own prefix and one fixed port. -/
def TailAt (c : PortCmd P r) (K : Finset L) (hK : r ∉ K) : Prop :=
  ∃ n s, ∀ f d, c K hK f d = pre hK n (Side.select s f d)

/-- The audit's law L3: a tail after a fixed prefix at every footprint. -/
def Tail (c : PortCmd P r) : Prop := ∀ K (hK : r ∉ K), TailAt c K hK

/-- The refusal with no event. -/
abbrev z0 (K : Finset L) : Ans P K := T.refuse K (Path.nil K)

/-- The divergence with no event. -/
abbrev z1 (K : Finset L) : Ans P K := T.diverge K (Path.nil K)

theorem pre_z_ne {K : Finset L} (hK : r ∉ K) (n m : ℕ) :
    pre hK n (z0 (P := P) K) ≠ pre hK m (z1 K) := by
  simp [pre, T.after]

theorem pre_uses {K K' : Finset L} {hK : r ∉ K} {hK' : r ∉ K'} {n m : ℕ} {x : Ans P K}
    {y : Ans P K'} (h : ownEvents r (pre hK n x) = ownEvents r (pre hK' m y)) : n = m := by
  rw [ownEvents_pre, ownEvents_pre] at h
  exact ownWord_inj h

/-- With one own prefix and one port, the answer reads exactly the selected branch. -/
theorem reads_of_tail {c : PortCmd P r} {K : Finset L} {hK : r ∉ K} {n : ℕ} {s : Side}
    (h : ∀ f d, c K hK f d = pre hK n (Side.select s f d)) :
    (ReadsForce c K hK ↔ s = .force) ∧ (ReadsDiscard c K hK ↔ s = .discard) := by
  cases s with
  | force =>
    refine ⟨⟨fun _ => rfl, fun _ => ⟨z0 K, z1 K, z0 K, ?_⟩⟩,
      ⟨?_, fun h' => nomatch h'⟩⟩
    · rw [h, h]
      exact pre_z_ne hK n n
    · rintro ⟨f, d, d', hne⟩
      rw [h, h] at hne
      exact (hne rfl).elim
  | discard =>
    refine ⟨⟨?_, fun h' => nomatch h'⟩,
      ⟨fun _ => rfl, fun _ => ⟨z0 K, z0 K, z1 K, ?_⟩⟩⟩
    · rintro ⟨f, f', d, hne⟩
      rw [h, h] at hne
      exact (hne rfl).elim
    · rw [h, h]
      exact pre_z_ne hK n n

/-- A tail at `K` meets the sealed law at `K`. -/
theorem sealed_of_tail {c : PortCmd P r} {K : Finset L} {hK : r ∉ K} {n : ℕ} {s : Side}
    (h : ∀ f d, c K hK f d = pre hK n (Side.select s f d)) (f d : Ans P K) :
    ∃ τ : Path ud (insert r K) K,
      (∀ a ∈ τ.1, onR r a = true) ∧
        (c K hK f d = f.after τ ∨ c K hK f d = d.after τ) := by
  refine ⟨ownPath hK n, ownWord_onR r n, ?_⟩
  rw [h]
  cases s
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A tail meets the sealed law and the entry law. -/
theorem tail_sealed_oneEntry {c : PortCmd P r} (h : Tail c) : Sealed c ∧ OneEntry c := by
  refine ⟨fun K hK f d => ?_, fun K hK => ?_⟩
  · obtain ⟨n, s, hs⟩ := h K hK
    exact sealed_of_tail hs f d
  · obtain ⟨n, s, hs⟩ := h K hK
    rintro ⟨hf, hd⟩
    have hr := reads_of_tail hs
    rw [hr.1.mp hf] at hr
    exact absurd (hr.2.mp hd) (by simp)

/-- Sealed answers are own prefixes of one branch. -/
theorem sealed_shape {c : PortCmd P r} (h : Sealed c) (K : Finset L) (hK : r ∉ K)
    (f d : Ans P K) : ∃ n, c K hK f d = pre hK n f ∨ c K hK f d = pre hK n d := by
  obtain ⟨τ, hτ, hc⟩ := h K hK f d
  obtain ⟨n, hn⟩ := ownOnly_word hK τ.1 hτ τ.2
  have he : τ = ownPath hK n := Subtype.ext hn
  subst he
  exact ⟨n, hc⟩

/-- Sealed and causal answers share one own prefix. -/
theorem sealed_causal_shape {c : PortCmd P r} (hs : Sealed c) (hc : Causal c) :
    ∃ n, ∀ K (hK : r ∉ K) (f d : Ans P K),
      c K hK f d = pre hK n f ∨ c K hK f d = pre hK n d := by
  have h0 : r ∉ (∅ : Finset L) := Finset.notMem_empty r
  obtain ⟨n, hn⟩ := sealed_shape hs ∅ h0 (z0 ∅) (z0 ∅)
  refine ⟨n, fun K hK f d => ?_⟩
  obtain ⟨m, hm⟩ := sealed_shape hs K hK f d
  have he := hc K hK f d ∅ h0 (z0 ∅) (z0 ∅)
  have hnm : m = n := by
    rcases hm with hm | hm <;> rcases hn with hn | hn <;> rw [hm, hn] at he <;> exact pre_uses he
  subst hnm
  exact hm

/-- With one own prefix and at most one read branch, the answer at `K` is a tail. -/
theorem tail_of_entry {c : PortCmd P r} {n : ℕ} {K : Finset L} {hK : r ∉ K}
    (hsh : ∀ f d, c K hK f d = pre hK n f ∨ c K hK f d = pre hK n d)
    (he : ¬ (ReadsForce c K hK ∧ ReadsDiscard c K hK)) :
    (∀ f d, c K hK f d = pre hK n (Side.select .force f d)) ∨
      (∀ f d, c K hK f d = pre hK n (Side.select .discard f d)) := by
  rcases not_and_or.mp he with hf | hd
  · right
    intro f d
    have hf' : ∀ f f' d, c K hK f d = c K hK f' d := fun f f' d => by
      by_contra hne
      exact hf ⟨f, f', d, hne⟩
    rcases hsh f d with h | h
    · rcases hsh (z0 K) d with h0 | h0
      · rcases hsh (z1 K) d with h1 | h1
        · exfalso
          rw [hf' (z0 K) (z1 K) d] at h0
          exact pre_z_ne hK n n (h0.symm.trans h1)
        · rw [hf' f (z1 K) d]
          exact h1
      · rw [hf' f (z0 K) d]
        exact h0
    · exact h
  · left
    intro f d
    have hd' : ∀ f d d', c K hK f d = c K hK f d' := fun f d d' => by
      by_contra hne
      exact hd ⟨f, d, d', hne⟩
    rcases hsh f d with h | h
    · exact h
    · rcases hsh f (z0 K) with h0 | h0
      · rw [hd' f d (z0 K)]
        exact h0
      · rcases hsh f (z1 K) with h1 | h1
        · rw [hd' f d (z1 K)]
          exact h1
        · exfalso
          rw [hd' f (z0 K) (z1 K)] at h0
          exact pre_z_ne hK n n (h0.symm.trans h1)

/-- The four laws give one own prefix and one port at every footprint. -/
theorem laws_tail {c : PortCmd P r} (h : Laws c) :
    ∃ n s, ∀ K (hK : r ∉ K) (f d : Ans P K), c K hK f d = pre hK n (Side.select s f d) := by
  obtain ⟨n, hn⟩ := sealed_causal_shape h.sealed h.causal
  have h0 : r ∉ (∅ : Finset L) := Finset.notMem_empty r
  by_cases hF : ReadsForce c ∅ h0
  · refine ⟨n, .force, fun K hK => ?_⟩
    rcases tail_of_entry (hn K hK) (h.oneEntry K hK) with hA | hB
    · exact hA
    · exfalso
      have := (reads_of_tail hB).1
      exact absurd (this.mp ((h.uniform K hK ∅ h0).1.mpr hF)) (by simp)
  · refine ⟨n, .discard, fun K hK => ?_⟩
    rcases tail_of_entry (hn K hK) (h.oneEntry K hK) with hA | hB
    · exfalso
      exact hF ((h.uniform K hK ∅ h0).1.mp ((reads_of_tail hA).1.mpr rfl))
    · exact hB

/-- One own prefix and one port at every footprint meet the four laws. -/
theorem tail_laws {c : PortCmd P r} {n : ℕ} {s : Side}
    (h : ∀ K (hK : r ∉ K) (f d : Ans P K), c K hK f d = pre hK n (Side.select s f d)) :
    Laws c := by
  have ht : Tail c := fun K hK => ⟨n, s, h K hK⟩
  refine ⟨(tail_sealed_oneEntry ht).1, (tail_sealed_oneEntry ht).2, ?_, ?_⟩
  · intro K hK f d K' hK' f' d'
    rw [h, h, ownEvents_pre, ownEvents_pre]
  · intro K hK K' hK'
    have h1 := reads_of_tail (h K hK)
    have h2 := reads_of_tail (h K' hK')
    exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

end Laws

/-! ## One-port programs -/

/-- The normal form of a program with one tail-only suspension: `use r` some times, then
`close s`, which disposes `r` and enters port `s`. -/
inductive OnePort
  | use (p : OnePort)
  | close (s : Side)

namespace OnePort

/-- The number of `use r` steps. -/
def uses : OnePort → ℕ
  | use p => p.uses + 1
  | close _ => 0

/-- The port that the program enters. -/
def side : OnePort → Side
  | use p => p.side
  | close s => s

/-- The program with `n` uses and port `s`. -/
def nf : ℕ → Side → OnePort
  | 0, s => close s
  | n + 1, s => use (nf n s)

theorem uses_nf (n : ℕ) (s : Side) : (nf n s).uses = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [nf, uses, ih]

theorem side_nf (n : ℕ) (s : Side) : (nf n s).side = s := by
  induction n with
  | zero => rfl
  | succ n ih => simp [nf, side, ih]

/-- The one-step path `use r` at `insert r K`. -/
def usePath (r : L) (K : Finset L) : Path ud (insert r K) (insert r K) :=
  ⟨[UD.use r], by simp [Sig.run, Sig.drop]⟩

/-- The denotation of a one-port program. -/
def den (P : FaultPolicy L) (r : L) : OnePort → PortCmd P r
  | use p => fun K hK f d => (den P r p K hK f d).after (usePath r K)
  | close s => fun _ hK f d => pre hK 0 (Side.select s f d)

/-- The denotation is the own prefix of the selected port. -/
theorem den_eq (P : FaultPolicy L) (r : L) (p : OnePort) (K : Finset L) (hK : r ∉ K)
    (f d : Ans P K) : den P r p K hK f d = pre hK p.uses (Side.select p.side f d) := by
  induction p with
  | close s => rfl
  | use p ih =>
    simp only [den, uses, side, ih, pre, T.after_after]
    rfl

end OnePort

/-- one-port theorem: a map is the denotation of a one-port program if and only if it
satisfies the four laws. -/
theorem onePort_iff_laws {P : FaultPolicy L} {r : L} (c : PortCmd P r) :
    (∃ p : OnePort, p.den P r = c) ↔ Laws c := by
  constructor
  · rintro ⟨p, rfl⟩
    exact tail_laws (OnePort.den_eq P r p)
  · intro h
    obtain ⟨n, s, hc⟩ := laws_tail h
    refine ⟨OnePort.nf n s, ?_⟩
    funext K hK f d
    rw [OnePort.den_eq, OnePort.uses_nf, OnePort.side_nf, hc]

/-! ## The law table -/

section Table

variable {P : FaultPolicy L} {r : L}

theorem j0_tail : ∀ K (hK : r ∉ K) (f d : Ans P K),
    j0 P r K hK f d = pre hK 0 (Side.select .force f d) := fun _ _ _ _ => rfl

/-- J0 meets the four laws. -/
theorem j0_laws : Laws (j0 P r) := tail_laws j0_tail

/-- J0 is the denotation of `close force`. -/
theorem j0_onePort : (OnePort.close .force).den P r = j0 P r := rfl

omit [DecidableEq L] in
theorem not_mem_singleton {r k : L} (hk : k ≠ r) : r ∉ ({k} : Finset L) :=
  fun h => hk (Finset.mem_singleton.mp h).symm

/-- J1 breaks the sealed law: from divergent branches it gives a normal answer. -/
theorem j1_not_sealed : ¬ Sealed (j1 P r) := by
  intro h
  have h0 : r ∉ (∅ : Finset L) := Finset.notMem_empty r
  obtain ⟨τ, _, hc⟩ := h ∅ h0 (z1 ∅) (z1 ∅)
  rcases hc with hc | hc <;> simp [j1, T.after] at hc

/-- J1 fabricates events on the captured label `k`. -/
theorem j1_captured {r k : L} (hk : k ≠ r) (f d : Ans P {k}) :
    UD.dispose k ∈ (j1 P r {k} (not_mem_singleton hk) f d).path := by
  simp [j1, j1Path, T.path]

theorem j1_reads_none {K : Finset L} {hK : r ∉ K} :
    ¬ ReadsForce (j1 P r) K hK ∧ ¬ ReadsDiscard (j1 P r) K hK :=
  ⟨fun ⟨_, _, _, h⟩ => h rfl, fun ⟨_, _, _, h⟩ => h rfl⟩

theorem j1_oneEntry : OneEntry (j1 P r) := fun _ _ h => j1_reads_none.1 h.1

theorem ownEvents_j1 {K : Finset L} (hK : r ∉ K) (f d : Ans P K) :
    ownEvents r (j1 P r K hK f d) = [UD.dispose r] := by
  have h : (K.toList.map UD.dispose).filter (onR r) = [] := by
    refine List.filter_eq_nil_iff.mpr fun a ha h => hK ?_
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp ha
    have hl' : l = r := by simpa [onR, actLabel] using h
    exact hl' ▸ Finset.mem_toList.mp hl
  simp only [ownEvents, j1, T.path, j1Path]
  rw [List.filter_cons_of_pos (by simp [onR, actLabel]), h]

theorem j1_causal : Causal (j1 P r) := by
  intro K hK f d K' hK' f' d'
  rw [ownEvents_j1, ownEvents_j1]

theorem j1_uniform : UniformChoice (j1 P r) := fun _ _ _ _ =>
  ⟨iff_of_false j1_reads_none.1 j1_reads_none.1, iff_of_false j1_reads_none.2 j1_reads_none.2⟩

/-- A discard answer at a footprint without `k` has no event `use k`. -/
theorem use_notMem {k : L} {K : Finset L} (hk : k ∉ K) (d : Ans P K) : UD.use k ∉ d.path :=
  fun h => hk (path_labels d _ h)

theorem j2_shape {k : L} (K : Finset L) (hK : r ∉ K) (f d : Ans P K) :
    j2 P r k K hK f d = pre hK 0 f ∨ j2 P r k K hK f d = pre hK 0 d := by
  unfold j2
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem j2_sealed {k : L} : Sealed (j2 P r k) := fun K hK f d =>
  ⟨ownPath hK 0, ownWord_onR r 0, j2_shape K hK f d⟩

theorem j2_causal {k : L} : Causal (j2 P r k) := by
  intro K hK f d K' hK' f' d'
  rcases j2_shape (k := k) K hK f d with h | h <;>
    rcases j2_shape (k := k) K' hK' f' d' with h' | h' <;>
    rw [h, h', ownEvents_pre, ownEvents_pre]

/-- The discard answer at `{k}` with the event `use k`. -/
def dUse (k : L) : Ans P {k} := T.refuse {k} ⟨[UD.use k], by simp [Sig.run, Sig.drop]⟩

theorem j2_reads {r k : L} (hk : k ≠ r) :
    ReadsForce (j2 P r k) {k} (not_mem_singleton hk) ∧
      ReadsDiscard (j2 P r k) {k} (not_mem_singleton hk) := by
  have hu : UD.use k ∈ (dUse (P := P) k).path := by simp [dUse, T.path]
  have hn : UD.use k ∉ (z1 (P := P) {k}).path := by simp [T.path, Path.nil]
  refine ⟨⟨z0 {k}, z1 {k}, dUse k, ?_⟩, ⟨z0 {k}, dUse k, z1 {k}, ?_⟩⟩
  · simp only [j2, if_pos hu]
    exact pre_z_ne _ 0 0
  · simp only [j2, if_pos hu, if_neg hn]
    exact pre_z_ne _ 0 0

/-- J2 breaks the entry law: at `{k}` its answer reads both branches. -/
theorem j2_not_oneEntry {r k : L} (hk : k ≠ r) : ¬ OneEntry (j2 P r k) :=
  fun h => h {k} (not_mem_singleton hk) (j2_reads hk)

theorem j2_empty_tail {k : L} (hK : r ∉ (∅ : Finset L)) (f d : Ans P ∅) :
    j2 P r k ∅ hK f d = pre hK 0 (Side.select .discard f d) := by
  simp only [j2, if_neg (use_notMem (Finset.notMem_empty k) d)]
  rfl

/-- J2 breaks uniform choice: it reads only discard at `∅` and also force at `{k}`. -/
theorem j2_not_uniform {r k : L} (hk : k ≠ r) : ¬ UniformChoice (j2 P r k) := by
  intro h
  have h0 : r ∉ (∅ : Finset L) := Finset.notMem_empty r
  have hF := (h {k} (not_mem_singleton hk) ∅ h0).1.mp (j2_reads hk).1
  exact absurd ((reads_of_tail (j2_empty_tail h0)).1.mp hF) (by simp)

theorem j3_shape (K : Finset L) (hK : r ∉ K) (f d : Ans P K) :
    j3 P r K hK f d = pre hK 0 f ∨ j3 P r K hK f d = pre hK 1 f := by
  unfold j3
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem j3_sealed : Sealed (j3 P r) := fun K hK f d => by
  rcases j3_shape K hK f d with h | h
  · exact ⟨ownPath hK 0, ownWord_onR r 0, Or.inl h⟩
  · exact ⟨ownPath hK 1, ownWord_onR r 1, Or.inl h⟩

theorem j3_reads {K : Finset L} (hK : r ∉ K) :
    ReadsForce (j3 P r) K hK ∧ ¬ ReadsDiscard (j3 P r) K hK := by
  refine ⟨⟨z0 K, z1 K, z0 K, ?_⟩, fun ⟨_, _, _, h⟩ => h rfl⟩
  simp only [j3, T.isNormal, Bool.false_eq_true, if_false]
  exact pre_z_ne hK 1 1

theorem j3_oneEntry : OneEntry (j3 P r) := fun _ hK h => (j3_reads hK).2 h.2

theorem j3_uniform : UniformChoice (j3 P r) := fun _ hK _ hK' =>
  ⟨iff_of_true (j3_reads hK).1 (j3_reads hK').1, iff_of_false (j3_reads hK).2 (j3_reads hK').2⟩

/-- The normal answer at `∅` with no event. -/
abbrev nEmpty : Ans P ∅ := T.normal ∅ (Path.nil ∅) (false, ⟨rfl⟩)

/-- J3 breaks causality: its first own event depends on the later exit mode of force. -/
theorem j3_not_causal : ¬ Causal (j3 P r) := by
  intro h
  have h0 : r ∉ (∅ : Finset L) := Finset.notMem_empty r
  have he := h ∅ h0 nEmpty nEmpty ∅ h0 (z0 ∅) (z0 ∅)
  simp only [j3, T.isNormal, if_true, Bool.false_eq_true, if_false] at he
  exact absurd (pre_uses he) (by simp)

theorem j4_tail : Tail (j4 P r) := by
  intro K hK
  by_cases he : K.card % 2 = 0
  · exact ⟨0, .force, fun f d => by simp only [j4, if_pos he]; rfl⟩
  · exact ⟨0, .discard, fun f d => by simp only [j4, if_neg he]; rfl⟩

/-- J4 meets the audit's uniform prefix law: its own prefix is `dispose r` at every footprint. -/
theorem j4_prefix : ∀ K (hK : r ∉ K), ∃ s, ∀ f d,
    j4 P r K hK f d = pre hK 0 (Side.select s f d) := by
  intro K hK
  by_cases he : K.card % 2 = 0
  · exact ⟨.force, fun f d => by simp only [j4, if_pos he]; rfl⟩
  · exact ⟨.discard, fun f d => by simp only [j4, if_neg he]; rfl⟩

theorem j4_sealed : Sealed (j4 P r) := (tail_sealed_oneEntry j4_tail).1

theorem j4_oneEntry : OneEntry (j4 P r) := (tail_sealed_oneEntry j4_tail).2

theorem j4_causal : Causal (j4 P r) := by
  intro K hK f d K' hK' f' d'
  obtain ⟨s, hs⟩ := j4_prefix (P := P) K hK
  obtain ⟨s', hs'⟩ := j4_prefix (P := P) K' hK'
  rw [hs, hs', ownEvents_pre, ownEvents_pre]

/-- J4 breaks uniform choice: it reads force at `∅` and discard at `{k}`. -/
theorem j4_not_uniform {r k : L} (hk : k ≠ r) : ¬ UniformChoice (j4 P r) := by
  intro h
  have h0 : r ∉ (∅ : Finset L) := Finset.notMem_empty r
  have hE : ∀ f d, j4 P r ∅ h0 f d = pre h0 0 (Side.select .force f d) := fun f d => by
    simp only [j4, Finset.card_empty, Nat.zero_mod, if_true]
    rfl
  have hk' := not_mem_singleton hk
  have hS : ∀ f d, j4 P r {k} hk' f d = pre hk' 0 (Side.select .discard f d) := fun f d => by
    simp only [j4, Finset.card_singleton, Nat.one_mod, one_ne_zero, if_false]
    rfl
  have := (h ∅ h0 {k} hk').1.mp ((reads_of_tail hE).1.mpr rfl)
  exact absurd ((reads_of_tail hS).1.mp this) (by simp)

theorem j5_shape (K : Finset L) (hK : r ∉ K) (f d : Ans P K) :
    j5 P r K hK f d = pre hK 0 f ∨ j5 P r K hK f d = pre hK 0 d := by
  unfold j5
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem j5_sealed : Sealed (j5 P r) := fun K hK f d =>
  ⟨ownPath hK 0, ownWord_onR r 0, j5_shape K hK f d⟩

theorem j5_causal : Causal (j5 P r) := by
  intro K hK f d K' hK' f' d'
  rcases j5_shape K hK f d with h | h <;> rcases j5_shape K' hK' f' d' with h' | h' <;>
    rw [h, h', ownEvents_pre, ownEvents_pre]

theorem j5_reads {K : Finset L} (hK : r ∉ K) :
    ReadsForce (j5 P r) K hK ∧ ReadsDiscard (j5 P r) K hK := by
  refine ⟨⟨z0 K, z1 K, z0 K, ?_⟩, ⟨z0 K, z0 K, z1 K, ?_⟩⟩
  · simp only [j5, refuses, if_true]
    exact pre_z_ne hK 0 0
  · simp only [j5, refuses, if_true, Bool.false_eq_true, if_false]
    exact pre_z_ne hK 0 0

/-- J5 breaks the entry law at every footprint. -/
theorem j5_not_oneEntry : ¬ OneEntry (j5 P r) := fun h =>
  h ∅ (Finset.notMem_empty r) (j5_reads _)

theorem j5_uniform : UniformChoice (j5 P r) := fun _ hK _ hK' =>
  ⟨iff_of_true (j5_reads hK).1 (j5_reads hK').1, iff_of_true (j5_reads hK).2 (j5_reads hK').2⟩

/-- The law table with the independence witness J5. J1, J3, J4 and J5 each break
exactly one law, so the four laws are independent. J2 breaks the entry law and uniform
choice. -/
theorem law_table {r k : L} (hk : k ≠ r) :
    Laws (j0 P r) ∧
      (¬ Sealed (j1 P r) ∧ OneEntry (j1 P r) ∧ Causal (j1 P r) ∧ UniformChoice (j1 P r)) ∧
      (Sealed (j2 P r k) ∧ ¬ OneEntry (j2 P r k) ∧ Causal (j2 P r k) ∧
        ¬ UniformChoice (j2 P r k)) ∧
      (Sealed (j3 P r) ∧ OneEntry (j3 P r) ∧ ¬ Causal (j3 P r) ∧ UniformChoice (j3 P r)) ∧
      (Sealed (j4 P r) ∧ OneEntry (j4 P r) ∧ Causal (j4 P r) ∧ ¬ UniformChoice (j4 P r)) ∧
      (Sealed (j5 P r) ∧ ¬ OneEntry (j5 P r) ∧ Causal (j5 P r) ∧ UniformChoice (j5 P r)) :=
  ⟨j0_laws, ⟨j1_not_sealed, j1_oneEntry, j1_causal, j1_uniform⟩,
    ⟨j2_sealed, j2_not_oneEntry hk, j2_causal, j2_not_uniform hk⟩,
    ⟨j3_sealed, j3_oneEntry, j3_not_causal, j3_uniform⟩,
    ⟨j4_sealed, j4_oneEntry, j4_causal, j4_not_uniform hk⟩,
    ⟨j5_sealed, j5_not_oneEntry, j5_causal, j5_uniform⟩⟩

/-- The four laws are independent: for each law a map breaks it and meets the other three. -/
theorem laws_independent {r k : L} (hk : k ≠ r) :
    (∃ c : PortCmd P r, ¬ Sealed c ∧ OneEntry c ∧ Causal c ∧ UniformChoice c) ∧
      (∃ c : PortCmd P r, Sealed c ∧ ¬ OneEntry c ∧ Causal c ∧ UniformChoice c) ∧
      (∃ c : PortCmd P r, Sealed c ∧ OneEntry c ∧ ¬ Causal c ∧ UniformChoice c) ∧
      (∃ c : PortCmd P r, Sealed c ∧ OneEntry c ∧ Causal c ∧ ¬ UniformChoice c) :=
  ⟨⟨_, (law_table hk).2.1⟩, ⟨_, (law_table hk).2.2.2.2.2⟩,
    ⟨_, (law_table hk).2.2.2.1⟩,
    ⟨_, (law_table hk).2.2.2.2.1⟩⟩

/-- The audit's L3 column: J1, J2 and J3 are not tails; J4 is. -/
theorem tail_column {r k : L} (hk : k ≠ r) :
    ¬ Tail (j1 P r) ∧ ¬ Tail (j2 P r k) ∧ ¬ Tail (j3 P r) ∧ Tail (j4 P r) := by
  refine ⟨fun h => j1_not_sealed (tail_sealed_oneEntry h).1,
    fun h => j2_not_oneEntry hk (tail_sealed_oneEntry h).2, fun h => ?_, j4_tail⟩
  have h0 : r ∉ (∅ : Finset L) := Finset.notMem_empty r
  obtain ⟨n, s, hs⟩ := h ∅ h0
  cases s with
  | force =>
    have e1 := congrArg (ownEvents r) (hs nEmpty nEmpty)
    have e2 := congrArg (ownEvents r) (hs (z0 ∅) (z0 ∅))
    simp only [j3, T.isNormal, if_true, Bool.false_eq_true, if_false, Side.select] at e1 e2
    exact absurd ((pre_uses e1).trans (pre_uses e2).symm) (by simp)
  | discard => exact absurd ((reads_of_tail hs).1.mp (j3_reads h0).1) (by simp)

/-- No map of J1 to J4 is the denotation of a one-port program. -/
theorem junk_not_onePort {r k : L} (hk : k ≠ r) :
    (¬ ∃ p : OnePort, p.den P r = j1 P r) ∧ (¬ ∃ p : OnePort, p.den P r = j2 P r k) ∧
      (¬ ∃ p : OnePort, p.den P r = j3 P r) ∧ (¬ ∃ p : OnePort, p.den P r = j4 P r) := by
  simp only [onePort_iff_laws]
  exact ⟨fun h => j1_not_sealed h.sealed, fun h => j2_not_oneEntry hk h.oneEntry,
    fun h => j3_not_causal h.causal, fun h => j4_not_uniform hk h.uniform⟩

end Table

/-! ## The value-map obstruction -/

section Obstruction

variable {P : FaultPolicy L} {r : L}

/-- A grade-preserving value map on the suspension carrier at one world. -/
abbrev ValMap (P : FaultPolicy L) : Type :=
  ∀ K : Finset L, Ans P K × Ans P K → Ans P K × Ans P K

/-- Precomposition of a command with a value map on its suspension argument. -/
def precomp (c : PortCmd P r) (h : ValMap P) : PortCmd P r :=
  fun K hK f d => c K hK (h K (f, d)).1 (h K (f, d)).2

/-- The report's `h`: keep the suspension if its discard answer has `use k`, else copy the
discard answer into both ports. -/
def hSwap (P : FaultPolicy L) (k : L) : ValMap P :=
  fun _ p => if UD.use k ∈ p.2.path then p else (p.2, p.2)

/-- `h` obstruction: J0 after `hSwap` is J2. -/
theorem j0_comp_h_eq_j2 (k : L) : precomp (j0 P r) (hSwap P k) = j2 P r k := by
  funext K hK f d
  simp only [precomp, hSwap, j0, j2]
  split_ifs <;> rfl

/-- No class of commands that is closed under precomposition with value maps contains J0 and
excludes J2. -/
theorem no_closed_class (k : L) (C : PortCmd P r → Prop)
    (hC : ∀ c h, C c → C (precomp c h)) (h0 : C (j0 P r)) : C (j2 P r k) :=
  j0_comp_h_eq_j2 (P := P) (r := r) k ▸ hC _ _ h0

/-- The lawful maps are not closed under precomposition with value maps. So the laws cannot be
equations over all commands. -/
theorem laws_not_closed {k : L} (hk : k ≠ r) :
    ¬ ∀ (c : PortCmd P r) (h : ValMap P), Laws c → Laws (precomp c h) :=
  fun hC => j2_not_oneEntry hk (no_closed_class k Laws hC j0_laws).oneEntry

/-- The one-port denotations are not closed under precomposition with value maps. -/
theorem onePort_not_closed {k : L} (hk : k ≠ r) :
    ¬ ∀ (p : OnePort) (h : ValMap P), ∃ q : OnePort, q.den P r = precomp (p.den P r) h := by
  intro hC
  refine laws_not_closed (P := P) hk fun c h hc => ?_
  obtain ⟨p, rfl⟩ := (onePort_iff_laws c).mpr hc
  exact (onePort_iff_laws _).mp (hC p h)

end Obstruction

/-! ## J4 is equivariant -/

section Equivariance

variable {P : FaultPolicy L} {r : L}

/-- Relabel an action along a permutation. -/
def renameAct (σ : Equiv.Perm L) : UD L → UD L
  | .use l => .use (σ l)
  | .dispose l => .dispose (σ l)

theorem run_rename (σ : Equiv.Perm L) : ∀ (H : Finset L) (w : List (UD L)),
    (ud : Sig L).run (H.map σ.toEmbedding) (w.map (renameAct σ)) =
      ((ud : Sig L).run H w).map (Finset.map σ.toEmbedding)
  | H, [] => rfl
  | H, a :: w => by
    have hq : (ud : Sig L).req (renameAct σ a) = ((ud : Sig L).req a).map σ.toEmbedding := by
      cases a <;> simp [renameAct]
    have hd : (ud : Sig L).drop (renameAct σ a) = ((ud : Sig L).drop a).map σ.toEmbedding := by
      cases a <;> simp [renameAct, Sig.drop]
    have hs : (ud : Sig L).req (renameAct σ a) ⊆ H.map σ.toEmbedding ↔
        (ud : Sig L).req a ⊆ H := by
      rw [hq]
      exact Finset.map_subset_map
    simp only [List.map_cons, Sig.run]
    by_cases hr : (ud : Sig L).req a ⊆ H
    · rw [if_pos (hs.mpr hr), if_pos hr, hd, ← Finset.map_sdiff, run_rename]
    · rw [if_neg (mt hs.mp hr), if_neg hr]
      rfl

/-- Relabel a path along a permutation. -/
def renamePath (σ : Equiv.Perm L) {H K : Finset L} (τ : Path ud H K) :
    Path ud (H.map σ.toEmbedding) (K.map σ.toEmbedding) :=
  ⟨τ.1.map (renameAct σ), by rw [run_rename, τ.2]; rfl⟩

/-- Relabel an answer along a permutation. The policy must admit relabeled stranded sets. -/
def rename (σ : Equiv.Perm L)
    (hP : ∀ K X, P.admits K X → P.admits (K.map σ.toEmbedding) (X.map σ.toEmbedding))
    {H : Finset L} : Ans P H → Ans P (H.map σ.toEmbedding)
  | .normal J τ y => .normal (J.map σ.toEmbedding) (renamePath σ τ)
      (y.1, ⟨Finset.map_eq_empty.mpr y.2.down⟩)
  | .refuse J τ => .refuse (J.map σ.toEmbedding) (renamePath σ τ)
  | .fault J X h τ => .fault (J.map σ.toEmbedding) (X.map σ.toEmbedding) (hP J X h)
      (renamePath σ τ)
  | .diverge J τ => .diverge (J.map σ.toEmbedding) (renamePath σ τ)

theorem path_rename (σ : Equiv.Perm L)
    (hP : ∀ K X, P.admits K X → P.admits (K.map σ.toEmbedding) (X.map σ.toEmbedding))
    {H : Finset L} (t : Ans P H) : (rename σ hP t).path = t.path.map (renameAct σ) := by
  cases t <;> rfl

/-- J4 is equivariant on paths: relabeling the branches along a permutation that fixes `r`
relabels the answer path. So equivariance does not give uniform choice (`j4_not_uniform`). -/
theorem j4_equivariant (σ : Equiv.Perm L) (hσ : σ r = r)
    (hP : ∀ K X, P.admits K X → P.admits (K.map σ.toEmbedding) (X.map σ.toEmbedding))
    (K : Finset L) (hK : r ∉ K) (hK' : r ∉ K.map σ.toEmbedding) (f d : Ans P K) :
    (j4 P r (K.map σ.toEmbedding) hK' (rename σ hP f) (rename σ hP d)).path =
      (j4 P r K hK f d).path.map (renameAct σ) := by
  simp only [j4, Finset.card_map]
  split_ifs <;> simp [path_pre, path_rename, ownWord, renameAct, hσ]

end Equivariance

/-! ## C1 counts under each fault policy -/

/-- The elements of `T` on the paths of `paths`, with one fault for each listed stranded set. -/
def elemsBy (S : Sig L) (P : FaultPolicy L) {Y : Fam L} (ys : ∀ K, List (Y K))
    (xs : ∀ K, List {X : Finset L // P.admits K X}) (alphabet : List S.Act) (n : ℕ)
    (H : Finset L) : List (T S P Y H) :=
  (paths S alphabet n H).flatMap fun p =>
    (ys p.1).map (T.normal p.1 p.2) ++ [T.refuse p.1 p.2] ++
      (xs p.1).map (fun X => T.fault p.1 X.1 X.2 p.2) ++ [T.diverge p.1 p.2]

/-- The stranded sets that `strands` admits at a footprint over `Unit`. -/
def strandSets (K : Finset Unit) :
    List {X : Finset Unit // (strands : FaultPolicy Unit).admits K X} :=
  if K = ∅ then [⟨∅, Finset.empty_subset K⟩]
  else [⟨∅, Finset.empty_subset K⟩, ⟨K, Finset.Subset.refl K⟩]

/-- A footprint over `Unit` is empty or the singleton. -/
theorem unit_cases (K : Finset Unit) : K = ∅ ∨ K = {()} := by
  rcases K.eq_empty_or_nonempty with h | ⟨x, hx⟩
  · exact Or.inl h
  · refine Or.inr (Finset.eq_singleton_iff_unique_mem.mpr ⟨?_, fun y _ => rfl⟩)
    exact hx

/-- `strandSets` lists every admitted set exactly once. -/
theorem strandSets_exact (K X : Finset Unit) :
    (X ⊆ K ↔ X ∈ (strandSets K).map Subtype.val) ∧
      ((strandSets K).map Subtype.val).Nodup := by
  rcases unit_cases K with rfl | rfl <;> rcases unit_cases X with rfl | rfl <;> decide

/-- The stranded set that `strandsAll` admits. -/
def allSets (K : Finset Unit) :
    List {X : Finset Unit // (strandsAll : FaultPolicy Unit).admits K X} :=
  [⟨K, rfl⟩]

/-- The bound-3 fibre under `strands`. -/
abbrev strandsFibre : List (T ud strands (Closed Bool) ({()} : Finset Unit)) :=
  elemsBy ud strands closedBool strandSets [UD.use (), UD.dispose ()] 3 {()}

/-- The bound-3 fibre under `strandsAll`. -/
abbrev strandsAllFibre : List (T ud strandsAll (Closed Bool) ({()} : Finset Unit)) :=
  elemsBy ud strandsAll closedBool allSets [UD.use (), UD.dispose ()] 3 {()}

/-- The C1 counts under `strands` (audit E1): 31 elements, 6 normal, 0 normal without
`dispose r`, and 16 non-normal elements that keep `r`. -/
theorem strands_counts :
    strandsFibre.length = 31 ∧ (strandsFibre.filter T.isNormal).length = 6 ∧
      (strandsFibre.filter fun t => t.isNormal && !(t.path.contains (UD.dispose ()))).length
        = 0 ∧
      (strandsFibre.filter fun t => !t.isNormal && !(t.path.contains (UD.dispose ()))).length
        = 16 := by
  decide

/-- The C1 counts under `strandsAll`: 27, 6, 0 and 12, as under `returns` (`audit_counts`). -/
theorem strandsAll_counts :
    strandsAllFibre.length = 27 ∧ (strandsAllFibre.filter T.isNormal).length = 6 ∧
      (strandsAllFibre.filter fun t => t.isNormal && !(t.path.contains (UD.dispose ()))).length
        = 0 ∧
      (strandsAllFibre.filter fun t => !t.isNormal && !(t.path.contains (UD.dispose ()))).length
        = 12 := by
  decide

end Minerva.Affect.TrajectoryDefinability

/-! ## Axiom footprint -/

/-- info: 'Minerva.Affect.TrajectoryDefinability.Ans' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.Ans

/-- info: 'Minerva.Affect.TrajectoryDefinability.PortCmd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.PortCmd

/-- info: 'Minerva.Affect.TrajectoryDefinability.actLabel' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.actLabel

/-- info: 'Minerva.Affect.TrajectoryDefinability.onR' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.onR

/-- info: 'Minerva.Affect.TrajectoryDefinability.ownEvents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.ownEvents

/-- info: 'Minerva.Affect.TrajectoryDefinability.run_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.run_labels

/-- info: 'Minerva.Affect.TrajectoryDefinability.path_labels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.path_labels

/-- info: 'Minerva.Affect.TrajectoryDefinability.path_after' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.path_after

/-- info: 'Minerva.Affect.TrajectoryDefinability.ownEvents_eq_nil' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.ownEvents_eq_nil

/-- info: 'Minerva.Affect.TrajectoryDefinability.ownWord' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.ownWord

/-- info: 'Minerva.Affect.TrajectoryDefinability.ownWord_onR' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.ownWord_onR

/-- info: 'Minerva.Affect.TrajectoryDefinability.ownWord_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.ownWord_inj

/-- info: 'Minerva.Affect.TrajectoryDefinability.run_uses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.run_uses

/-- info: 'Minerva.Affect.TrajectoryDefinability.insert_sdiff_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.insert_sdiff_self

/-- info: 'Minerva.Affect.TrajectoryDefinability.run_ownWord' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.run_ownWord

/-- info: 'Minerva.Affect.TrajectoryDefinability.ownPath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.ownPath

/-- info: 'Minerva.Affect.TrajectoryDefinability.pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.pre

/-- info: 'Minerva.Affect.TrajectoryDefinability.path_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.path_pre

/-- info: 'Minerva.Affect.TrajectoryDefinability.ownEvents_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.ownEvents_pre

/-- info: 'Minerva.Affect.TrajectoryDefinability.ownOnly_word' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.ownOnly_word

/-- info: 'Minerva.Affect.TrajectoryDefinability.Side' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.Side

/-- info: 'Minerva.Affect.TrajectoryDefinability.Side.select' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.Side.select

/-- info: 'Minerva.Affect.TrajectoryDefinability.refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.refuses

/-- info: 'Minerva.Affect.TrajectoryDefinability.j0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j0

/-- info: 'Minerva.Affect.TrajectoryDefinability.run_disposeAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.run_disposeAll

/-- info: 'Minerva.Affect.TrajectoryDefinability.j1Path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j1Path

/-- info: 'Minerva.Affect.TrajectoryDefinability.j1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j1

/-- info: 'Minerva.Affect.TrajectoryDefinability.j2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j2

/-- info: 'Minerva.Affect.TrajectoryDefinability.j3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j3

/-- info: 'Minerva.Affect.TrajectoryDefinability.j4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j4

/-- info: 'Minerva.Affect.TrajectoryDefinability.j5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j5

/-- info: 'Minerva.Affect.TrajectoryDefinability.port_accounted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.port_accounted

/-- info: 'Minerva.Affect.TrajectoryDefinability.ReadsForce' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.ReadsForce

/-- info: 'Minerva.Affect.TrajectoryDefinability.ReadsDiscard' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.ReadsDiscard

/-- info: 'Minerva.Affect.TrajectoryDefinability.Sealed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.Sealed

/-- info: 'Minerva.Affect.TrajectoryDefinability.OneEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.OneEntry

/-- info: 'Minerva.Affect.TrajectoryDefinability.Causal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.Causal

/-- info: 'Minerva.Affect.TrajectoryDefinability.UniformChoice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.UniformChoice

/-- info: 'Minerva.Affect.TrajectoryDefinability.Laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.Laws

/-- info: 'Minerva.Affect.TrajectoryDefinability.TailAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.TailAt

/-- info: 'Minerva.Affect.TrajectoryDefinability.Tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.Tail

/-- info: 'Minerva.Affect.TrajectoryDefinability.z0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.z0

/-- info: 'Minerva.Affect.TrajectoryDefinability.z1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.z1

/-- info: 'Minerva.Affect.TrajectoryDefinability.pre_z_ne' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.pre_z_ne

/-- info: 'Minerva.Affect.TrajectoryDefinability.pre_uses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.pre_uses

/-- info: 'Minerva.Affect.TrajectoryDefinability.reads_of_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.reads_of_tail

/-- info: 'Minerva.Affect.TrajectoryDefinability.sealed_of_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.sealed_of_tail

/-- info: 'Minerva.Affect.TrajectoryDefinability.tail_sealed_oneEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.tail_sealed_oneEntry

/-- info: 'Minerva.Affect.TrajectoryDefinability.sealed_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.sealed_shape

/-- info: 'Minerva.Affect.TrajectoryDefinability.sealed_causal_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.sealed_causal_shape

/-- info: 'Minerva.Affect.TrajectoryDefinability.tail_of_entry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.tail_of_entry

/-- info: 'Minerva.Affect.TrajectoryDefinability.laws_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.laws_tail

/-- info: 'Minerva.Affect.TrajectoryDefinability.tail_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.tail_laws

/-- info: 'Minerva.Affect.TrajectoryDefinability.OnePort' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.OnePort

/-- info: 'Minerva.Affect.TrajectoryDefinability.OnePort.uses' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.OnePort.uses

/-- info: 'Minerva.Affect.TrajectoryDefinability.OnePort.side' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.OnePort.side

/-- info: 'Minerva.Affect.TrajectoryDefinability.OnePort.nf' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.OnePort.nf

/-- info: 'Minerva.Affect.TrajectoryDefinability.OnePort.uses_nf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.OnePort.uses_nf

/-- info: 'Minerva.Affect.TrajectoryDefinability.OnePort.side_nf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.OnePort.side_nf

/-- info: 'Minerva.Affect.TrajectoryDefinability.OnePort.usePath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.OnePort.usePath

/-- info: 'Minerva.Affect.TrajectoryDefinability.OnePort.den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.OnePort.den

/-- info: 'Minerva.Affect.TrajectoryDefinability.OnePort.den_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.OnePort.den_eq

/-- info: 'Minerva.Affect.TrajectoryDefinability.onePort_iff_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.onePort_iff_laws

/-- info: 'Minerva.Affect.TrajectoryDefinability.j0_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j0_tail

/-- info: 'Minerva.Affect.TrajectoryDefinability.j0_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j0_laws

/-- info: 'Minerva.Affect.TrajectoryDefinability.j0_onePort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j0_onePort

/-- info: 'Minerva.Affect.TrajectoryDefinability.not_mem_singleton' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.not_mem_singleton

/-- info: 'Minerva.Affect.TrajectoryDefinability.j1_not_sealed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j1_not_sealed

/-- info: 'Minerva.Affect.TrajectoryDefinability.j1_captured' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j1_captured

/-- info: 'Minerva.Affect.TrajectoryDefinability.j1_reads_none' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j1_reads_none

/-- info: 'Minerva.Affect.TrajectoryDefinability.j1_oneEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j1_oneEntry

/-- info: 'Minerva.Affect.TrajectoryDefinability.ownEvents_j1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.ownEvents_j1

/-- info: 'Minerva.Affect.TrajectoryDefinability.j1_causal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j1_causal

/-- info: 'Minerva.Affect.TrajectoryDefinability.j1_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j1_uniform

/-- info: 'Minerva.Affect.TrajectoryDefinability.use_notMem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.use_notMem

/-- info: 'Minerva.Affect.TrajectoryDefinability.j2_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j2_shape

/-- info: 'Minerva.Affect.TrajectoryDefinability.j2_sealed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j2_sealed

/-- info: 'Minerva.Affect.TrajectoryDefinability.j2_causal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j2_causal

/-- info: 'Minerva.Affect.TrajectoryDefinability.dUse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.dUse

/-- info: 'Minerva.Affect.TrajectoryDefinability.j2_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j2_reads

/-- info: 'Minerva.Affect.TrajectoryDefinability.j2_not_oneEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j2_not_oneEntry

/-- info: 'Minerva.Affect.TrajectoryDefinability.j2_empty_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j2_empty_tail

/-- info: 'Minerva.Affect.TrajectoryDefinability.j2_not_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j2_not_uniform

/-- info: 'Minerva.Affect.TrajectoryDefinability.j3_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j3_shape

/-- info: 'Minerva.Affect.TrajectoryDefinability.j3_sealed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j3_sealed

/-- info: 'Minerva.Affect.TrajectoryDefinability.j3_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j3_reads

/-- info: 'Minerva.Affect.TrajectoryDefinability.j3_oneEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j3_oneEntry

/-- info: 'Minerva.Affect.TrajectoryDefinability.j3_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j3_uniform

/-- info: 'Minerva.Affect.TrajectoryDefinability.nEmpty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.nEmpty

/-- info: 'Minerva.Affect.TrajectoryDefinability.j3_not_causal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j3_not_causal

/-- info: 'Minerva.Affect.TrajectoryDefinability.j4_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j4_tail

/-- info: 'Minerva.Affect.TrajectoryDefinability.j4_prefix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j4_prefix

/-- info: 'Minerva.Affect.TrajectoryDefinability.j4_sealed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j4_sealed

/-- info: 'Minerva.Affect.TrajectoryDefinability.j4_oneEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j4_oneEntry

/-- info: 'Minerva.Affect.TrajectoryDefinability.j4_causal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j4_causal

/-- info: 'Minerva.Affect.TrajectoryDefinability.j4_not_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j4_not_uniform

/-- info: 'Minerva.Affect.TrajectoryDefinability.j5_shape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j5_shape

/-- info: 'Minerva.Affect.TrajectoryDefinability.j5_sealed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j5_sealed

/-- info: 'Minerva.Affect.TrajectoryDefinability.j5_causal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j5_causal

/-- info: 'Minerva.Affect.TrajectoryDefinability.j5_reads' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j5_reads

/-- info: 'Minerva.Affect.TrajectoryDefinability.j5_not_oneEntry' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j5_not_oneEntry

/-- info: 'Minerva.Affect.TrajectoryDefinability.j5_uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j5_uniform

/-- info: 'Minerva.Affect.TrajectoryDefinability.law_table' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.law_table

/-- info: 'Minerva.Affect.TrajectoryDefinability.laws_independent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.laws_independent

/-- info: 'Minerva.Affect.TrajectoryDefinability.tail_column' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.tail_column

/-- info: 'Minerva.Affect.TrajectoryDefinability.junk_not_onePort' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.junk_not_onePort

/-- info: 'Minerva.Affect.TrajectoryDefinability.ValMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.ValMap

/-- info: 'Minerva.Affect.TrajectoryDefinability.precomp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.precomp

/-- info: 'Minerva.Affect.TrajectoryDefinability.hSwap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.hSwap

/-- info: 'Minerva.Affect.TrajectoryDefinability.j0_comp_h_eq_j2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j0_comp_h_eq_j2

/-- info: 'Minerva.Affect.TrajectoryDefinability.no_closed_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.no_closed_class

/-- info: 'Minerva.Affect.TrajectoryDefinability.laws_not_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.laws_not_closed

/-- info: 'Minerva.Affect.TrajectoryDefinability.onePort_not_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.onePort_not_closed

/-- info: 'Minerva.Affect.TrajectoryDefinability.renameAct' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.renameAct

/-- info: 'Minerva.Affect.TrajectoryDefinability.run_rename' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.run_rename

/-- info: 'Minerva.Affect.TrajectoryDefinability.renamePath' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.renamePath

/-- info: 'Minerva.Affect.TrajectoryDefinability.rename' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.rename

/-- info: 'Minerva.Affect.TrajectoryDefinability.path_rename' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.path_rename

/-- info: 'Minerva.Affect.TrajectoryDefinability.j4_equivariant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.j4_equivariant

/-- info: 'Minerva.Affect.TrajectoryDefinability.elemsBy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.elemsBy

/-- info: 'Minerva.Affect.TrajectoryDefinability.strandSets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.strandSets

/-- info: 'Minerva.Affect.TrajectoryDefinability.unit_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.unit_cases

/-- info: 'Minerva.Affect.TrajectoryDefinability.strandSets_exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.strandSets_exact

/-- info: 'Minerva.Affect.TrajectoryDefinability.allSets' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.allSets

/-- info: 'Minerva.Affect.TrajectoryDefinability.strandsFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.strandsFibre

/-- info: 'Minerva.Affect.TrajectoryDefinability.strandsAllFibre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.strandsAllFibre

/-- info: 'Minerva.Affect.TrajectoryDefinability.strands_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.strands_counts

/-- info: 'Minerva.Affect.TrajectoryDefinability.strandsAll_counts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryDefinability.strandsAll_counts
