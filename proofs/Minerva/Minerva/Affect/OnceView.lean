import Minerva.Affect.OnceRun
import Minerva.Affect.OnceClean

set_option autoImplicit false

/-!
# The one-shot machine: the view tree

The view tree of a program is the set of its traces in a deterministic game that the machine
itself plays. A game state is a heap, the labels the context allocated (`ctx`) and the labels
whose owners were returned to the context (`held`). A move is a small configuration run on
the game heap in the empty context (`Move.cfg`): allocate a dummy entry, close a label, or
request, read or advance an entry whose owner is held. Its answer is the halting outcome
(`Outcome`): a returned value with its events and the view after it (the heap length, and the
open labels unless the policy is `returns`); an absorbing outcome with its events and no view;
or divergence, with nothing. `viewTree V e` starts with the outcome of `e` on the empty heap.

Register Q357 (Q357-V). FINITE CHECK (`docs/miscellany/2026-11-17-once-view/explore/ViewExplore.lean`): on 1,659 programs, with
captures, under the six reference variants, tree classes to depth 3 are the classes of ground
observation: no context of a 993-word family separates a tree class, and a compiled
discriminator separates every pair of the 143 to 164 tree classes.
-/

namespace Minerva.Affect.OnceEta

/-! ## Moves and answers -/

/-- The moves of the context. -/
inductive Move where
  | alloc
  | close (k : Nat)
  | req (p : Port) (k : Nat)
  | gen (k : Nat)
  | rekey (k : Nat)
  deriving DecidableEq, Repr

/-- The answers: a return with events, value and view; an absorbing outcome with events;
divergence. -/
inductive Answer where
  | ret (w : List Nat) (v : Val) (N : Nat) (O : List Nat)
  | abs (w : List Nat) (a : Abs)
  | div
  deriving DecidableEq, Repr

/-- A game state. -/
structure GState where
  heap : List Entry
  ctx : List Nat
  held : List Nat

/-- The entry a context allocation stands for in the game. -/
def dummy : Entry := ⟨0, true, true, false, false, .loop, .loop, []⟩

/-- The code that allocates `dummy`. -/
def dummyMake : Code := .make .loop .loop [] false false

/-- The configuration that plays a move on the heap `h` in the empty context. -/
def Move.cfg (h : List Entry) : Move → Cfg
  | .alloc => ⟨h, [], [], .eval dummyMake, []⟩
  | .close k => ⟨h, [], [.nat k], .eval (.close 0), []⟩
  | .req p k => ⟨h, [], [], .req p (.ord k), []⟩
  | .gen k => ⟨h, [], [.own (.ord k)], .eval (.gen 0), []⟩
  | .rekey k => ⟨h, [], [.own (.ord k)], .eval (.rekey 0), []⟩

/-- A move through an owner needs the owner. -/
def Move.legal (g : GState) : Move → Prop
  | .req _ k => k ∈ g.held
  | .gen k => k ∈ g.held
  | .rekey k => k ∈ g.held
  | _ => True

/-- The labels of the ordinary owners in a value. -/
def Val.labels : Val → List Nat
  | .own (.ord k) => [k]
  | .inl v => v.labels
  | .inr v => v.labels
  | .pair a b => a.labels ++ b.labels
  | _ => []

/-- The open labels a context can observe: none under `returns`. -/
def obsOpen (V : Variant) (h : List Entry) : List Nat :=
  if V.policy = .returns then [] else openKeys h

/-- The halting outcome of a configuration, with the end heap and the value on a return. -/
inductive Outcome (V : Variant) (d : Cfg) : Answer → Option (List Entry × Val) → Prop
  | ret {w : List Nat} {e : Cfg} {v : Val} : Stops V d w e → e.ctl = .val v →
      Outcome V d (.ret w v e.heap.length (obsOpen V e.heap)) (some (e.heap, v))
  | abs {w : List Nat} {e : Cfg} {a : Abs} : Stops V d w e → e.ctl = .done a →
      Outcome V d (.abs w a) none
  | div : Spins V d → Outcome V d .div none

/-- The state after a returned move. -/
def GState.next (g : GState) (m : Move) (h : List Entry) (v : Val) : GState :=
  match m with
  | .alloc => ⟨h, g.heap.length :: g.ctx, g.held⟩
  | _ => ⟨h, g.ctx, v.labels ++ g.held⟩

/-- One move of the game. -/
def GStep (V : Variant) (g : GState) (m : Move) (a : Answer) (og : Option GState) : Prop :=
  m.legal g ∧ ∃ r, Outcome V (m.cfg g.heap) a r ∧ og = r.map fun hv => g.next m hv.1 hv.2

/-- The traces of a game state. -/
inductive Tr (V : Variant) : GState → List (Move × Answer) → Prop
  | nil (g : GState) : Tr V g []
  | last {g : GState} {m : Move} {a : Answer} : GStep V g m a none → Tr V g [(m, a)]
  | cons {g g' : GState} {m : Move} {a : Answer} {t : List (Move × Answer)} :
      GStep V g m a (some g') → Tr V g' t → Tr V g ((m, a) :: t)

/-- The first answer: the outcome of the program on the empty heap. -/
def Start (V : Variant) (e : Code) (a : Answer) (og : Option GState) : Prop :=
  ∃ r, Outcome V (init [] e) a r ∧ og = r.map fun hv => ⟨hv.1, [], hv.2.labels⟩

/-- The view tree of a program: its first answer and the traces after it. -/
def viewTree (V : Variant) (e : Code) : Set (Answer × List (Move × Answer)) :=
  {x | ∃ og, Start V e x.1 og ∧
    match og with
    | some g => Tr V g x.2
    | none => x.2 = []}

/-- Game states with the same public data and the same traces. -/
structure GEq (V : Variant) (g₁ g₂ : GState) : Prop where
  ctx : g₁.ctx = g₂.ctx
  held : g₁.held = g₂.held
  len : g₁.heap.length = g₂.heap.length
  opens : obsOpen V g₁.heap = obsOpen V g₂.heap
  tr : ∀ t, Tr V g₁ t ↔ Tr V g₂ t

/-! ## Determinism and residuals -/

theorem Outcome.det {V : Variant} {d : Cfg} {a a' : Answer} {r r' : Option (List Entry × Val)}
    (h : Outcome V d a r) (h' : Outcome V d a' r') : a = a' ∧ r = r' := by
  cases h with
  | ret hs hc =>
      cases h' with
      | ret hs' hc' =>
          obtain ⟨rfl, rfl⟩ := Stops.unique hs hs'
          rw [hc] at hc'
          cases hc'
          exact ⟨rfl, rfl⟩
      | abs hs' hc' =>
          obtain ⟨-, rfl⟩ := Stops.unique hs hs'
          rw [hc] at hc'
          cases hc'
      | div hs' => exact absurd hs' (Stops.not_spins hs)
  | abs hs hc =>
      cases h' with
      | ret hs' hc' =>
          obtain ⟨-, rfl⟩ := Stops.unique hs hs'
          rw [hc] at hc'
          cases hc'
      | abs hs' hc' =>
          obtain ⟨rfl, rfl⟩ := Stops.unique hs hs'
          rw [hc] at hc'
          cases hc'
          exact ⟨rfl, rfl⟩
      | div hs' => exact absurd hs' (Stops.not_spins hs)
  | div hs =>
      cases h' with
      | ret hs' _ => exact absurd hs (Stops.not_spins hs')
      | abs hs' _ => exact absurd hs (Stops.not_spins hs')
      | div _ => exact ⟨rfl, rfl⟩

theorem Outcome.total (V : Variant) (d : Cfg) : ∃ a r, Outcome V d a r := by
  rcases stops_or_spins V d with ⟨w, e, hs⟩ | hs
  · rcases ((halt_iff V e).1 hs.2).2 with ⟨v, hv⟩ | ⟨a, ha⟩
    · exact ⟨_, _, .ret hs hv⟩
    · exact ⟨_, _, .abs hs ha⟩
  · exact ⟨_, _, .div hs⟩

theorem GStep.det {V : Variant} {g : GState} {m : Move} {a a' : Answer} {og og' : Option GState}
    (h : GStep V g m a og) (h' : GStep V g m a' og') : a = a' ∧ og = og' := by
  obtain ⟨-, r, ho, rfl⟩ := h
  obtain ⟨-, r', ho', rfl⟩ := h'
  obtain ⟨rfl, rfl⟩ := Outcome.det ho ho'
  exact ⟨rfl, rfl⟩

theorem GStep.total (V : Variant) {g : GState} {m : Move} (hl : m.legal g) :
    ∃ a og, GStep V g m a og := by
  obtain ⟨a, r, ho⟩ := Outcome.total V (m.cfg g.heap)
  exact ⟨a, _, hl, r, ho, rfl⟩

theorem Start.det {V : Variant} {e : Code} {a a' : Answer} {og og' : Option GState}
    (h : Start V e a og) (h' : Start V e a' og') : a = a' ∧ og = og' := by
  obtain ⟨r, ho, rfl⟩ := h
  obtain ⟨r', ho', rfl⟩ := h'
  obtain ⟨rfl, rfl⟩ := Outcome.det ho ho'
  exact ⟨rfl, rfl⟩

theorem Start.total (V : Variant) (e : Code) : ∃ a og, Start V e a og := by
  obtain ⟨a, r, ho⟩ := Outcome.total V (init [] e)
  exact ⟨a, _, r, ho, rfl⟩

/-- A return answer. -/
private def isRet : Answer → Bool
  | .ret .. => true
  | _ => false

/-- An outcome has a result exactly at a return. -/
private theorem outcome_isSome {V : Variant} {d : Cfg} {a : Answer}
    {r : Option (List Entry × Val)} (h : Outcome V d a r) : r.isSome = isRet a := by
  cases h <;> rfl

/-- An outcome with a result is a return with the view of its heap. -/
private theorem outcome_some {V : Variant} {d : Cfg} {a : Answer} {hp : List Entry} {v : Val}
    (h : Outcome V d a (some (hp, v))) : ∃ w, a = .ret w v hp.length (obsOpen V hp) := by
  cases h with
  | ret _ _ => exact ⟨_, rfl⟩

private theorem gstep_isSome {V : Variant} {g : GState} {m : Move} {a : Answer}
    {og : Option GState} (s : GStep V g m a og) : og.isSome = isRet a := by
  obtain ⟨-, r, ho, rfl⟩ := s
  rw [Option.isSome_map]
  exact outcome_isSome ho

private theorem gstep_some {V : Variant} {g g' : GState} {m : Move} {a : Answer}
    (s : GStep V g m a (some g')) :
    ∃ w hp v, a = .ret w v hp.length (obsOpen V hp) ∧ g' = g.next m hp v := by
  obtain ⟨-, r, ho, hr⟩ := s
  rcases r with _ | ⟨hp, v⟩
  · cases hr
  · obtain ⟨w, rfl⟩ := outcome_some ho
    exact ⟨w, hp, v, rfl, Option.some.inj hr⟩

private theorem start_isSome {V : Variant} {e : Code} {a : Answer} {og : Option GState}
    (s : Start V e a og) : og.isSome = isRet a := by
  obtain ⟨r, ho, rfl⟩ := s
  rw [Option.isSome_map]
  exact outcome_isSome ho

private theorem start_some {V : Variant} {e : Code} {a : Answer} {g : GState}
    (s : Start V e a (some g)) :
    ∃ w hp v, a = .ret w v hp.length (obsOpen V hp) ∧ g = ⟨hp, [], v.labels⟩ := by
  obtain ⟨r, ho, hr⟩ := s
  rcases r with _ | ⟨hp, v⟩
  · cases hr
  · obtain ⟨w, rfl⟩ := outcome_some ho
    exact ⟨w, hp, v, rfl, Option.some.inj hr⟩

/-- The traces after a returned move are the traces through it. -/
private theorem gstep_tr {V : Variant} {g g' : GState} {m : Move} {a : Answer}
    (s : GStep V g m a (some g')) (t : List (Move × Answer)) :
    Tr V g' t ↔ Tr V g ((m, a) :: t) := by
  refine ⟨Tr.cons s, fun ht => ?_⟩
  cases ht with
  | last _ => exact Tr.nil _
  | cons s' ht' =>
      obtain ⟨-, h⟩ := GStep.det s s'
      cases h
      exact ht'

/-- The traces after the first answer are the branches of the view tree at it. -/
private theorem start_tr {V : Variant} {e : Code} {a : Answer} {g : GState}
    (s : Start V e a (some g)) (t : List (Move × Answer)) :
    Tr V g t ↔ (a, t) ∈ viewTree V e := by
  simp only [viewTree, Set.mem_setOf_eq]
  refine ⟨fun ht => ⟨some g, s, ht⟩, ?_⟩
  rintro ⟨og, s', ht⟩
  obtain ⟨-, rfl⟩ := Start.det s s'
  exact ht

/-- Equivalent states answer a move alike, and the states after it are equivalent. -/
theorem GEq.step {V : Variant} {g₁ g₂ : GState} {m : Move} {a : Answer} {og₁ : Option GState}
    (h : GEq V g₁ g₂) (s : GStep V g₁ m a og₁) :
    ∃ og₂, GStep V g₂ m a og₂ ∧
      match og₁, og₂ with
      | some g₁', some g₂' => GEq V g₁' g₂'
      | none, none => True
      | _, _ => False := by
  have t₁ : Tr V g₁ [(m, a)] := by
    cases og₁ with
    | none => exact Tr.last s
    | some _ => exact Tr.cons s (Tr.nil _)
  obtain ⟨og₂, s₂⟩ : ∃ og₂, GStep V g₂ m a og₂ := by
    cases (h.tr _).1 t₁ with
    | last s₂ => exact ⟨_, s₂⟩
    | cons s₂ _ => exact ⟨_, s₂⟩
  refine ⟨og₂, s₂, ?_⟩
  have hs := (gstep_isSome s).trans (gstep_isSome s₂).symm
  cases og₁ with
  | none =>
      cases og₂ with
      | none => trivial
      | some _ => simp at hs
  | some g₁' =>
      cases og₂ with
      | none => simp at hs
      | some g₂' =>
          obtain ⟨w₁, hp₁, v₁, ha₁, rfl⟩ := gstep_some s
          obtain ⟨w₂, hp₂, v₂, ha₂, rfl⟩ := gstep_some s₂
          have ha := ha₁.symm.trans ha₂
          simp only [Answer.ret.injEq] at ha
          obtain ⟨-, rfl, hn, ho⟩ := ha
          refine ⟨?_, ?_, ?_, ?_, fun t => ?_⟩
          · cases m <;> simp [GState.next, h.ctx, h.len]
          · cases m <;> simp [GState.next, h.held]
          · cases m <;> exact hn
          · cases m <;> exact ho
          · rw [gstep_tr s, gstep_tr s₂]
            exact h.tr _

/-- Programs with equal view trees give the same first answer and equivalent states. -/
theorem viewTree_start {V : Variant} {e₁ e₂ : Code} (h : viewTree V e₁ = viewTree V e₂)
    {a : Answer} {og₁ : Option GState} (s : Start V e₁ a og₁) :
    ∃ og₂, Start V e₂ a og₂ ∧
      match og₁, og₂ with
      | some g₁, some g₂ => GEq V g₁ g₂
      | none, none => True
      | _, _ => False := by
  have hm : (a, ([] : List (Move × Answer))) ∈ viewTree V e₁ := by
    refine ⟨og₁, s, ?_⟩
    cases og₁ with
    | none => rfl
    | some g => exact Tr.nil g
  rw [h] at hm
  simp only [viewTree, Set.mem_setOf_eq] at hm
  obtain ⟨og₂, s₂, -⟩ := hm
  refine ⟨og₂, s₂, ?_⟩
  have hs := (start_isSome s).trans (start_isSome s₂).symm
  cases og₁ with
  | none =>
      cases og₂ with
      | none => trivial
      | some _ => simp at hs
  | some g₁ =>
      cases og₂ with
      | none => simp at hs
      | some g₂ =>
          obtain ⟨w₁, hp₁, v₁, ha₁, rfl⟩ := start_some s
          obtain ⟨w₂, hp₂, v₂, ha₂, rfl⟩ := start_some s₂
          have ha := ha₁.symm.trans ha₂
          simp only [Answer.ret.injEq] at ha
          obtain ⟨-, rfl, hn, ho⟩ := ha
          exact ⟨rfl, rfl, hn, ho, fun t => by rw [start_tr s, start_tr s₂, h]⟩

/-! ## The one-step moves -/

/-- A move whose configuration returns `v` on the heap `hp` in one silent step. -/
private theorem gstep_one {V : Variant} {g : GState} {m : Move} {hp : List Entry} {v : Val}
    {rs : List Val} (hl : m.legal g)
    (hst : step V (m.cfg g.heap) = some (some .tau, ⟨hp, [], rs, .val v, []⟩)) :
    GStep V g m (.ret [] v hp.length (obsOpen V hp)) (some (g.next m hp v)) :=
  ⟨hl, _, .ret (e := ⟨hp, [], rs, .val v, []⟩) ⟨⟨1, Steps.one hst⟩, rfl⟩ rfl, rfl⟩

theorem gstep_alloc (V : Variant) (g : GState) :
    GStep V g .alloc
      (.ret [] (.own (.ord g.heap.length)) (g.heap.length + 1) (obsOpen V (g.heap ++ [dummy])))
      (some ⟨g.heap ++ [dummy], g.heap.length :: g.ctx, g.held⟩) := by
  have s := gstep_one (V := V) (g := g) (m := .alloc) (hp := g.heap ++ [dummy])
    (v := .own (.ord g.heap.length)) (rs := []) trivial rfl
  rwa [List.length_append, List.length_singleton] at s

/-- Setting entry `k` to an image of itself is the modification at `k`. -/
private theorem set_eq_modify : ∀ {l : List Entry} {k : Nat} (hk : k < l.length)
    (f : Entry → Entry), l.set k (f l[k]) = l.modify k f
  | _ :: _, 0, _, _ => rfl
  | _ :: _, k + 1, hk, f => by
      simp only [List.set_cons_succ, List.getElem_cons_succ, List.modify_succ_cons]
      rw [set_eq_modify (Nat.lt_of_succ_lt_succ hk) f]

theorem gstep_close (V : Variant) (g : GState) {k : Nat} (hk : k < g.heap.length) :
    GStep V g (.close k)
      (.ret [] .unit g.heap.length
        (obsOpen V (g.heap.modify k fun e => { e with isOpen := false })))
      (some ⟨g.heap.modify k fun e => { e with isOpen := false }, g.ctx, g.held⟩) := by
  have s := gstep_one (V := V) (g := g) (m := .close k)
    (hp := g.heap.set k { g.heap[k] with isOpen := false }) (v := .unit) (rs := [.nat k]) trivial
    (by simp [Move.cfg, step, evalStep, List.getElem?_eq_getElem hk, tau])
  rwa [List.length_set, set_eq_modify hk (fun e => { e with isOpen := false })] at s

theorem gstep_gen (V : Variant) (g : GState) {k : Nat} {e : Entry} (hk : k ∈ g.held)
    (he : g.heap[k]? = some e) :
    GStep V g (.gen k) (.ret [] (.nat e.gen) g.heap.length (obsOpen V g.heap))
      (some ⟨g.heap, g.ctx, g.held⟩) := by
  exact gstep_one (rs := [.own (.ord k)]) hk (by simp [Move.cfg, step, evalStep, root, he, tau])

theorem gstep_rekey (V : Variant) (g : GState) {k : Nat} {e : Entry} (hk : k ∈ g.held)
    (he : g.heap[k]? = some e) :
    GStep V g (.rekey k)
      (.ret [] .unit g.heap.length (obsOpen V (g.heap.set k { e with gen := e.gen + 1 })))
      (some ⟨g.heap.set k { e with gen := e.gen + 1 }, g.ctx, g.held⟩) := by
  have s := gstep_one (V := V) (g := g) (m := .rekey k)
    (hp := g.heap.set k { e with gen := e.gen + 1 }) (v := .unit) (rs := [.own (.ord k)]) hk
    (by simp [Move.cfg, step, evalStep, root, he, tau])
  rwa [List.length_set] at s

/-- Equal observable open labels, when the policy reports them, are equal open bits. -/
theorem isOpen_of_obsOpen {V : Variant} (hP : V.policy ≠ .returns) {h₁ h₂ : List Entry}
    (hl : h₁.length = h₂.length) (ho : obsOpen V h₁ = obsOpen V h₂) (k : Nat) :
    (h₁[k]?).map Entry.isOpen = (h₂[k]?).map Entry.isOpen := by
  have hK : openKeys h₁ = openKeys h₂ := by simpa [obsOpen, hP] using ho
  by_cases hk₁ : k < h₁.length
  · have hk₂ : k < h₂.length := hl ▸ hk₁
    have e : k ∈ openKeys h₁ ↔ k ∈ openKeys h₂ := by rw [hK]
    simp only [openKeys, List.mem_filter, List.mem_range, hk₁, hk₂, true_and,
      List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem hk₂, Option.map_some,
      Option.getD_some] at e
    rw [List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem hk₂, Option.map_some,
      Option.map_some, Bool.eq_iff_iff.2 e]
  · have hk₂ : ¬ k < h₂.length := hl ▸ hk₁
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hk₁), List.getElem?_eq_none (Nat.le_of_not_lt hk₂)]

/-! ## Well-formed game states -/

/-- The owners value code may hold: ordinary, not of a context label, and not `M`. -/
def okG (ctx : List Nat) (M : Nat) : Owner → Bool
  | .ord k => !ctx.contains k && k != M
  | .fwd _ => false

/-- A well-formed game state: context labels hold dummies, held labels are value labels, no
code has `fwd`, and the environments hold only owners of existing value labels. -/
structure GWf (g : GState) : Prop where
  ctx : ∀ k ∈ g.ctx, ∃ b, g.heap[k]? = some { dummy with isOpen := b }
  held : ∀ k ∈ g.held, k < g.heap.length ∧ k ∉ g.ctx
  code : ∀ e ∈ g.heap, e.force.fwdFree = true ∧ e.discard.fwdFree = true
  env : ∀ M, g.heap.length ≤ M → ∀ e ∈ g.heap, ∀ v ∈ e.env, v.ownersOk (okG g.ctx M) = true

/-- The invariant of a configuration of value code over the context labels `ctx`. -/
structure GOK (ctx : List Nat) (b : Cfg) : Prop where
  clean : ∀ M, b.heap.length ≤ M → b.Clean (okG ctx M) (fun _ => true)
  ff : b.FwdFree
  dummies : ∀ k ∈ ctx, ∃ o, b.heap[k]? = some { dummy with isOpen := o }

end Minerva.Affect.OnceEta

/-! ## Axiom guards -/

/-- info: 'Minerva.Affect.OnceEta.dummy' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.dummy

/-- info: 'Minerva.Affect.OnceEta.dummyMake' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.dummyMake

/-- info: 'Minerva.Affect.OnceEta.Move.cfg' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Move.cfg

/-- info: 'Minerva.Affect.OnceEta.Move.legal' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Move.legal

/-- info: 'Minerva.Affect.OnceEta.Val.labels' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Val.labels

/-- info: 'Minerva.Affect.OnceEta.obsOpen' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.obsOpen

/-- info: 'Minerva.Affect.OnceEta.Outcome' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Outcome

/-- info: 'Minerva.Affect.OnceEta.GState.next' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.GState.next

/-- info: 'Minerva.Affect.OnceEta.GStep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.GStep

/-- info: 'Minerva.Affect.OnceEta.Tr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Tr

/-- info: 'Minerva.Affect.OnceEta.Start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Start

/-- info: 'Minerva.Affect.OnceEta.viewTree' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.viewTree

/-- info: 'Minerva.Affect.OnceEta.GEq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.GEq

/-- info: 'Minerva.Affect.OnceEta.Outcome.det' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Outcome.det

/-- info: 'Minerva.Affect.OnceEta.Outcome.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Outcome.total

/-- info: 'Minerva.Affect.OnceEta.GStep.det' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.GStep.det

/-- info: 'Minerva.Affect.OnceEta.GStep.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.GStep.total

/-- info: 'Minerva.Affect.OnceEta.Start.det' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Start.det

/-- info: 'Minerva.Affect.OnceEta.Start.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.Start.total

/-- info: 'Minerva.Affect.OnceEta.GEq.step' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.GEq.step

/-- info: 'Minerva.Affect.OnceEta.viewTree_start' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.viewTree_start

/-- info: 'Minerva.Affect.OnceEta.gstep_alloc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.gstep_alloc

/-- info: 'Minerva.Affect.OnceEta.gstep_close' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.gstep_close

/-- info: 'Minerva.Affect.OnceEta.gstep_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.gstep_gen

/-- info: 'Minerva.Affect.OnceEta.gstep_rekey' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.gstep_rekey

/-- info: 'Minerva.Affect.OnceEta.isOpen_of_obsOpen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.isOpen_of_obsOpen

/-- info: 'Minerva.Affect.OnceEta.okG' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.okG

/-- info: 'Minerva.Affect.OnceEta.GWf' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.GWf

/-- info: 'Minerva.Affect.OnceEta.GOK' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Affect.OnceEta.GOK
