import Std.Data.HashMap
import Std.Data.HashSet

/-!
# Cone canonicity: a model of horatio's first-visit cone encoding

A document is a table of declaration slots. A declaration has a label and an
ordered list of references to other slots. The encoder walks from a root the
way `horatio/src/cone/walk.rs` does: the root gets number 0, each processed
declaration numbers its references in order, a reference seen for the first time
gets the next number and joins the queue, and a reference to an empty slot
refuses. The canonical form is the list of processed declarations with
references replaced by numbers.

Core Lean 4.31.0 only (`Std` hash maps for the search). Nothing here uses
`sorry` or declares an axiom; the `#print axioms` lines cover every headline
theorem, all of which are proved in this file. The last section is an executable
exhaustive search over the same definitions.
-/

namespace ConeCanon

/-! ## Positions in a list -/

/-- The first position of `y` in a list. -/
def pos (y : Nat) : List Nat → Option Nat
  | [] => none
  | x :: xs => if x = y then some 0 else (pos y xs).map (· + 1)

theorem pos_eq_none {y : Nat} : ∀ {l : List Nat}, y ∉ l → pos y l = none
  | [], _ => rfl
  | x :: xs, h => by
    have hx : x ≠ y := fun e => h (e ▸ List.mem_cons_self)
    have hxs : y ∉ xs := fun m => h (List.mem_cons_of_mem _ m)
    simp [pos, hx, pos_eq_none hxs]

theorem pos_get {y : Nat} : ∀ {l : List Nat} {i : Nat}, pos y l = some i → l[i]? = some y
  | [], _, h => by simp [pos] at h
  | x :: xs, i, h => by
    simp only [pos] at h
    split at h
    · cases h; simp_all
    · cases hp : pos y xs with
      | none => simp [hp] at h
      | some j =>
        simp [hp] at h
        subst h
        simpa using pos_get hp

theorem pos_mem {y : Nat} {l : List Nat} {i : Nat} (h : pos y l = some i) : y ∈ l :=
  List.mem_of_getElem? (pos_get h)

theorem pos_lt {y : Nat} {l : List Nat} {i : Nat} (h : pos y l = some i) : i < l.length := by
  have := pos_get h
  exact (List.getElem?_eq_some_iff.1 this).1

theorem pos_isSome {y : Nat} {l : List Nat} (h : y ∈ l) : (pos y l).isSome := by
  cases hp : pos y l with
  | none =>
    induction l with
    | nil => simp at h
    | cons x xs ih =>
      simp only [pos] at hp
      split at hp
      · simp at hp
      · rename_i hx
        have : y ∈ xs := by
          rcases List.mem_cons.1 h with e | m
          · exact absurd e.symm hx
          · exact m
        have hn : pos y xs = none := by
          cases h' : pos y xs <;> simp_all
        exact absurd (ih this hn) (by simp)
  | some _ => rfl

theorem pos_of_get {y : Nat} : ∀ {l : List Nat} {i : Nat}, l.Nodup → l[i]? = some y → pos y l = some i
  | [], _, _, h => by simp at h
  | x :: xs, 0, _, h => by simp at h; simp [pos, h]
  | x :: xs, i + 1, hn, h => by
    simp at h
    have hx : x ≠ y := by
      intro e
      subst e
      exact (List.nodup_cons.1 hn).1 (List.mem_of_getElem? h)
    simp [pos, hx, pos_of_get (List.nodup_cons.1 hn).2 h]

theorem nodup_get_inj {l : List Nat} {i j z : Nat} (hn : l.Nodup)
    (hi : l[i]? = some z) (hj : l[j]? = some z) : i = j := by
  have a := pos_of_get hn hi
  have b := pos_of_get hn hj
  rw [a] at b
  exact Option.some.inj b

theorem pos_append_left {y : Nat} : ∀ {l₁ : List Nat} (l₂ : List Nat), y ∈ l₁ →
    pos y (l₁ ++ l₂) = pos y l₁
  | [], _, h => by simp at h
  | x :: xs, l₂, h => by
    simp only [List.cons_append, pos]
    split
    · rfl
    · rename_i hx
      have : y ∈ xs := by
        rcases List.mem_cons.1 h with e | m
        · exact absurd e.symm hx
        · exact m
      rw [pos_append_left l₂ this]

theorem pos_append_new {y : Nat} : ∀ {l : List Nat}, y ∉ l → pos y (l ++ [y]) = some l.length
  | [], _ => by simp [pos]
  | x :: xs, h => by
    have hx : x ≠ y := fun e => h (e ▸ List.mem_cons_self)
    have hxs : y ∉ xs := fun m => h (List.mem_cons_of_mem _ m)
    simp [pos, hx, pos_append_new hxs]

theorem pos_map (f : Nat → Nat) {y : Nat} : ∀ {l : List Nat},
    (∀ x ∈ l, f x = f y → x = y) → pos (f y) (l.map f) = pos y l
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, pos]
    by_cases hx : x = y
    · subst hx; simp
    · have hf : f x ≠ f y := fun e => hx (h x List.mem_cons_self e)
      simp only [hf, hx, if_false]
      rw [pos_map f (fun z m => h z (List.mem_cons_of_mem _ m))]

/-- A duplicate-free list of numbers below `n` has at most `n` elements. -/
theorem nodup_bounded_length : ∀ (n : Nat) (l : List Nat), l.Nodup → (∀ x ∈ l, x < n) →
    l.length ≤ n
  | 0, [], _, _ => Nat.le_refl 0
  | 0, x :: _, _, h => absurd (h x List.mem_cons_self) (Nat.not_lt_zero x)
  | n + 1, l, hn, h => by
    by_cases hm : n ∈ l
    · have hl := List.length_erase_of_mem (a := n) hm
      have he : (l.erase n).Nodup := hn.erase n
      have hb : ∀ x ∈ l.erase n, x < n := by
        intro x hx
        have ⟨hne, hxl⟩ := (List.Nodup.mem_erase_iff hn).1 hx
        have := h x hxl
        omega
      have := nodup_bounded_length n (l.erase n) he hb
      have : 0 < l.length := List.length_pos_of_mem hm
      omega
    · have hb : ∀ x ∈ l, x < n := by
        intro x hx
        have := h x hx
        have : x ≠ n := fun e => hm (e ▸ hx)
        omega
      have := nodup_bounded_length n l hn hb
      omega

/-! ## Documents, reachability, isomorphism -/

/-- A declaration: a label and ordered references to slots. -/
structure Decl (α : Type) where
  label : α
  refs : List Nat
  deriving DecidableEq, Repr

/-- A document: declaration slots indexed by id; `none` is an empty slot. -/
abbrev Doc (α : Type) := List (Option (Decl α))

variable {α : Type}

/-- The declaration in slot `x`, if any. -/
def look (G : Doc α) (x : Nat) : Option (Decl α) := (G[x]?).bind id

theorem look_lt {G : Doc α} {x : Nat} {d : Decl α} (h : look G x = some d) : x < G.length := by
  unfold look at h
  cases hx : G[x]? with
  | none => simp [hx] at h
  | some _ => exact (List.getElem?_eq_some_iff.1 hx).1

theorem look_isSome_lt {G : Doc α} {x : Nat} (h : (look G x).isSome) : x < G.length := by
  cases hx : look G x with
  | none => simp [hx] at h
  | some d => exact look_lt hx

/-- Ids reachable from `r` through the references of declared slots. -/
inductive Reach (G : Doc α) (r : Nat) : Nat → Prop
  | root : Reach G r r
  | step {x y : Nat} {d : Decl α} : Reach G r x → look G x = some d → y ∈ d.refs → Reach G r y

/-- References renamed by `f`. -/
def relabel (f : Nat → Nat) (d : Decl α) : Decl α := ⟨d.label, d.refs.map f⟩

/-- `f` is an isomorphism from the part of `G` reachable from `r` onto the part of
`G'` reachable from `r'`: it maps root to root, is injective on reachable ids, and
maps each reachable slot, empty or not, to the renamed slot. Surjectivity onto
the reachable part of `G'` follows (`Iso.surj`). -/
structure Iso (G : Doc α) (r : Nat) (G' : Doc α) (r' : Nat) (f : Nat → Nat) : Prop where
  root : f r = r'
  inj : ∀ x y, Reach G r x → Reach G r y → f x = f y → x = y
  slot : ∀ x, Reach G r x → look G' (f x) = (look G x).map (relabel f)

theorem Iso.reach {G G' : Doc α} {r r' : Nat} {f : Nat → Nat} (h : Iso G r G' r' f) :
    ∀ {x}, Reach G r x → Reach G' r' (f x) := by
  intro x hx
  induction hx with
  | root => rw [h.root]; exact .root
  | @step x y d hx hd hy ih =>
    have hl := h.slot x hx
    rw [hd] at hl
    exact .step ih hl (by simp [relabel]; exact ⟨y, hy, rfl⟩)

theorem Iso.surj {G G' : Doc α} {r r' : Nat} {f : Nat → Nat} (h : Iso G r G' r' f) :
    ∀ {y}, Reach G' r' y → ∃ x, Reach G r x ∧ f x = y := by
  intro y hy
  induction hy with
  | root => exact ⟨r, .root, h.root⟩
  | @step y z d hy hd hz ih =>
    obtain ⟨x, hx, rfl⟩ := ih
    have hl := h.slot x hx
    rw [hd] at hl
    cases hgx : look G x with
    | none => rw [hgx] at hl; simp at hl
    | some e =>
      rw [hgx] at hl
      simp [relabel] at hl
      subst hl
      simp at hz
      obtain ⟨w, hw, rfl⟩ := hz
      exact ⟨w, .step hx hgx hw, rfl⟩

/-! ## The encoder -/

/-- Why no canonical form exists. The model's refusals carry no ids, so results
compare as plain values. -/
inductive Refusal where
  /-- A reachable reference names an empty slot. -/
  | dangling
  /-- The walk ran out of steps; `encode` never does (`encode_ne_fuel`). -/
  | fuel
  deriving DecidableEq, Repr

/-- Numbers the references `ks` against the visit order, appending first visits.
Returns the extended order and the numbers. -/
def number (G : Doc α) : List Nat → List Nat → Except Refusal (List Nat × List Nat)
  | order, [] => .ok (order, [])
  | order, k :: ks =>
    match pos k order with
    | some i =>
      match number G order ks with
      | .ok (o, ns) => .ok (o, i :: ns)
      | .error e => .error e
    | none =>
      match look G k with
      | none => .error .dangling
      | some _ =>
        match number G (order ++ [k]) ks with
        | .ok (o, ns) => .ok (o, order.length :: ns)
        | .error e => .error e

/-- Processes the queue: the declaration at position `out.length` of `order` is
emitted with its references numbered. -/
def run (G : Doc α) : Nat → List Nat → List (Decl α) → Except Refusal (List (Decl α))
  | 0, _, _ => .error .fuel
  | fuel + 1, order, out =>
    match order[out.length]? with
    | none => .ok out
    | some x =>
      match look G x with
      | none => .error .dangling
      | some d =>
        match number G order d.refs with
        | .error e => .error e
        | .ok (order', ns) => run G fuel order' (out ++ [⟨d.label, ns⟩])

/-- The canonical form of the cone of `r`. -/
def encode (G : Doc α) (r : Nat) : Except Refusal (List (Decl α)) :=
  match look G r with
  | none => .error .dangling
  | some _ => run G (G.length + 1) [r] []

/-! ## Invariants of the walk

`Canon G order x c` says `c` is the declaration in slot `x` with each reference
replaced by its position in `order`. The walk state `(order, out)` keeps `Inv`:
`order` is duplicate-free, starts at the root, holds only reachable declared ids,
`out` is a prefix of the queue's canonical declarations, and every reference of a
processed declaration is already in `order`. -/

/-- `c` is slot `x` with references renumbered by position in `order`. -/
def Canon (G : Doc α) (order : List Nat) (x : Nat) (c : Decl α) : Prop :=
  ∃ d, look G x = some d ∧ c.label = d.label ∧ d.refs.map (pos · order) = c.refs.map some

structure Inv (G : Doc α) (r : Nat) (order : List Nat) (out : List (Decl α)) : Prop where
  nodup : order.Nodup
  root : order[0]? = some r
  reach : ∀ x ∈ order, Reach G r x
  valid : ∀ x ∈ order, (look G x).isSome
  le : out.length ≤ order.length
  canon : ∀ (i x : Nat) (c : Decl α), order[i]? = some x → out[i]? = some c → Canon G order x c
  closed : ∀ (i x : Nat) (d : Decl α), i < out.length → order[i]? = some x → look G x = some d →
    ∀ y ∈ d.refs, y ∈ order

/-- What `number` returns: the old order extended by new, declared, distinct
references, and the numbers are positions in the extended order. -/
theorem number_ok (G : Doc α) : ∀ (ks order o ns : List Nat),
    number G order ks = .ok (o, ns) →
    ∃ new, o = order ++ new ∧ (∀ y ∈ new, y ∈ ks ∧ (look G y).isSome) ∧
      (order.Nodup → o.Nodup) ∧ ks.map (pos · o) = ns.map some ∧ ∀ y ∈ ks, y ∈ o
  | [], order, o, ns, h => by
    simp [number] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨[], by simp, by simp, id, by simp, by simp⟩
  | k :: ks, order, o, ns, h => by
    simp only [number] at h
    split at h
    · rename_i i hi
      split at h
      · rename_i o' ns' hr
        simp at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨new, rfl, hnew, hnd, hmap, hmem⟩ := number_ok G ks order o' ns' hr
        refine ⟨new, rfl, fun y hy => ⟨List.mem_cons_of_mem _ (hnew y hy).1, (hnew y hy).2⟩,
          hnd, ?_, ?_⟩
        · simp only [List.map_cons, hmap]
          rw [pos_append_left _ (pos_mem hi), hi]
        · intro y hy
          rcases List.mem_cons.1 hy with rfl | m
          · exact List.mem_append_left _ (pos_mem hi)
          · exact hmem y m
      · simp at h
    · rename_i hi
      have hk : k ∉ order := by
        intro m
        have := pos_isSome m
        rw [hi] at this
        simp at this
      split at h
      · simp at h
      · rename_i dk hdk
        split at h
        · rename_i o' ns' hr
          simp at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨new, rfl, hnew, hnd, hmap, hmem⟩ := number_ok G ks (order ++ [k]) o' ns' hr
          refine ⟨k :: new, by simp, ?_, ?_, ?_, ?_⟩
          · intro y hy
            rcases List.mem_cons.1 hy with rfl | m
            · exact ⟨List.mem_cons_self, by simp [hdk]⟩
            · exact ⟨List.mem_cons_of_mem _ (hnew y m).1, (hnew y m).2⟩
          · intro hn
            apply hnd
            rw [List.nodup_append]
            refine ⟨hn, by simp, ?_⟩
            intro a ha b hb e
            simp at hb
            subst hb e
            exact hk ha
          · simp only [List.map_cons, hmap]
            rw [pos_append_left _ (by simp), pos_append_new hk]
          · intro y hy
            rcases List.mem_cons.1 hy with rfl | m
            · exact List.mem_append_left _ (by simp)
            · exact hmem y m
        · simp at h

/-- `number` fails only on a reference to an empty slot. -/
theorem number_error (G : Doc α) : ∀ (ks order : List Nat) (e : Refusal),
    number G order ks = .error e → e = .dangling ∧ ∃ k ∈ ks, look G k = none
  | [], order, e, h => by simp [number] at h
  | k :: ks, order, e, h => by
    simp only [number] at h
    split at h
    · split at h
      · simp at h
      · rename_i e' hr
        simp at h
        subst h
        obtain ⟨he, k', hk', hl⟩ := number_error G ks order e' hr
        exact ⟨he, k', List.mem_cons_of_mem _ hk', hl⟩
    · split at h
      · rename_i hl
        simp at h
        exact ⟨h.symm, k, List.mem_cons_self, hl⟩
      · split at h
        · simp at h
        · rename_i e' hr
          simp at h
          subst h
          obtain ⟨he, k', hk', hl⟩ := number_error G ks _ e' hr
          exact ⟨he, k', List.mem_cons_of_mem _ hk', hl⟩

theorem Canon.extend {G : Doc α} {order : List Nat} {x : Nat} {c : Decl α}
    (h : Canon G order x c) (hc : ∀ d, look G x = some d → ∀ y ∈ d.refs, y ∈ order)
    (new : List Nat) : Canon G (order ++ new) x c := by
  obtain ⟨d, hd, hl, hm⟩ := h
  refine ⟨d, hd, hl, ?_⟩
  rw [← hm]
  apply List.map_congr_left
  intro y hy
  exact pos_append_left new (hc d hd y hy)

theorem Inv.init {G : Doc α} {r : Nat} (h : (look G r).isSome) : Inv G r [r] [] where
  nodup := by simp
  root := rfl
  reach := by intro x hx; simp at hx; subst hx; exact .root
  valid := by intro x hx; simp at hx; subst hx; exact h
  le := by simp
  canon := by intro i x c _ hc; simp at hc
  closed := by intro i x d hi; simp at hi

/-- One step of the walk keeps the invariant. -/
theorem Inv.step {G : Doc α} {r : Nat} {order : List Nat} {cs : List (Decl α)}
    {x : Nat} {d : Decl α} {o ns : List Nat}
    (hinv : Inv G r order cs) (hx : order[cs.length]? = some x) (hd : look G x = some d)
    (hn : number G order d.refs = .ok (o, ns)) :
    Inv G r o (cs ++ [⟨d.label, ns⟩]) := by
  obtain ⟨new, rfl, hnew, hnd, hmap, hmem⟩ := number_ok G d.refs order o ns hn
  have hxo : x ∈ order := List.mem_of_getElem? hx
  have hlt : cs.length < order.length := (List.getElem?_eq_some_iff.1 hx).1
  have hpos : 0 < order.length := by
    have := List.getElem?_eq_some_iff.1 hinv.root
    exact this.1
  refine ⟨hnd hinv.nodup, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [List.getElem?_append_left hpos]; exact hinv.root
  · intro y hy
    rcases List.mem_append.1 hy with m | m
    · exact hinv.reach y m
    · exact .step (hinv.reach x hxo) hd (hnew y m).1
  · intro y hy
    rcases List.mem_append.1 hy with m | m
    · exact hinv.valid y m
    · exact (hnew y m).2
  · simp; omega
  · intro i z c hz hc
    by_cases hi : i < cs.length
    · rw [List.getElem?_append_left hi] at hc
      have hio : i < order.length := by omega
      rw [List.getElem?_append_left hio] at hz
      exact (hinv.canon i z c hz hc).extend
        (fun e he => hinv.closed i z e hi hz he) new
    · have hic : i < (cs ++ [(⟨d.label, ns⟩ : Decl α)]).length := (List.getElem?_eq_some_iff.1 hc).1
      simp at hic
      have hieq : i = cs.length := by omega
      subst hieq
      rw [List.getElem?_append_right (Nat.le_refl _)] at hc
      simp at hc
      subst hc
      rw [List.getElem?_append_left hlt] at hz
      rw [hx] at hz
      cases hz
      exact ⟨d, hd, rfl, hmap⟩
  · intro i z e hi hz he y hy
    simp at hi
    by_cases hi' : i < cs.length
    · have hio : i < order.length := by omega
      rw [List.getElem?_append_left hio] at hz
      exact List.mem_append_left _ (hinv.closed i z e hi' hz he y hy)
    · have hieq : i = cs.length := by omega
      subst hieq
      rw [List.getElem?_append_left hlt, hx] at hz
      cases hz
      rw [hd] at he
      cases he
      exact hmem y hy

/-- A finished walk satisfies the invariant with every queued id processed. -/
theorem run_ok {G : Doc α} {r : Nat} : ∀ (fuel : Nat) (order : List Nat) (cs c : List (Decl α)),
    Inv G r order cs → run G fuel order cs = .ok c →
    ∃ o, Inv G r o c ∧ c.length = o.length
  | 0, _, _, _, _, h => by simp [run] at h
  | fuel + 1, order, cs, c, hinv, h => by
    simp only [run] at h
    split at h
    · rename_i hnone
      simp at h
      subst h
      have : order.length ≤ cs.length := by
        rcases Nat.lt_or_ge cs.length order.length with hl | hl
        · rw [List.getElem?_eq_getElem hl] at hnone; simp at hnone
        · exact hl
      exact ⟨order, hinv, Nat.le_antisymm hinv.le this⟩
    · rename_i x hx
      split at h
      · simp at h
      · rename_i d hd
        split at h
        · simp at h
        · rename_i o ns hn
          exact run_ok fuel o _ c (hinv.step hx hd hn) h

/-- When every queued id is processed, the queue holds every reachable id. -/
theorem Inv.complete {G : Doc α} {r : Nat} {o : List Nat} {c : List (Decl α)}
    (hinv : Inv G r o c) (hl : c.length = o.length) : ∀ {x}, Reach G r x → x ∈ o := by
  intro x hx
  induction hx with
  | root => exact List.mem_of_getElem? hinv.root
  | @step x y d _ hd hy ih =>
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 ih
    have : i < o.length := (List.getElem?_eq_some_iff.1 hi).1
    exact hinv.closed i x d (by omega) hi hd y hy

/-- A walk that refuses has met a reachable empty slot. -/
theorem run_error {G : Doc α} {r : Nat} : ∀ (fuel : Nat) (order : List Nat) (cs : List (Decl α)),
    Inv G r order cs → run G fuel order cs = .error .dangling →
    ∃ x, Reach G r x ∧ look G x = none
  | 0, _, _, _, h => by simp [run] at h
  | fuel + 1, order, cs, hinv, h => by
    simp only [run] at h
    split at h
    · simp at h
    · rename_i x hx
      have hxo : x ∈ order := List.mem_of_getElem? hx
      split at h
      · rename_i hd
        have := hinv.valid x hxo
        rw [hd] at this
        simp at this
      · rename_i d hd
        split at h
        · rename_i e hn
          obtain ⟨_, k, hk, hl⟩ := number_error G d.refs order e hn
          exact ⟨k, .step (hinv.reach x hxo) hd hk, hl⟩
        · rename_i o ns hn
          exact run_error fuel o _ (hinv.step hx hd hn) h

/-- With more steps than any admissible queue can hold, the walk does not run out. -/
theorem run_ne_fuel {G : Doc α} {r : Nat} (B : Nat)
    (hB : ∀ l : List Nat, l.Nodup → (∀ x ∈ l, Reach G r x ∧ (look G x).isSome) → l.length ≤ B) :
    ∀ (fuel : Nat) (order : List Nat) (cs : List (Decl α)), Inv G r order cs →
    B < fuel + cs.length → run G fuel order cs ≠ .error .fuel
  | 0, order, cs, hinv, hlt, _ => by
    have := hB order hinv.nodup (fun x hx => ⟨hinv.reach x hx, hinv.valid x hx⟩)
    have := hinv.le
    omega
  | fuel + 1, order, cs, hinv, hlt, h => by
    simp only [run] at h
    split at h
    · simp at h
    · rename_i x hx
      split at h
      · simp at h
      · rename_i d hd
        split at h
        · rename_i e hn
          obtain ⟨he, _⟩ := number_error G d.refs order e hn
          simp at h
          rw [he] at h
          cases h
        · rename_i o ns hn
          refine run_ne_fuel B hB fuel o _ (hinv.step hx hd hn) ?_ h
          simp
          omega

/-- More steps never change a result that did not run out. -/
theorem run_mono {G : Doc α} : ∀ (n k : Nat) (order : List Nat) (cs : List (Decl α)),
    run G n order cs ≠ .error .fuel → run G (n + k) order cs = run G n order cs
  | 0, _, _, _, h => by simp [run] at h
  | n + 1, k, order, cs, h => by
    rw [Nat.add_right_comm]
    simp only [run] at h ⊢
    split
    · rfl
    · rename_i x hx
      simp only [hx] at h
      split
      · rfl
      · rename_i d hd
        simp only [hd] at h
        split
        · rfl
        · rename_i o ns hn
          simp only [hn] at h
          exact run_mono n k o _ h

theorem run_fuel_eq {G : Doc α} {n m : Nat} {order : List Nat} {cs : List (Decl α)}
    (hn : run G n order cs ≠ .error .fuel) (hm : run G m order cs ≠ .error .fuel) :
    run G n order cs = run G m order cs := by
  rcases Nat.le_total n m with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (run_mono n k order cs hn).symm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact run_mono m k order cs hm

/-! ## H9 on the model: the walked set is the reachable closure -/

/-- What a successful encoding is: the visit order holds exactly the reachable ids,
each declared, without repetition, root first, and the `i`-th canonical
declaration is the `i`-th visited slot renumbered. -/
theorem encode_ok_spec {G : Doc α} {r : Nat} {c : List (Decl α)} (h : encode G r = .ok c) :
    ∃ o : List Nat, o.Nodup ∧ o.length = c.length ∧ o[0]? = some r ∧
      (∀ x, x ∈ o ↔ Reach G r x) ∧ (∀ x ∈ o, (look G x).isSome) ∧
      ∀ (i x : Nat) (cn : Decl α), o[i]? = some x → c[i]? = some cn → Canon G o x cn := by
  unfold encode at h
  split at h
  · simp at h
  · rename_i d hd
    obtain ⟨o, hinv, hl⟩ := run_ok _ _ _ _ (Inv.init (by simp [hd])) h
    exact ⟨o, hinv.nodup, hl.symm, hinv.root,
      fun x => ⟨hinv.reach x, hinv.complete hl⟩, hinv.valid, hinv.canon⟩

theorem encode_ne_fuel (G : Doc α) (r : Nat) : encode G r ≠ .error .fuel := by
  unfold encode
  split
  · simp
  · rename_i d hd
    refine run_ne_fuel G.length ?_ _ _ _ (Inv.init (by simp [hd])) (by simp)
    intro l hn hl
    exact nodup_bounded_length _ l hn (fun x hx => look_isSome_lt (hl x hx).2)

/-- H9 (model). The encoder refuses exactly when the cone is not closed: some
reachable reference names an empty slot. -/
theorem encode_refuses_iff (G : Doc α) (r : Nat) :
    (∃ c, encode G r = .ok c) ↔ ∀ x, Reach G r x → (look G x).isSome := by
  constructor
  · rintro ⟨c, h⟩ x hx
    obtain ⟨o, -, -, -, hmem, hvalid, -⟩ := encode_ok_spec h
    exact hvalid x ((hmem x).2 hx)
  · intro hall
    cases he : encode G r with
    | ok c => exact ⟨c, rfl⟩
    | error e =>
      exfalso
      cases e with
      | fuel => exact encode_ne_fuel G r he
      | dangling =>
        unfold encode at he
        split at he
        · rename_i hr
          have := hall r .root
          rw [hr] at this
          simp at this
        · rename_i d hd
          obtain ⟨x, hx, hl⟩ := run_error _ _ _ (Inv.init (by simp [hd])) he
          have := hall x hx
          rw [hl] at this
          simp at this

/-! ## H1 and H2: isomorphic cones encode alike -/

theorem nodup_map_on (f : Nat → Nat) : ∀ {l : List Nat},
    (∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) → l.Nodup → (l.map f).Nodup
  | [], _, _ => by simp
  | x :: xs, hi, hn => by
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, nodup_map_on f (fun a ha b hb => hi a (List.mem_cons_of_mem _ ha) b
      (List.mem_cons_of_mem _ hb)) (List.nodup_cons.1 hn).2⟩
    intro hm
    obtain ⟨y, hy, he⟩ := List.mem_map.1 hm
    have := hi y (List.mem_cons_of_mem _ hy) x List.mem_cons_self he
    subst this
    exact (List.nodup_cons.1 hn).1 hy

/-- `number` with ids renamed, as a function of its result. -/
def renameOrder (f : Nat → Nat) : Except Refusal (List Nat × List Nat) →
    Except Refusal (List Nat × List Nat)
  | .ok (o, ns) => .ok (o.map f, ns)
  | .error e => .error e

theorem number_map {G G' : Doc α} {r r' : Nat} {f : Nat → Nat} (h : Iso G r G' r' f) :
    ∀ (ks order : List Nat), (∀ x ∈ order, Reach G r x) → (∀ k ∈ ks, Reach G r k) →
    number G' (order.map f) (ks.map f) = renameOrder f (number G order ks)
  | [], order, _, _ => by simp [number, renameOrder]
  | k :: ks, order, ho, hk => by
    have hkr : Reach G r k := hk k List.mem_cons_self
    have hks : ∀ k ∈ ks, Reach G r k := fun k m => hk k (List.mem_cons_of_mem _ m)
    have hp : pos (f k) (order.map f) = pos k order :=
      pos_map f (fun x hx e => h.inj x k (ho x hx) hkr e)
    simp only [List.map_cons, number, hp]
    cases hpk : pos k order with
    | some i =>
      simp only
      rw [number_map h ks order ho hks]
      cases number G order ks with
      | ok p => obtain ⟨o, ns⟩ := p; simp [renameOrder]
      | error e => simp [renameOrder]
    | none =>
      simp only
      have hl := h.slot k hkr
      cases hlk : look G k with
      | none => rw [hlk] at hl; simp [hl, renameOrder]
      | some dk =>
        rw [hlk] at hl
        simp only [hl, Option.map_some]
        have ho' : ∀ x ∈ order ++ [k], Reach G r x := by
          intro x hx
          rcases List.mem_append.1 hx with m | m
          · exact ho x m
          · simp at m; subst m; exact hkr
        have := number_map h ks (order ++ [k]) ho' hks
        rw [List.map_append, List.map_cons, List.map_nil] at this
        rw [this, List.length_map]
        cases number G (order ++ [k]) ks with
        | ok p => obtain ⟨o, ns⟩ := p; simp [renameOrder]
        | error e => simp [renameOrder]

theorem run_map {G G' : Doc α} {r r' : Nat} {f : Nat → Nat} (h : Iso G r G' r' f) :
    ∀ (fuel : Nat) (order : List Nat) (cs : List (Decl α)), (∀ x ∈ order, Reach G r x) →
    run G' fuel (order.map f) cs = run G fuel order cs
  | 0, _, _, _ => by simp [run]
  | fuel + 1, order, cs, ho => by
    simp only [run, List.getElem?_map]
    cases hx : order[cs.length]? with
    | none => simp
    | some x =>
      have hxr : Reach G r x := ho x (List.mem_of_getElem? hx)
      simp only [Option.map_some]
      have hl := h.slot x hxr
      cases hlx : look G x with
      | none => rw [hlx] at hl; simp [hl]
      | some d =>
        rw [hlx] at hl
        simp only [hl, Option.map_some, relabel]
        have hrefs : ∀ k ∈ d.refs, Reach G r k := fun k m => .step hxr hlx m
        rw [number_map h d.refs order ho hrefs]
        cases hn : number G order d.refs with
        | error e => simp [renameOrder]
        | ok p =>
          obtain ⟨o, ns⟩ := p
          simp only [renameOrder]
          obtain ⟨new, rfl, hnew, -, -, -⟩ := number_ok G d.refs order o ns hn
          apply run_map h fuel
          intro y hy
          rcases List.mem_append.1 hy with m | m
          · exact ho y m
          · exact .step hxr hlx (hnew y m).1

/-- H1, isomorphism implies equal encoding: if the reachable parts are isomorphic
as rooted graphs with labelled nodes and ordered references, the encodings are
equal, refusals included. Cycles and sharing are allowed. -/
theorem encode_iso {G G' : Doc α} {r r' : Nat} {f : Nat → Nat} (h : Iso G r G' r' f) :
    encode G r = encode G' r' := by
  have hroot := h.slot r .root
  rw [h.root] at hroot
  unfold encode
  cases hr : look G r with
  | none => rw [hr] at hroot; simp [hroot]
  | some d =>
    rw [hr] at hroot
    simp only [hroot, Option.map_some]
    have hmap := run_map h (G'.length + 1) [r] [] (by intro x hx; simp at hx; subst hx; exact .root)
    simp only [List.map_cons, List.map_nil, h.root] at hmap
    rw [hmap]
    have hinv : Inv G r [r] [] := Inv.init (by simp [hr])
    apply run_fuel_eq
    · refine run_ne_fuel G.length ?_ _ _ _ hinv (by simp)
      intro l hn hl
      exact nodup_bounded_length _ l hn (fun x hx => look_isSome_lt (hl x hx).2)
    · refine run_ne_fuel G'.length ?_ _ _ _ hinv (by simp)
      intro l hn hl
      have hn' : (l.map f).Nodup :=
        nodup_map_on f (fun x hx y hy e => h.inj x y (hl x hx).1 (hl y hy).1 e) hn
      have hb : ∀ y ∈ l.map f, y < G'.length := by
        intro y hy
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
        apply look_isSome_lt
        rw [h.slot x (hl x hx).1]
        have := (hl x hx).2
        cases hgx : look G x with
        | none => rw [hgx] at this; simp at this
        | some _ => simp
      have := nodup_bounded_length _ _ hn' hb
      simpa using this

theorem relabel_id (d : Decl α) : relabel id d = d := by
  cases d; simp [relabel]

/-- H2, locality: slots outside the reachable part, empty or not, do not change
the encoding. -/
theorem encode_congr {G G' : Doc α} {r : Nat} (h : ∀ x, Reach G r x → look G' x = look G x) :
    encode G r = encode G' r :=
  encode_iso (f := id) ⟨rfl, fun _ _ _ _ e => e, fun x hx => by
    simp only [id, h x hx]
    cases look G x <;> simp [relabel_id]⟩

/-- H2, renumbering: moving declarations to other slots by an injective renaming
`σ`, references renamed alike, does not change the encoding. Declaration order
and id numbering are instances. -/
theorem encode_rename {G G' : Doc α} (σ : Nat → Nat) (hσ : ∀ x y, σ x = σ y → x = y)
    (h : ∀ x, look G' (σ x) = (look G x).map (relabel σ)) (r : Nat) :
    encode G r = encode G' (σ r) :=
  encode_iso (f := σ) ⟨rfl, fun x y _ _ e => hσ x y e, fun x _ => h x⟩

/-! ## H1, converse: equal encodings give an isomorphism -/

theorem refs_of_pos {o o' : List Nat} {f : Nat → Nat}
    (hf : ∀ y j, pos y o = some j → o'[j]? = some (f y)) :
    ∀ (l l' : List Nat), l.map (pos · o) = l'.map (pos · o') → (∀ y ∈ l, y ∈ o) →
    l' = l.map f
  | [], [], _, _ => rfl
  | [], _ :: _, he, _ => by simp at he
  | _ :: _, [], he, _ => by simp at he
  | y :: ys, y' :: ys', he, hm => by
    simp only [List.map_cons, List.cons.injEq] at he
    obtain ⟨j, hj⟩ : ∃ j, pos y o = some j := Option.isSome_iff_exists.1 (pos_isSome (hm y List.mem_cons_self))
    have h1 := hf y j hj
    rw [hj] at he
    have h2 := pos_get he.1.symm
    rw [h1] at h2
    cases h2
    rw [refs_of_pos hf ys ys' he.2 (fun z m => hm z (List.mem_cons_of_mem _ m))]
    rfl

/-- H1, equal encoding implies isomorphism. -/
theorem iso_of_encode {G G' : Doc α} {r r' : Nat} {c : List (Decl α)}
    (h : encode G r = .ok c) (h' : encode G' r' = .ok c) : ∃ f, Iso G r G' r' f := by
  obtain ⟨o, hn, hl, h0, hmem, hval, hcan⟩ := encode_ok_spec h
  obtain ⟨o', hn', hl', h0', hmem', hval', hcan'⟩ := encode_ok_spec h'
  let f : Nat → Nat := fun x => match pos x o with
    | some i => (o'[i]?).getD 0
    | none => 0
  have hf : ∀ y j, pos y o = some j → o'[j]? = some (f y) := by
    intro y j hj
    have hj' : j < o'.length := by have := pos_lt hj; omega
    simp only [f, hj]
    rw [List.getElem?_eq_getElem hj']
    rfl
  refine ⟨f, ?_, ?_, ?_⟩
  · have := hf r 0 (pos_of_get hn h0)
    rw [h0'] at this
    exact (Option.some.inj this).symm
  · intro x y hx hy e
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (pos_isSome ((hmem x).2 hx))
    obtain ⟨j, hj⟩ := Option.isSome_iff_exists.1 (pos_isSome ((hmem y).2 hy))
    have a := hf x i hi
    have b := hf y j hj
    rw [e] at a
    have hij := nodup_get_inj hn' a b
    subst hij
    have := pos_get hi
    rw [pos_get hj] at this
    exact (Option.some.inj this).symm
  · intro x hx
    obtain ⟨i, hi⟩ := Option.isSome_iff_exists.1 (pos_isSome ((hmem x).2 hx))
    have hic : i < c.length := by have := pos_lt hi; omega
    obtain ⟨d, hd, hlab, hm⟩ := hcan i x c[i] (pos_get hi) (List.getElem?_eq_getElem hic)
    obtain ⟨d', hd', hlab', hm'⟩ := hcan' i (f x) c[i] (hf x i hi) (List.getElem?_eq_getElem hic)
    rw [hd, hd']
    simp only [Option.map_some, Option.some.injEq]
    have hrefs : d'.refs = d.refs.map f := by
      apply refs_of_pos hf d.refs d'.refs (by rw [hm, hm'])
      intro y hy
      exact (hmem y).2 (.step hx hd hy)
    cases d; cases d'
    simp_all [relabel]

/-- H1, canonicity: for a closed cone, another cone has the same encoding exactly
when its reachable part is isomorphic. -/
theorem canonicity {G G' : Doc α} {r r' : Nat} {c : List (Decl α)} (h : encode G r = .ok c) :
    encode G' r' = .ok c ↔ ∃ f, Iso G r G' r' f :=
  ⟨fun h' => iso_of_encode h h', fun ⟨_, hf⟩ => (encode_iso hf) ▸ h⟩

/-! ## A call-by-id language

A declaration's label is its body. `call j a` evaluates `a` and calls the `j`-th
reference of the enclosing declaration with the result. Every function takes one
integer. `eval` is total: each call spends one unit of fuel, and running out
gives `none`, as does a call through a missing reference or an empty slot. -/

inductive Tm where
  | lit : Int → Tm
  | arg : Tm
  | add : Tm → Tm → Tm
  | sub : Tm → Tm → Tm
  /-- `ite c t e` is `t` when `c` is nonzero, else `e`. -/
  | ite : Tm → Tm → Tm → Tm
  | call : Nat → Tm → Tm
  deriving DecidableEq, Repr

def eval (G : Doc Tm) : Nat → List Nat → Tm → Int → Option Int
  | _, _, .lit k, _ => some k
  | _, _, .arg, v => some v
  | n, rs, .add a b, v => (eval G n rs a v).bind fun x => (eval G n rs b v).map (x + ·)
  | n, rs, .sub a b, v => (eval G n rs a v).bind fun x => (eval G n rs b v).map (x - ·)
  | n, rs, .ite c t e, v =>
    (eval G n rs c v).bind fun x => if x ≠ 0 then eval G n rs t v else eval G n rs e v
  | 0, _, .call _ _, _ => none
  | n + 1, rs, .call j a, v =>
    (eval G (n + 1) rs a v).bind fun w =>
      (rs[j]?).bind fun y => (look G y).bind fun d => eval G n d.refs d.label w
termination_by n _ t _ => (n, sizeOf t)

/-- The result of running declaration `x` on `v` with `n` units of fuel. -/
def root (G : Doc Tm) (x : Nat) (n : Nat) (v : Int) : Option Int :=
  (look G x).bind fun d => eval G n d.refs d.label v

/-- A relation lifted to lists position by position. -/
def Rel2 (R : Nat → Nat → Prop) : List Nat → List Nat → Prop
  | [], [] => True
  | a :: as, b :: bs => R a b ∧ Rel2 R as bs
  | _, _ => False

theorem Rel2.get {R : Nat → Nat → Prop} : ∀ {l l' : List Nat}, Rel2 R l l' → ∀ (j : Nat),
    (l[j]? = none ∧ l'[j]? = none) ∨ ∃ y y', l[j]? = some y ∧ l'[j]? = some y' ∧ R y y'
  | [], [], _, j => by simp
  | [], _ :: _, h, _ => by simp [Rel2] at h
  | _ :: _, [], h, _ => by simp [Rel2] at h
  | a :: as, b :: bs, h, 0 => by simp [Rel2] at h; simp [h.1]
  | a :: as, b :: bs, h, j + 1 => by
    simp [Rel2] at h
    simpa using Rel2.get h.2 j

/-- `R` is a bisimulation between the declarations of `G` and `G'`: related ids
are both empty, or both declared with equal labels and related references. -/
def Bisim (G G' : Doc α) (R : Nat → Nat → Prop) : Prop :=
  ∀ x x', R x x' → match look G x, look G' x' with
    | none, none => True
    | some d, some d' => d.label = d'.label ∧ Rel2 R d.refs d'.refs
    | _, _ => False

theorem eval_bisim {G G' : Doc Tm} {R : Nat → Nat → Prop} (hb : Bisim G G' R) :
    ∀ (n : Nat) (t : Tm) (rs rs' : List Nat) (v : Int), Rel2 R rs rs' →
    eval G n rs t v = eval G' n rs' t v := by
  intro n
  induction n with
  | zero =>
    intro t
    induction t with
    | lit k => intros; simp [eval]
    | arg => intros; simp [eval]
    | add a b iha ihb => intro rs rs' v h; simp [eval, iha rs rs' v h, ihb rs rs' v h]
    | sub a b iha ihb => intro rs rs' v h; simp [eval, iha rs rs' v h, ihb rs rs' v h]
    | ite c t e ihc iht ihe =>
      intro rs rs' v h; simp [eval, ihc rs rs' v h, iht rs rs' v h, ihe rs rs' v h]
    | call j a _ => intros; simp [eval]
  | succ n ihn =>
    intro t
    induction t with
    | lit k => intros; simp [eval]
    | arg => intros; simp [eval]
    | add a b iha ihb => intro rs rs' v h; simp [eval, iha rs rs' v h, ihb rs rs' v h]
    | sub a b iha ihb => intro rs rs' v h; simp [eval, iha rs rs' v h, ihb rs rs' v h]
    | ite c t e ihc iht ihe =>
      intro rs rs' v h; simp [eval, ihc rs rs' v h, iht rs rs' v h, ihe rs rs' v h]
    | call j a iha =>
      intro rs rs' v h
      simp only [eval, iha rs rs' v h]
      congr 1
      funext w
      rcases Rel2.get h j with ⟨h1, h2⟩ | ⟨y, y', h1, h2, hy⟩
      · simp [h1, h2]
      · simp only [h1, h2, Option.bind_some]
        have := hb y y' hy
        cases hly : look G y with
        | none =>
          cases hly' : look G' y' with
          | none => rfl
          | some d' => rw [hly, hly'] at this; exact False.elim this
        | some d =>
          cases hly' : look G' y' with
          | none => rw [hly, hly'] at this; exact False.elim this
          | some d' =>
            rw [hly, hly'] at this
            obtain ⟨hlab, hrel⟩ := this
            simp only [Option.bind_some]
            rw [hlab]
            exact ihn d'.label d.refs d'.refs w hrel

theorem root_bisim {G G' : Doc Tm} {R : Nat → Nat → Prop} (hb : Bisim G G' R) {x x' : Nat}
    (hx : R x x') : ∀ n v, root G x n v = root G' x' n v := by
  intro n v
  have := hb x x' hx
  unfold root
  cases hl : look G x with
  | none =>
    cases hl' : look G' x' with
    | none => rfl
    | some d' => rw [hl, hl'] at this; exact False.elim this
  | some d =>
    cases hl' : look G' x' with
    | none => rw [hl, hl'] at this; exact False.elim this
    | some d' =>
      rw [hl, hl'] at this
      obtain ⟨hlab, hrel⟩ := this
      simp only [Option.bind_some]
      rw [hlab]
      exact eval_bisim hb n d'.label d.refs d'.refs v hrel

theorem rel2_map {R : Nat → Nat → Prop} {f : Nat → Nat} :
    ∀ {l : List Nat}, (∀ y ∈ l, R y (f y)) → Rel2 R l (l.map f)
  | [], _ => trivial
  | y :: _, h => ⟨h y List.mem_cons_self, rel2_map (fun z m => h z (List.mem_cons_of_mem _ m))⟩

theorem Iso.bisim {G G' : Doc α} {r r' : Nat} {f : Nat → Nat} (h : Iso G r G' r' f) :
    Bisim G G' (fun x x' => Reach G r x ∧ x' = f x) := by
  rintro x x' ⟨hx, rfl⟩
  rw [h.slot x hx]
  cases hl : look G x with
  | none => simp
  | some d =>
    show d.label = (relabel f d).label ∧ Rel2 _ d.refs (relabel f d).refs
    exact ⟨rfl, rel2_map (fun y hy => ⟨.step hx hl hy, rfl⟩)⟩

/-- H3, soundness: equal encodings imply observational equivalence of the roots,
for every input and every fuel. -/
theorem soundness {G G' : Doc Tm} {r r' : Nat} {c : List (Decl Tm)}
    (h : encode G r = .ok c) (h' : encode G' r' = .ok c) :
    ∀ n v, root G r n v = root G' r' n v := by
  obtain ⟨f, hf⟩ := iso_of_encode h h'
  exact root_bisim hf.bisim ⟨.root, hf.root.symm⟩

/-- H9 (model), semantic side: a run of `r` reads only reachable slots. -/
theorem root_congr {G G' : Doc Tm} {r : Nat} (h : ∀ x, Reach G r x → look G' x = look G x) :
    ∀ n v, root G r n v = root G' r n v := by
  have hb : Bisim G G' (fun x x' => Reach G r x ∧ x' = x) := by
    rintro x x' ⟨hx, hxx⟩
    rw [hxx, h x hx]
    cases hl : look G x with
    | none => simp
    | some d =>
      show d.label = d.label ∧ Rel2 _ d.refs d.refs
      refine ⟨rfl, ?_⟩
      have := rel2_map (R := fun x x' => Reach G r x ∧ x' = x) (f := id) (l := d.refs)
        (fun y hy => ⟨.step hx hl hy, rfl⟩)
      simpa using this
  exact root_bisim hb ⟨.root, rfl⟩

/-- H9 (model): when the encoder returns, the slots it walked contain every slot
the semantics of the root can read, so any document agreeing on the walked slots
runs the root identically. -/
theorem walked_covers_semantics {G : Doc Tm} {r : Nat} {c : List (Decl Tm)}
    (h : encode G r = .ok c) : ∃ o : List Nat, (∀ x, x ∈ o ↔ Reach G r x) ∧
      ∀ G' : Doc Tm, (∀ x ∈ o, look G' x = look G x) → ∀ n v, root G' r n v = root G r n v := by
  obtain ⟨o, -, -, -, hmem, -, -⟩ := encode_ok_spec h
  exact ⟨o, hmem, fun G' hG' n v =>
    (root_congr (fun x hx => hG' x ((hmem x).2 hx)) n v).symm⟩

/-! ## H6: a bisimulation quotient before encoding

The canonical graph `c` (nodes `0 … c.length - 1`) is partitioned by Moore
refinement: a node's class is the least node with the same label and the same
classes of references. The quotient keeps one declaration per class, at the
class's least node. `qencode` encodes the quotient from the root's class, after
checking that the partition is stable. Soundness rests on that check alone;
`classes_stable` shows it always passes. -/

/-- The first index of `s` in a list (its length if absent). -/
def firstIdx {β : Type} [DecidableEq β] (s : β) : List β → Nat
  | [] => 0
  | x :: xs => if x = s then 0 else firstIdx s xs + 1

/-- One refinement round. -/
def refine [DecidableEq α] (c : List (Decl α)) (cls : List Nat) : List Nat :=
  let sig := c.map fun d => (d.label, d.refs.map fun j => cls.getD j 0)
  sig.map fun s => firstIdx s sig

/-- `c.length + 1` rounds from the one-class partition. -/
def classes [DecidableEq α] (c : List (Decl α)) : List Nat :=
  (List.range (c.length + 1)).foldl (fun cls _ => refine c cls) (c.map fun _ => 0)

/-- One declaration per class, at the class's least node. -/
def quotient (c : List (Decl α)) (cls : List Nat) : Doc α :=
  (List.range c.length).map fun k =>
    if cls.getD k 0 = k then (c[k]?).map fun d => ⟨d.label, d.refs.map fun j => cls.getD j 0⟩
    else none

/-- Every node's declaration, references mapped to classes, is its class's declaration. -/
def stable [DecidableEq α] (c : List (Decl α)) (cls : List Nat) : Bool :=
  (List.range c.length).all fun i =>
    decide ((c[i]?).map (fun d => (⟨d.label, d.refs.map fun j => cls.getD j 0⟩ : Decl α)) =
      look (quotient c cls) (cls.getD i 0))

/-- The canonical form of the bisimulation quotient of the cone of `r`. The
`fuel` branch is unreachable for closed cones (`qencode_total`). -/
def qencode [DecidableEq α] (G : Doc α) (r : Nat) : Except Refusal (List (Decl α)) :=
  match encode G r with
  | .error e => .error e
  | .ok c =>
    if stable c (classes c) then encode (quotient c (classes c)) ((classes c).getD 0 0)
    else .error .fuel

theorem look_map_some (c : List (Decl α)) (i : Nat) : look (c.map some) i = c[i]? := by
  unfold look
  rw [List.getElem?_map]
  cases c[i]? <;> rfl

/-- The cone and its canonical graph are bisimilar through the visit order. -/
theorem encode_bisim_canon {G : Doc α} {r : Nat} {c : List (Decl α)} (h : encode G r = .ok c) :
    ∃ o : List Nat, o[0]? = some r ∧ (∀ d ∈ c, ∀ j ∈ d.refs, j < c.length) ∧
      Bisim G (c.map some) (fun x i => Reach G r x ∧ o[i]? = some x) := by
  obtain ⟨o, hn, hl, h0, hmem, hval, hcan⟩ := encode_ok_spec h
  have rel : ∀ (l l' : List Nat), l.map (pos · o) = l'.map some → (∀ y ∈ l, Reach G r y) →
      Rel2 (fun x i => Reach G r x ∧ o[i]? = some x) l l' := by
    intro l
    induction l with
    | nil => intro l' he _; cases l' <;> simp_all [Rel2]
    | cons y ys ih =>
      intro l' he hr
      cases l' with
      | nil => simp at he
      | cons j js =>
        simp only [List.map_cons, List.cons.injEq] at he
        exact ⟨⟨hr y List.mem_cons_self, pos_get he.1⟩,
          ih js he.2 (fun z m => hr z (List.mem_cons_of_mem _ m))⟩
  refine ⟨o, h0, ?_, ?_⟩
  · intro d hd j hj
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hd
    have hio : i < o.length := by have := (List.getElem?_eq_some_iff.1 hi).1; omega
    obtain ⟨x, hx⟩ : ∃ x, o[i]? = some x := ⟨o[i], List.getElem?_eq_getElem hio⟩
    obtain ⟨e, -, -, hm⟩ := hcan i x d hx hi
    have : some j ∈ d.refs.map some := List.mem_map_of_mem hj
    rw [← hm] at this
    obtain ⟨y, -, hy⟩ := List.mem_map.1 this
    have := pos_lt hy
    omega
  · rintro x i ⟨hx, hi⟩
    rw [look_map_some]
    have hio : i < c.length := by have := (List.getElem?_eq_some_iff.1 hi).1; omega
    obtain ⟨d, hd, hlab, hm⟩ := hcan i x c[i] hi (List.getElem?_eq_getElem hio)
    rw [hd, List.getElem?_eq_getElem hio]
    exact ⟨hlab.symm, rel d.refs c[i].refs hm (fun y hy => .step hx hd hy)⟩

/-- A stable partition is a bisimulation between the canonical graph and its quotient. -/
theorem stable_bisim {c : List (Decl α)} {cls : List Nat} [DecidableEq α]
    (hs : stable c cls = true) (hr : ∀ d ∈ c, ∀ j ∈ d.refs, j < c.length) :
    Bisim (c.map some) (quotient c cls) (fun i k => i < c.length ∧ cls.getD i 0 = k) := by
  rintro i k ⟨hi, rfl⟩
  rw [look_map_some]
  have := List.all_eq_true.1 hs i (List.mem_range.2 hi)
  simp only [decide_eq_true_eq] at this
  rw [← this, List.getElem?_eq_getElem hi]
  show c[i].label = c[i].label ∧ Rel2 _ c[i].refs (c[i].refs.map fun j => cls.getD j 0)
  exact ⟨rfl, rel2_map (fun j hj => ⟨hr _ (List.getElem_mem hi) j hj, rfl⟩)⟩

/-- H6, the quotient digest is sound: equal quotient encodings imply observational
equivalence of the roots. Recursion and other cycles are allowed. -/
theorem qencode_sound {G G' : Doc Tm} {r r' : Nat} {q : List (Decl Tm)}
    (h : qencode G r = .ok q) (h' : qencode G' r' = .ok q) :
    ∀ n v, root G r n v = root G' r' n v := by
  have side : ∀ {G : Doc Tm} {r : Nat}, qencode G r = .ok q →
      ∃ (Q : Doc Tm) (k : Nat), encode Q k = .ok q ∧ ∀ n v, root G r n v = root Q k n v := by
    intro G r h
    unfold qencode at h
    cases he : encode G r with
    | error e => rw [he] at h; simp at h
    | ok c =>
      rw [he] at h
      simp only at h
      split at h
      · rename_i hs
        refine ⟨quotient c (classes c), (classes c).getD 0 0, h, ?_⟩
        obtain ⟨o, h0, hr, hb⟩ := encode_bisim_canon he
        have h0c : 0 < c.length := by
          obtain ⟨o', -, hl', h0', -⟩ := encode_ok_spec he
          have := (List.getElem?_eq_some_iff.1 h0').1
          omega
        intro n v
        rw [root_bisim hb ⟨.root, h0⟩ n v]
        exact root_bisim (stable_bisim hs hr) ⟨h0c, rfl⟩ n v
      · simp at h
  obtain ⟨Q, k, hq, hG⟩ := side h
  obtain ⟨Q', k', hq', hG'⟩ := side h'
  intro n v
  rw [hG n v, hG' n v]
  exact soundness hq hq' n v

/-- H6: the quotient encoding is a function of the encoding, hence at least as
coarse; with `encode_incomplete` it is strictly coarser. -/
theorem qencode_coarser [DecidableEq α] {G G' : Doc α} {r r' : Nat}
    (h : encode G r = encode G' r') : qencode G r = qencode G' r' := by
  unfold qencode
  rw [h]

/-! ## H6: the quotient encoding is complete for bisimilarity

Bisimilar roots have equal quotient encodings. The route: a stable quotient is
minimal (bisimilar reachable classes coincide, since refinement never separates
bisimilar nodes), and two minimal graphs with bisimilar roots are isomorphic, so
H1 applies. Stability always holds (`classes_stable`, below). -/

theorem Bisim.cases {G G' : Doc α} {R : Nat → Nat → Prop} (hb : Bisim G G' R) {x x' : Nat}
    (h : R x x') : (look G x = none ∧ look G' x' = none) ∨
      ∃ d d', look G x = some d ∧ look G' x' = some d' ∧ d.label = d'.label ∧
        Rel2 R d.refs d'.refs := by
  have := hb x x' h
  cases hl : look G x with
  | none =>
    cases hl' : look G' x' with
    | none => exact Or.inl ⟨rfl, rfl⟩
    | some _ => rw [hl, hl'] at this; exact False.elim this
  | some d =>
    cases hl' : look G' x' with
    | none => rw [hl, hl'] at this; exact False.elim this
    | some d' => rw [hl, hl'] at this; exact Or.inr ⟨d, d', rfl, rfl, this⟩

theorem Bisim.intro {G G' : Doc α} {R : Nat → Nat → Prop}
    (h : ∀ x x', R x x' → (look G x = none ∧ look G' x' = none) ∨
      ∃ d d', look G x = some d ∧ look G' x' = some d' ∧ d.label = d'.label ∧
        Rel2 R d.refs d'.refs) : Bisim G G' R := by
  intro x x' hx
  rcases h x x' hx with ⟨h1, h2⟩ | ⟨d, d', h1, h2, h3, h4⟩
  · rw [h1, h2]; trivial
  · rw [h1, h2]; exact ⟨h3, h4⟩

theorem rel2_mono {R S : Nat → Nat → Prop} (h : ∀ x y, R x y → S x y) :
    ∀ {l l' : List Nat}, Rel2 R l l' → Rel2 S l l'
  | [], [], _ => trivial
  | [], _ :: _, hr => by simp [Rel2] at hr
  | _ :: _, [], hr => by simp [Rel2] at hr
  | _ :: _, _ :: _, hr => ⟨h _ _ hr.1, rel2_mono h hr.2⟩

theorem rel2_flip {R : Nat → Nat → Prop} :
    ∀ {l l' : List Nat}, Rel2 R l l' → Rel2 (fun y x => R x y) l' l
  | [], [], _ => trivial
  | [], _ :: _, hr => by simp [Rel2] at hr
  | _ :: _, [], hr => by simp [Rel2] at hr
  | _ :: _, _ :: _, hr => ⟨hr.1, rel2_flip hr.2⟩

theorem rel2_comp {R S : Nat → Nat → Prop} :
    ∀ {l₁ l₂ l₃ : List Nat}, Rel2 R l₁ l₂ → Rel2 S l₂ l₃ →
      Rel2 (fun x z => ∃ y, R x y ∧ S y z) l₁ l₃
  | [], [], [], _, _ => trivial
  | _ :: _, _ :: _, _ :: _, h₁, h₂ => ⟨⟨_, h₁.1, h₂.1⟩, rel2_comp h₁.2 h₂.2⟩
  | [], _ :: _, _, h₁, _ => by simp [Rel2] at h₁
  | _ :: _, [], _, h₁, _ => by simp [Rel2] at h₁
  | _, [], _ :: _, _, h₂ => by simp [Rel2] at h₂
  | _, _ :: _, [], _, h₂ => by simp [Rel2] at h₂

theorem rel2_mem {R : Nat → Nat → Prop} :
    ∀ {l l' : List Nat} {z : Nat}, Rel2 R l l' → z ∈ l → ∃ z', R z z'
  | [], [], _, _, hz => by simp at hz
  | [], _ :: _, _, hr, _ => by simp [Rel2] at hr
  | _ :: _, [], _, hr, _ => by simp [Rel2] at hr
  | y :: ys, y' :: ys', z, hr, hz => by
    rcases List.mem_cons.1 hz with rfl | m
    · exact ⟨y', hr.1⟩
    · exact rel2_mem hr.2 m

theorem rel2_map_eq {R : Nat → Nat → Prop} {g : Nat → Nat} (hg : ∀ x y, R x y → g x = g y) :
    ∀ {l l' : List Nat}, Rel2 R l l' → l.map g = l'.map g
  | [], [], _ => rfl
  | [], _ :: _, hr => by simp [Rel2] at hr
  | _ :: _, [], hr => by simp [Rel2] at hr
  | _ :: _, _ :: _, hr => by simp only [List.map_cons, hg _ _ hr.1, rel2_map_eq hg hr.2]

theorem Bisim.flip {G G' : Doc α} {R : Nat → Nat → Prop} (hb : Bisim G G' R) :
    Bisim G' G (fun y x => R x y) := by
  apply Bisim.intro
  intro x x' h
  rcases hb.cases h with ⟨h1, h2⟩ | ⟨d, d', h1, h2, h3, h4⟩
  · exact Or.inl ⟨h2, h1⟩
  · exact Or.inr ⟨d', d, h2, h1, h3.symm, rel2_flip h4⟩

theorem Bisim.comp {G₁ G₂ G₃ : Doc α} {R S : Nat → Nat → Prop} (hR : Bisim G₁ G₂ R)
    (hS : Bisim G₂ G₃ S) : Bisim G₁ G₃ (fun x z => ∃ y, R x y ∧ S y z) := by
  apply Bisim.intro
  rintro x z ⟨y, hxy, hyz⟩
  rcases hR.cases hxy with ⟨h1, h2⟩ | ⟨d, e, h1, h2, h3, h4⟩ <;>
    rcases hS.cases hyz with ⟨g1, g2⟩ | ⟨e', f, g1, g2, g3, g4⟩
  · exact Or.inl ⟨h1, g2⟩
  · rw [h2] at g1; cases g1
  · rw [h2] at g1; cases g1
  · rw [h2] at g1
    cases g1
    exact Or.inr ⟨d, f, h1, g2, h3.trans g3, rel2_comp h4 g4⟩

/-- Refinement never separates the ends of a bisimulation of the canonical graph. -/
theorem refine_resp [DecidableEq α] {c : List (Decl α)} {cls : List Nat} {R : Nat → Nat → Prop}
    (hb : Bisim (c.map some) (c.map some) R) (h : ∀ i j, R i j → cls.getD i 0 = cls.getD j 0) :
    ∀ i j, R i j → (refine c cls).getD i 0 = (refine c cls).getD j 0 := by
  intro i j hij
  rcases hb.cases hij with ⟨h1, h2⟩ | ⟨d, d', h1, h2, h3, h4⟩
  · rw [look_map_some] at h1 h2
    simp only [refine, List.getD_eq_getElem?_getD, List.getElem?_map, h1, h2]
  · rw [look_map_some] at h1 h2
    simp only [refine, List.getD_eq_getElem?_getD, List.getElem?_map, h1, h2, Option.map_some,
      Option.getD_some]
    have hm := rel2_map_eq (g := fun j => cls.getD j 0) h h4
    simp only [List.getD_eq_getElem?_getD] at hm
    rw [h3, hm]

theorem classes_resp [DecidableEq α] {c : List (Decl α)} {R : Nat → Nat → Prop}
    (hb : Bisim (c.map some) (c.map some) R) :
    ∀ i j, R i j → (classes c).getD i 0 = (classes c).getD j 0 := by
  unfold classes
  suffices ∀ (rounds : List Nat) (cls : List Nat), (∀ i j, R i j → cls.getD i 0 = cls.getD j 0) →
      ∀ i j, R i j → (rounds.foldl (fun cls _ => refine c cls) cls).getD i 0 =
        (rounds.foldl (fun cls _ => refine c cls) cls).getD j 0 by
    apply this
    intro i j _
    simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
    cases c[i]? <;> cases c[j]? <;> rfl
  intro rounds
  induction rounds with
  | nil => intro cls h; exact h
  | cons _ rest ih => intro cls h; exact ih _ (refine_resp hb h)

theorem quotient_look {c : List (Decl α)} {cls : List Nat} {k : Nat} {e : Decl α}
    (h : look (quotient c cls) k = some e) : k < c.length ∧ cls.getD k 0 = k := by
  unfold look quotient at h
  have hk : k < c.length := by
    cases hq : ((List.range c.length).map fun k =>
      if cls.getD k 0 = k then (c[k]?).map (fun d => (⟨d.label, d.refs.map fun j => cls.getD j 0⟩ : Decl α))
      else none)[k]? with
    | none => rw [hq] at h; simp at h
    | some _ =>
      have := (List.getElem?_eq_some_iff.1 hq).1
      simpa using this
  refine ⟨hk, ?_⟩
  rw [List.getElem?_map, List.getElem?_range hk] at h
  simp only [Option.map_some, Option.bind_some, id] at h
  split at h
  · assumption
  · simp at h

/-- No two distinct reachable ids are bisimilar. -/
def Minimal (G : Doc α) (r : Nat) : Prop :=
  ∀ x y, Reach G r x → Reach G r y → ∀ S, Bisim G G S → S x y → x = y

/-- In a stable quotient every reachable class is declared. -/
theorem quotient_decl [DecidableEq α] {c : List (Decl α)} (hs : stable c (classes c) = true)
    (hr : ∀ d ∈ c, ∀ j ∈ d.refs, j < c.length) (h0 : 0 < c.length) :
    ∀ x, Reach (quotient c (classes c)) ((classes c).getD 0 0) x →
      ∃ e, look (quotient c (classes c)) x = some e := by
  have hq := stable_bisim hs hr
  intro x hx
  induction hx with
  | root =>
    rcases hq.cases (x := 0) ⟨h0, rfl⟩ with ⟨h1, _⟩ | ⟨_, e, _, h2, _⟩
    · rw [look_map_some, List.getElem?_eq_getElem h0] at h1; cases h1
    · exact ⟨e, h2⟩
  | @step x y e _ he hy _ =>
    obtain ⟨hxl, hxc⟩ := quotient_look he
    rcases hq.cases (x := x) ⟨hxl, hxc⟩ with ⟨_, h2⟩ | ⟨d, e', h1, h2, _, h4⟩
    · rw [he] at h2; cases h2
    · rw [he] at h2
      cases h2
      rw [look_map_some] at h1
      have hdc : d ∈ c := List.mem_of_getElem? h1
      obtain ⟨z, hz⟩ := rel2_mem (rel2_flip h4) hy
      obtain ⟨hzn, rfl⟩ := hz
      rcases hq.cases (x := z) ⟨hzn, rfl⟩ with ⟨h1', _⟩ | ⟨_, e'', _, h2', _⟩
      · rw [look_map_some, List.getElem?_eq_getElem hzn] at h1'; cases h1'
      · exact ⟨e'', h2'⟩

/-- A stable quotient is minimal. -/
theorem quotient_minimal [DecidableEq α] {c : List (Decl α)} (hs : stable c (classes c) = true)
    (hr : ∀ d ∈ c, ∀ j ∈ d.refs, j < c.length) (h0 : 0 < c.length) :
    Minimal (quotient c (classes c)) ((classes c).getD 0 0) := by
  have hq := stable_bisim hs hr
  have decl := quotient_decl hs hr h0
  intro x y hx hy S hS hxy
  obtain ⟨ex, hex⟩ := decl x hx
  obtain ⟨ey, hey⟩ := decl y hy
  obtain ⟨hxn, hxc⟩ := quotient_look hex
  obtain ⟨hyn, hyc⟩ := quotient_look hey
  have hT := (hq.comp hS).comp hq.flip
  have := classes_resp hT x y ⟨y, ⟨x, ⟨hxn, hxc⟩, hxy⟩, ⟨hyn, hyc⟩⟩
  rw [hxc, hyc] at this
  exact this

/-- Two minimal graphs with bisimilar roots are isomorphic. -/
theorem minimal_iso {Q Q' : Doc α} {k k' : Nat} {W : Nat → Nat → Prop} (hb : Bisim Q Q' W)
    (hw : W k k') (hm : Minimal Q k) (hm' : Minimal Q' k') : ∃ f, Iso Q k Q' k' f := by
  let W' : Nat → Nat → Prop := fun x y => W x y ∧ Reach Q k x ∧ Reach Q' k' y
  have hb' : Bisim Q Q' W' := by
    apply Bisim.intro
    rintro x y ⟨hxy, hx, hy⟩
    rcases hb.cases hxy with h | ⟨d, d', h1, h2, h3, h4⟩
    · exact Or.inl h
    · refine Or.inr ⟨d, d', h1, h2, h3, ?_⟩
      have : ∀ {l l' : List Nat}, Rel2 W l l' → (∀ z ∈ l, z ∈ d.refs) → (∀ z ∈ l', z ∈ d'.refs) →
          Rel2 W' l l' := by
        intro l
        induction l with
        | nil => intro l' hr _ _; cases l' <;> simp_all [Rel2]
        | cons z zs ih =>
          intro l' hr hl hl'
          cases l' with
          | nil => simp [Rel2] at hr
          | cons z' zs' =>
            exact ⟨⟨hr.1, .step hx h1 (hl z List.mem_cons_self),
                .step hy h2 (hl' z' List.mem_cons_self)⟩,
              ih hr.2 (fun w m => hl w (List.mem_cons_of_mem _ m))
                (fun w m => hl' w (List.mem_cons_of_mem _ m))⟩
      exact this h4 (fun _ m => m) (fun _ m => m)
  have tot : ∀ x, ∃ y, Reach Q k x → W' x y := by
    intro x
    by_cases hx : Reach Q k x
    · have : ∃ y, W' x y := by
        induction hx with
        | root => exact ⟨k', hw, .root, .root⟩
        | @step x z d hx hd hz ih =>
          obtain ⟨y, hxy⟩ := ih
          rcases hb'.cases hxy with ⟨h1, _⟩ | ⟨d₁, d', h1, h2, h3, h4⟩
          · rw [hd] at h1; cases h1
          · rw [hd] at h1
            cases h1
            exact rel2_mem h4 hz
      obtain ⟨y, hy⟩ := this
      exact ⟨y, fun _ => hy⟩
    · exact ⟨0, fun h => absurd h hx⟩
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice tot
  have hS' : Bisim Q' Q' (fun y z => ∃ x, W' x y ∧ W' x z) := by
    have := hb'.flip.comp hb'
    simpa using this
  have hS : Bisim Q Q (fun x z => ∃ y, W' x y ∧ W' z y) := by
    have := hb'.comp hb'.flip
    simpa using this
  have uniq : ∀ x, Reach Q k x → ∀ y, W' x y → y = f x := by
    intro x hx y hy
    exact hm' y (f x) hy.2.2 (hf x hx).2.2 _ hS' ⟨x, hy, hf x hx⟩
  refine ⟨f, (uniq k .root k' ⟨hw, .root, .root⟩).symm, ?_, ?_⟩
  · intro x y hx hy e
    exact hm x y hx hy _ hS ⟨f x, hf x hx, e ▸ hf y hy⟩
  · intro x hx
    rcases hb'.cases (hf x hx) with ⟨h1, h2⟩ | ⟨d, d', h1, h2, h3, h4⟩
    · rw [h1, h2]; rfl
    · rw [h1, h2]
      have : ∀ {l l' : List Nat}, Rel2 W' l l' → l' = l.map f := by
        intro l
        induction l with
        | nil => intro l' hr; cases l' <;> simp_all [Rel2]
        | cons z zs ih =>
          intro l' hr
          cases l' with
          | nil => simp [Rel2] at hr
          | cons z' zs' => simp only [List.map_cons, uniq z hr.1.2.1 z' hr.1, ih hr.2]
      have hrefs := this h4
      cases d; cases d'
      simp only [Option.map_some, relabel, Option.some.injEq, Decl.mk.injEq] at h3 hrefs ⊢
      exact ⟨h3.symm, hrefs⟩

/-- H6, completeness of the quotient encoding relative to bisimilarity: if both
quotient encodings exist, bisimilar roots have equal ones. With `qencode_sound`,
equal quotient encodings and bisimilar roots coincide wherever the refinement is
stable. -/
theorem qencode_complete [DecidableEq α] {G G' : Doc α} {r r' : Nat} {R : Nat → Nat → Prop}
    (hb : Bisim G G' R) (hr : R r r') {q q' : List (Decl α)}
    (hq : qencode G r = .ok q) (hq' : qencode G' r' = .ok q') : q = q' := by
  have side : ∀ {G : Doc α} {r : Nat} {q : List (Decl α)}, qencode G r = .ok q →
      ∃ (Q : Doc α) (k : Nat) (T : Nat → Nat → Prop), encode Q k = .ok q ∧ Minimal Q k ∧
        Bisim G Q T ∧ T r k := by
    intro G r q h
    unfold qencode at h
    cases he : encode G r with
    | error e => rw [he] at h; simp at h
    | ok c =>
      rw [he] at h
      simp only at h
      split at h
      · rename_i hs
        obtain ⟨o, h0, hrefs, hgc⟩ := encode_bisim_canon he
        have h0c : 0 < c.length := by
          obtain ⟨o', -, hl', h0', -⟩ := encode_ok_spec he
          have := (List.getElem?_eq_some_iff.1 h0').1
          omega
        exact ⟨_, _, _, h, quotient_minimal hs hrefs h0c, hgc.comp (stable_bisim hs hrefs),
          ⟨0, ⟨.root, h0⟩, ⟨h0c, rfl⟩⟩⟩
      · simp at h
  obtain ⟨Q, k, T, hQ, hm, hT, hTr⟩ := side hq
  obtain ⟨Q', k', T', hQ', hm', hT', hTr'⟩ := side hq'
  obtain ⟨f, hf⟩ := minimal_iso ((hT.flip.comp hb).comp hT') ⟨r', ⟨r, hTr, hr⟩, hTr'⟩ hm hm'
  have := encode_iso hf
  rw [hQ, hQ'] at this
  exact Except.ok.inj this

/-! ### Refinement always stabilizes (Moore)

Each round refines the previous one; the least member of a block stays a block's
least member, so the representatives only grow; when two consecutive rounds have
as many representatives they are the same partition and the next round repeats
the same list. With at most `c.length` representatives, `c.length + 1` rounds
reach that fixed point, and a fixed point is stable. -/

/-- The `k`-th refinement round from the one-class partition. -/
def iter [DecidableEq α] (c : List (Decl α)) : Nat → List Nat
  | 0 => c.map fun _ => 0
  | k + 1 => refine c (iter c k)

/-- Signatures under a class assignment. -/
def sigs (c : List (Decl α)) (cls : List Nat) : List (α × List Nat) :=
  c.map fun d => (d.label, d.refs.map fun j => cls.getD j 0)

theorem classes_eq_iter [DecidableEq α] (c : List (Decl α)) :
    classes c = iter c (c.length + 1) := by
  unfold classes
  suffices ∀ k, (List.range k).foldl (fun cls _ => refine c cls) (c.map fun _ => 0) = iter c k from
    this _
  intro k
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.foldl_append, ih]; rfl

theorem iter_length [DecidableEq α] (c : List (Decl α)) : ∀ k, (iter c k).length = c.length
  | 0 => by simp [iter]
  | k + 1 => by simp [iter, refine]

theorem firstIdx_spec {β : Type} [DecidableEq β] (s : β) : ∀ (l : List β) (i : Nat),
    l[i]? = some s → firstIdx s l ≤ i ∧ l[firstIdx s l]? = some s ∧
      ∀ j, j < firstIdx s l → l[j]? ≠ some s
  | [], _, h => by simp at h
  | x :: xs, i, h => by
    by_cases hx : x = s
    · subst hx; simp [firstIdx]
    · have hfi : firstIdx s (x :: xs) = firstIdx s xs + 1 := by simp [firstIdx, hx]
      cases i with
      | zero => simp at h; exact absurd h hx
      | succ i =>
        simp at h
        obtain ⟨h1, h2, h3⟩ := firstIdx_spec s xs i h
        rw [hfi]
        refine ⟨by omega, by simpa using h2, ?_⟩
        intro j hj
        cases j with
        | zero => simpa using hx
        | succ j => simpa using h3 j (by omega)

theorem sigs_get (c : List (Decl α)) (cls : List Nat) (i : Nat) :
    (sigs c cls)[i]? = (c[i]?).map fun d => (d.label, d.refs.map fun j => cls.getD j 0) := by
  simp [sigs, List.getElem?_map]

/-- The class of `i` after a round is the least node with `i`'s signature. -/
theorem refine_get [DecidableEq α] {c : List (Decl α)} {cls : List Nat} {i : Nat} (hi : i < c.length) :
    (refine c cls).getD i 0 ≤ i ∧ (sigs c cls)[(refine c cls).getD i 0]? = (sigs c cls)[i]? ∧
      ∀ j, j < (refine c cls).getD i 0 → (sigs c cls)[j]? ≠ (sigs c cls)[i]? := by
  have hlen : i < (sigs c cls).length := by simpa [sigs] using hi
  have hs : (sigs c cls)[i]? = some (sigs c cls)[i] := List.getElem?_eq_getElem hlen
  have hm : (refine c cls).getD i 0 = firstIdx (sigs c cls)[i] (sigs c cls) := by
    show ((sigs c cls).map fun s => firstIdx s (sigs c cls)).getD i 0 = _
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, hs]
    rfl
  obtain ⟨h1, h2, h3⟩ := firstIdx_spec _ (sigs c cls) i hs
  rw [hm]
  exact ⟨h1, by rw [h2, hs], fun j hj => by rw [hs]; exact h3 j hj⟩

theorem refine_eq_iff [DecidableEq α] {c : List (Decl α)} {cls : List Nat} {i j : Nat}
    (hi : i < c.length) (hj : j < c.length) :
    (refine c cls).getD i 0 = (refine c cls).getD j 0 ↔ (sigs c cls)[i]? = (sigs c cls)[j]? := by
  obtain ⟨-, hi2, -⟩ := refine_get (cls := cls) hi
  obtain ⟨-, hj2, -⟩ := refine_get (cls := cls) hj
  constructor
  · intro e; rw [← hi2, ← hj2, e]
  · intro e
    have hlen : ∀ i, i < c.length → i < (sigs c cls).length := fun i h => by simpa [sigs] using h
    have hs : ∀ i (h : i < c.length), (refine c cls).getD i 0 =
        firstIdx ((sigs c cls)[i]'(hlen i h)) (sigs c cls) := by
      intro i h
      show ((sigs c cls).map fun s => firstIdx s (sigs c cls)).getD i 0 = _
      rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem (hlen i h)]
      rfl
    rw [hs i hi, hs j hj]
    rw [List.getElem?_eq_getElem (hlen i hi), List.getElem?_eq_getElem (hlen j hj)] at e
    rw [Option.some.inj e]

theorem iter_zero_getD [DecidableEq α] (c : List (Decl α)) (i : Nat) : (iter c 0).getD i 0 = 0 := by
  simp only [iter, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases c[i]? <;> rfl

theorem iter_le [DecidableEq α] (c : List (Decl α)) :
    ∀ k i, i < c.length → (iter c k).getD i 0 ≤ i
  | 0, i, _ => by rw [iter_zero_getD]; omega
  | k + 1, i, hi => (refine_get (cls := iter c k) hi).1

theorem iter_idem [DecidableEq α] (c : List (Decl α)) :
    ∀ k i, i < c.length → (iter c k).getD ((iter c k).getD i 0) 0 = (iter c k).getD i 0
  | 0, i, _ => by rw [iter_zero_getD, iter_zero_getD]
  | k + 1, i, hi => by
    obtain ⟨hle, hsig, -⟩ := refine_get (cls := iter c k) hi
    have hm : (refine c (iter c k)).getD i 0 < c.length := by omega
    exact (refine_eq_iff hm hi).2 hsig

theorem map_transfer {g h : Nat → Nat} {n : Nat}
    (hgh : ∀ y z, y < n → z < n → g y = g z → h y = h z) :
    ∀ {l l' : List Nat}, (∀ y ∈ l, y < n) → (∀ y ∈ l', y < n) → l.map g = l'.map g →
      l.map h = l'.map h
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, e => by simp at e
  | _ :: _, [], _, _, e => by simp at e
  | y :: ys, z :: zs, hl, hl', e => by
    simp only [List.map_cons, List.cons.injEq] at e ⊢
    exact ⟨hgh y z (hl y List.mem_cons_self) (hl' z List.mem_cons_self) e.1,
      map_transfer hgh (fun w m => hl w (List.mem_cons_of_mem _ m))
        (fun w m => hl' w (List.mem_cons_of_mem _ m)) e.2⟩

/-- Signatures agree under two class assignments that induce the same partition. -/
theorem sigs_transfer {c : List (Decl α)} {cls cls' : List Nat}
    (hr : ∀ d ∈ c, ∀ j ∈ d.refs, j < c.length)
    (h : ∀ y z, y < c.length → z < c.length → cls.getD y 0 = cls.getD z 0 → cls'.getD y 0 = cls'.getD z 0)
    {i j : Nat} (e : (sigs c cls)[i]? = (sigs c cls)[j]?) : (sigs c cls')[i]? = (sigs c cls')[j]? := by
  rw [sigs_get, sigs_get] at e ⊢
  cases hi : c[i]? with
  | none =>
    rw [hi] at e
    cases hj : c[j]? with
    | none => rfl
    | some _ => rw [hj] at e; simp at e
  | some d =>
    rw [hi] at e
    cases hj : c[j]? with
    | none => rw [hj] at e; simp at e
    | some d' =>
      rw [hj] at e
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at e ⊢
      exact ⟨e.1, map_transfer h (hr d (List.mem_of_getElem? hi)) (hr d' (List.mem_of_getElem? hj)) e.2⟩

/-- Each round refines the previous one. -/
theorem iter_refines [DecidableEq α] {c : List (Decl α)} (hr : ∀ d ∈ c, ∀ j ∈ d.refs, j < c.length) :
    ∀ k i j, i < c.length → j < c.length →
      (iter c (k + 1)).getD i 0 = (iter c (k + 1)).getD j 0 → (iter c k).getD i 0 = (iter c k).getD j 0
  | 0, i, j, _, _, _ => by rw [iter_zero_getD, iter_zero_getD]
  | k + 1, i, j, hi, hj, e => by
    have e1 := (refine_eq_iff hi hj).1 e
    exact (refine_eq_iff hi hj).2 (sigs_transfer hr (iter_refines hr k) e1)

theorem iter_rep_mono [DecidableEq α] {c : List (Decl α)} (hr : ∀ d ∈ c, ∀ j ∈ d.refs, j < c.length) :
    ∀ k i, i < c.length → (iter c k).getD i 0 = i → (iter c (k + 1)).getD i 0 = i := by
  intro k i hi hrep
  obtain ⟨m, hm⟩ : ∃ m, (iter c (k + 1)).getD i 0 = m := ⟨_, rfl⟩
  have hle := iter_le c (k + 1) i hi
  rw [hm] at hle
  have hmn : m < c.length := by omega
  have hidem := iter_idem c (k + 1) i hi
  rw [hm] at hidem
  have h := iter_refines hr k m i hmn hi (by rw [hidem, hm])
  rw [hrep] at h
  have := iter_le c k m hmn
  rw [hm]
  omega

/-- Nodes that are their own class after `k` rounds: one per block. -/
def reps [DecidableEq α] (c : List (Decl α)) (k : Nat) : List Nat :=
  (List.range c.length).filter fun i => decide ((iter c k).getD i 0 = i)

theorem filter_length_mono {l : List Nat} {p q : Nat → Bool} (h : ∀ x ∈ l, p x = true → q x = true) :
    (l.filter p).length ≤ (l.filter q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have ih' := ih (fun y m => h y (List.mem_cons_of_mem _ m))
    by_cases hp : p x = true
    · have hq := h x List.mem_cons_self hp
      simp [hp, hq]; omega
    · by_cases hq : q x = true
      · simp [hp, hq]; omega
      · simp [hp, hq]; omega

theorem filter_length_eq {l : List Nat} {p q : Nat → Bool} (h : ∀ x ∈ l, p x = true → q x = true)
    (he : (l.filter p).length = (l.filter q).length) : ∀ x ∈ l, q x = true → p x = true := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hxs : ∀ y ∈ xs, p y = true → q y = true := fun y m => h y (List.mem_cons_of_mem _ m)
    have mono := filter_length_mono hxs
    intro y hy hqy
    by_cases hp : p x = true
    · have hq := h x List.mem_cons_self hp
      simp [hp, hq] at he
      rcases List.mem_cons.1 hy with rfl | m
      · exact hp
      · exact ih hxs he y m hqy
    · by_cases hq : q x = true
      · simp [hp, hq] at he; omega
      · simp [hp, hq] at he
        rcases List.mem_cons.1 hy with rfl | m
        · exact absurd hqy hq
        · exact ih hxs he y m hqy

theorem reps_mono [DecidableEq α] {c : List (Decl α)} (hr : ∀ d ∈ c, ∀ j ∈ d.refs, j < c.length)
    (k : Nat) : ∀ x ∈ List.range c.length, decide ((iter c k).getD x 0 = x) = true →
      decide ((iter c (k + 1)).getD x 0 = x) = true := by
  intro x hx h
  simp only [decide_eq_true_eq] at h ⊢
  exact iter_rep_mono hr k x (List.mem_range.1 hx) h

/-- With as many blocks as the round before, a round changes no class. -/
theorem iter_same_partition [DecidableEq α] {c : List (Decl α)}
    (hr : ∀ d ∈ c, ∀ j ∈ d.refs, j < c.length) {k : Nat}
    (he : (reps c k).length = (reps c (k + 1)).length) :
    ∀ i j, i < c.length → j < c.length → (iter c k).getD i 0 = (iter c k).getD j 0 →
      (iter c (k + 1)).getD i 0 = (iter c (k + 1)).getD j 0 := by
  have back := filter_length_eq (reps_mono hr k) he
  have toK : ∀ i, i < c.length → (iter c (k + 1)).getD i 0 = (iter c k).getD i 0 := by
    intro i hi
    obtain ⟨a, ha⟩ : ∃ a, (iter c (k + 1)).getD i 0 = a := ⟨_, rfl⟩
    have han : a < c.length := by have := iter_le c (k + 1) i hi; omega
    have hrep1 : (iter c (k + 1)).getD a 0 = a := by
      have := iter_idem c (k + 1) i hi; rw [ha] at this; exact this
    have hrep0 : (iter c k).getD a 0 = a := by
      have := back a (List.mem_range.2 han) (by simp only [decide_eq_true_eq]; exact hrep1)
      simpa using this
    have := iter_refines hr k a i han hi (by rw [hrep1, ha])
    rw [hrep0] at this
    rw [ha]; exact this
  intro i j hi hj e
  rw [toK i hi, toK j hj]; exact e

theorem getD_eq_getElem {l : List Nat} {i : Nat} (h : i < l.length) : l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-- A round that changes no partition is followed by a round that changes nothing. -/
theorem iter_fixed [DecidableEq α] {c : List (Decl α)} (hr : ∀ d ∈ c, ∀ j ∈ d.refs, j < c.length)
    {k : Nat} (hp : ∀ i j, i < c.length → j < c.length → (iter c k).getD i 0 = (iter c k).getD j 0 →
      (iter c (k + 1)).getD i 0 = (iter c (k + 1)).getD j 0) :
    iter c (k + 2) = iter c (k + 1) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < c.length
  · have l2 : i < (iter c (k + 2)).length := by rw [iter_length]; exact hi
    have l1 : i < (iter c (k + 1)).length := by rw [iter_length]; exact hi
    rw [List.getElem?_eq_getElem l2, List.getElem?_eq_getElem l1, ← getD_eq_getElem l2,
      ← getD_eq_getElem l1]
    congr 1
    obtain ⟨-, h2s, h2min⟩ := refine_get (cls := iter c (k + 1)) hi
    obtain ⟨-, h1s, h1min⟩ := refine_get (cls := iter c k) hi
    show (refine c (iter c (k + 1))).getD i 0 = (refine c (iter c k)).getD i 0
    apply Nat.le_antisymm
    · apply Nat.not_lt.1
      intro hlt
      exact h2min _ hlt (sigs_transfer hr hp h1s)
    · apply Nat.not_lt.1
      intro hlt
      exact h1min _ hlt (sigs_transfer hr (iter_refines hr k) h2s)
  · have : c.length ≤ i := Nat.not_lt.1 hi
    rw [List.getElem?_eq_none (by rw [iter_length]; exact this),
      List.getElem?_eq_none (by rw [iter_length]; exact this)]

/-- After `c.length + 1` rounds the classes are a fixed point of refinement. -/
theorem iter_stable_at [DecidableEq α] {c : List (Decl α)} (hr : ∀ d ∈ c, ∀ j ∈ d.refs, j < c.length) :
    iter c (c.length + 2) = iter c (c.length + 1) := by
  have mono : ∀ k, (reps c k).length ≤ (reps c (k + 1)).length := fun k =>
    filter_length_mono (reps_mono hr k)
  have bound : ∀ k, (reps c k).length ≤ c.length := fun k => by
    have := List.length_filter_le (fun i => decide ((iter c k).getD i 0 = i)) (List.range c.length)
    simpa [reps] using this
  have : ∃ k, k ≤ c.length ∧ (reps c k).length = (reps c (k + 1)).length := by
    apply Classical.byContradiction
    intro hno
    have grow : ∀ k, k ≤ c.length + 1 → k ≤ (reps c k).length := by
      intro k
      induction k with
      | zero => intro _; omega
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 := mono k
        have h3 : (reps c k).length ≠ (reps c (k + 1)).length := fun e => hno ⟨k, by omega, e⟩
        omega
    have := grow (c.length + 1) (Nat.le_refl _)
    have := bound (c.length + 1)
    omega
  obtain ⟨k, hk, he⟩ := this
  have fix := iter_fixed hr (iter_same_partition hr he)
  have prop : ∀ m, iter c (k + 1 + m + 1) = iter c (k + 1 + m) := by
    intro m
    induction m with
    | zero => simpa using fix
    | succ m ih =>
      rw [show k + 1 + (m + 1) = k + 1 + m + 1 by omega]
      show refine c (iter c (k + 1 + m + 1)) = refine c (iter c (k + 1 + m))
      rw [ih]
  have := prop (c.length - k)
  rw [show k + 1 + (c.length - k) = c.length + 1 by omega] at this
  exact this

theorem look_quotient {c : List (Decl α)} {cls : List Nat} {k : Nat} (hk : k < c.length) :
    look (quotient c cls) k = if cls.getD k 0 = k then
      (c[k]?).map (fun d => (⟨d.label, d.refs.map fun j => cls.getD j 0⟩ : Decl α)) else none := by
  unfold look quotient
  rw [List.getElem?_map, List.getElem?_range hk]
  simp only [Option.map_some, Option.bind_some, id]

/-- `c.length + 1` rounds always give a stable partition. -/
theorem classes_stable [DecidableEq α] {c : List (Decl α)}
    (hr : ∀ d ∈ c, ∀ j ∈ d.refs, j < c.length) : stable c (classes c) = true := by
  rw [classes_eq_iter]
  have hfix : refine c (iter c (c.length + 1)) = iter c (c.length + 1) := iter_stable_at hr
  generalize iter c (c.length + 1) = cls at hfix ⊢
  apply List.all_eq_true.2
  intro i hi
  have hi := List.mem_range.1 hi
  simp only [decide_eq_true_eq]
  obtain ⟨hle, hsig, -⟩ := refine_get (cls := cls) hi
  rw [hfix] at hle hsig
  have hkn : cls.getD i 0 < c.length := by omega
  have hrep : cls.getD (cls.getD i 0) 0 = cls.getD i 0 := by
    have := (refine_eq_iff (cls := cls) hkn hi).2 hsig
    rw [hfix] at this
    exact this
  rw [look_quotient hkn, if_pos hrep]
  rw [sigs_get, sigs_get] at hsig
  rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hkn] at hsig ⊢
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hsig ⊢
  rw [hsig.1, hsig.2]

/-- What a quotient encoding is made of. -/
theorem qencode_side [DecidableEq α] {G : Doc α} {r : Nat} {q : List (Decl α)}
    (h : qencode G r = .ok q) : ∃ (Q : Doc α) (k : Nat) (T : Nat → Nat → Prop),
      encode Q k = .ok q ∧ Minimal Q k ∧ Bisim G Q T ∧ T r k := by
  unfold qencode at h
  cases he : encode G r with
  | error e => rw [he] at h; simp at h
  | ok c =>
    rw [he] at h
    simp only at h
    split at h
    · rename_i hs
      obtain ⟨o, h0, hrefs, hgc⟩ := encode_bisim_canon he
      have h0c : 0 < c.length := by
        obtain ⟨o', -, hl', h0', -⟩ := encode_ok_spec he
        have := (List.getElem?_eq_some_iff.1 h0').1
        omega
      exact ⟨_, _, _, h, quotient_minimal hs hrefs h0c, hgc.comp (stable_bisim hs hrefs),
        ⟨0, ⟨.root, h0⟩, ⟨h0c, rfl⟩⟩⟩
    · simp at h

/-- Every closed cone has a quotient encoding. -/
theorem qencode_total [DecidableEq α] {G : Doc α} {r : Nat} {c : List (Decl α)}
    (h : encode G r = .ok c) : ∃ q, qencode G r = .ok q := by
  obtain ⟨o, h0, hrefs, -⟩ := encode_bisim_canon h
  have h0c : 0 < c.length := by
    obtain ⟨o', -, hl', h0', -⟩ := encode_ok_spec h
    have := (List.getElem?_eq_some_iff.1 h0').1
    omega
  have hs := classes_stable hrefs
  unfold qencode
  rw [h]
  simp only [hs, if_true]
  apply (encode_refuses_iff _ _).2
  intro x hx
  obtain ⟨e, he⟩ := quotient_decl hs hrefs h0c x hx
  simp [he]

/-- H6, the quotient encoding is canonical for bisimilarity: for closed cones, the
quotient encodings are equal exactly when the roots are bisimilar. -/
theorem quotient_canonicity [DecidableEq α] {G G' : Doc α} {r r' : Nat} {c c' : List (Decl α)}
    (h : encode G r = .ok c) (h' : encode G' r' = .ok c') :
    qencode G r = qencode G' r' ↔ ∃ R, Bisim G G' R ∧ R r r' := by
  obtain ⟨q, hq⟩ := qencode_total h
  obtain ⟨q', hq'⟩ := qencode_total h'
  constructor
  · intro e
    rw [hq, hq'] at e
    cases e
    obtain ⟨Q, k, T, hQ, -, hT, hTr⟩ := qencode_side hq
    obtain ⟨Q', k', T', hQ', -, hT', hTr'⟩ := qencode_side hq'
    obtain ⟨f, hf⟩ := iso_of_encode hQ hQ'
    exact ⟨_, (hT.comp hf.bisim).comp hT'.flip, ⟨k', ⟨k, hTr, .root, hf.root.symm⟩, hTr'⟩⟩
  · rintro ⟨R, hb, hr⟩
    rw [hq, hq', qencode_complete hb hr hq hq']

/-! ## Witnesses -/

theorem ok_of_toOption {ε β : Type} {e : Except ε β} {b : β} (h : e.toOption = some b) :
    e = .ok b := by
  cases e <;> simp_all [Except.toOption]

/-- The root calls two declarations with equal bodies (a tree). -/
def twoCopies : Doc Tm :=
  [some ⟨.add (.call 0 .arg) (.call 1 .arg), [1, 2]⟩, some ⟨.lit 1, []⟩, some ⟨.lit 1, []⟩]

/-- The root calls one declaration twice (its DAG). -/
def oneShared : Doc Tm :=
  [some ⟨.add (.call 0 .arg) (.call 1 .arg), [1, 1]⟩, some ⟨.lit 1, []⟩]

theorem twoCopies_encode : encode twoCopies 0 =
    .ok [⟨.add (.call 0 .arg) (.call 1 .arg), [1, 2]⟩, ⟨.lit 1, []⟩, ⟨.lit 1, []⟩] := by rfl

theorem oneShared_encode : encode oneShared 0 =
    .ok [⟨.add (.call 0 .arg) (.call 1 .arg), [1, 1]⟩, ⟨.lit 1, []⟩] := by rfl

theorem twoCopies_bisim : Bisim twoCopies oneShared
    (fun x x' => (x = 0 ∧ x' = 0) ∨ ((x = 1 ∨ x = 2) ∧ x' = 1)) := by
  rintro x x' (⟨rfl, rfl⟩ | ⟨hx | hx, rfl⟩)
  · exact ⟨rfl, Or.inr ⟨Or.inl rfl, rfl⟩, Or.inr ⟨Or.inr rfl, rfl⟩, trivial⟩
  · subst hx; exact ⟨rfl, trivial⟩
  · subst hx; exact ⟨rfl, trivial⟩

/-- H6, completeness fails and H5, sharing is distinguished: a DAG and its tree
unfolding have different encodings and the same meaning; the quotient encodings
agree. -/
theorem encode_incomplete :
    encode twoCopies 0 ≠ encode oneShared 0 ∧
    (∀ n v, root twoCopies 0 n v = root oneShared 0 n v) ∧
    qencode twoCopies 0 = qencode oneShared 0 := by
  refine ⟨?_, root_bisim twoCopies_bisim (Or.inl ⟨rfl, rfl⟩), ?_⟩
  · rw [twoCopies_encode, oneShared_encode]
    intro h
    simp at h
  · have a : (qencode twoCopies 0).toOption =
        some [⟨.add (.call 0 .arg) (.call 1 .arg), [1, 1]⟩, ⟨.lit 1, []⟩] := by decide +kernel
    have b : (qencode oneShared 0).toOption =
        some [⟨.add (.call 0 .arg) (.call 1 .arg), [1, 1]⟩, ⟨.lit 1, []⟩] := by decide +kernel
    rw [ok_of_toOption a, ok_of_toOption b]

/-- References listed in one order. -/
def leftFirst : Doc Tm :=
  [some ⟨.add (.call 0 .arg) (.call 1 .arg), [1, 2]⟩, some ⟨.lit 1, []⟩, some ⟨.lit 2, []⟩]

/-- The same sum with its summands swapped: `g + f` for `f + g`. -/
def swapped : Doc Tm :=
  [some ⟨.add (.call 0 .arg) (.call 1 .arg), [2, 1]⟩, some ⟨.lit 1, []⟩, some ⟨.lit 2, []⟩]

/-- H7 in the model: a semantics-preserving reordering of references changes the
encoding, and the quotient does not repair it. -/
theorem order_sensitive :
    encode leftFirst 0 ≠ encode swapped 0 ∧
    (∀ n v, root leftFirst 0 n v = root swapped 0 n v) ∧
    qencode leftFirst 0 ≠ qencode swapped 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have a : encode leftFirst 0 =
        .ok [⟨.add (.call 0 .arg) (.call 1 .arg), [1, 2]⟩, ⟨.lit 1, []⟩, ⟨.lit 2, []⟩] := by rfl
    have b : encode swapped 0 =
        .ok [⟨.add (.call 0 .arg) (.call 1 .arg), [1, 2]⟩, ⟨.lit 2, []⟩, ⟨.lit 1, []⟩] := by rfl
    rw [a, b]
    intro h
    simp at h
  · intro n v
    cases n <;> simp [root, eval, look, leftFirst, swapped] <;> omega
  · have a : (qencode leftFirst 0).toOption =
        some [⟨.add (.call 0 .arg) (.call 1 .arg), [1, 2]⟩, ⟨.lit 1, []⟩, ⟨.lit 2, []⟩] := by
      decide +kernel
    have b : (qencode swapped 0).toOption =
        some [⟨.add (.call 0 .arg) (.call 1 .arg), [1, 2]⟩, ⟨.lit 2, []⟩, ⟨.lit 1, []⟩] := by
      decide +kernel
    intro h
    rw [h, b] at a
    simp at a

/-! ## Axiom report

Every theorem below is proved in this file from core Lean alone. -/

#print axioms encode_refuses_iff
#print axioms encode_ne_fuel
#print axioms encode_ok_spec
#print axioms encode_iso
#print axioms encode_congr
#print axioms encode_rename
#print axioms iso_of_encode
#print axioms canonicity
#print axioms Iso.surj
#print axioms soundness
#print axioms root_congr
#print axioms walked_covers_semantics
#print axioms qencode_sound
#print axioms qencode_coarser
#print axioms qencode_complete
#print axioms classes_stable
#print axioms qencode_total
#print axioms quotient_canonicity
#print axioms encode_incomplete
#print axioms order_sensitive

end ConeCanon

/-!
## Exhaustive counterexample search on small graphs

Runs the encoder above on every rooted document with at most `N` slots,
labels below `L` and at most `D` references per declaration (defaults 3, 2, 2;
`D` is 1 or 2), and compares it
with references computed here independently of the encoder:

* `isoKey`: the least serialization of the reachable part over all numberings
  that put the root first, a complete invariant for rooted isomorphism;
* `unfoldKey`: the unfolding tree to depth `2N + 1`. Partition refinement on the
  union of two graphs with at most `N` nodes each is stable after `2N - 1` rounds,
  so roots are bisimilar exactly when these trees agree.

Checks, each counted:
* B1: the encoding is one of the reachable part's numberings (it is isomorphic);
* B2: renumbering slots by every permutation, and appending an unreachable slot,
  leave the encoding unchanged (H2);
* B3: encodings are equal exactly when `isoKey`s are (H1);
* B4: quotient encodings are equal exactly when `unfoldKey`s are (H6, completeness
  of the quotient relative to bisimilarity, and its soundness);
* B5: with empty slots allowed, the encoder refuses exactly when a reachable
  reference names an empty slot (H9).

Run: `lean --run ConeCanon.lean N L D`, or compile natively (see the README).
-/

open ConeCanon

def allRefs (n D : Nat) : List (List Nat) :=
  [[]] ++ (List.range n).map (fun a => [a]) ++
    (if D < 2 then [] else (List.range n).flatMap (fun a => (List.range n).map fun b => [a, b]))

def nodeChoices (n L D : Nat) : List (Decl Nat) :=
  (List.range L).flatMap fun l => (allRefs n D).map fun rs => ⟨l, rs⟩

/-- Every document with `n` declared slots. -/
def graphs (n L D : Nat) : List (Doc Nat) :=
  (List.range n).foldl (fun acc _ => acc.flatMap fun g =>
    (nodeChoices n L D).map fun d => g ++ [some d]) [[]]

/-- Every document with `n` slots where slots other than 0 may be empty. -/
def graphsWithHoles (n L D : Nat) : List (Doc Nat) :=
  (List.range n).foldl (fun acc i => acc.flatMap fun g =>
    ((nodeChoices n L D).map some ++ (if i = 0 then [] else [none])).map fun d => g ++ [d]) [[]]

def dedup (l : List Nat) : List Nat :=
  l.foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- Reachable ids, root first, by repeated expansion (not the encoder's walk). -/
def reachSet (G : Doc Nat) (r : Nat) : List Nat :=
  (List.range (G.length + 1)).foldl (fun acc _ =>
    dedup (acc ++ acc.flatMap fun x => match look G x with
      | some d => d.refs
      | none => [])) [r]

def perms : List Nat → List (List Nat)
  | [] => [[]]
  | x :: xs => (perms xs).flatMap fun p =>
      (List.range (p.length + 1)).map fun i => p.take i ++ [x] ++ p.drop i

/-- The reachable part serialized under a numbering `order` (root first). -/
def serialize (G : Doc Nat) (order : List Nat) : String :=
  toString <| repr <| order.map fun x => match look G x with
    | some d => (d.label, d.refs.map fun y => (pos y order).getD 999)
    | none => (9, [])

def numberings (G : Doc Nat) (r : Nat) : List String :=
  let rest := (reachSet G r).filter (· ≠ r)
  (perms rest).map fun p => serialize G (r :: p)

def isoKey (G : Doc Nat) (r : Nat) : String :=
  (numberings G r).foldl (fun m s => if s < m then s else m) (serialize G (reachSet G r))

def unfoldKey (G : Doc Nat) : Nat → Nat → String
  | 0, _ => "."
  | d + 1, x => match look G x with
    | some n => "(" ++ toString n.label ++ String.join (n.refs.map (unfoldKey G d)) ++ ")"
    | none => "!"

def encodedStr (e : Except Refusal (List (Decl Nat))) : String :=
  match e with
  | .ok c => toString (repr (c.map fun d => (d.label, d.refs)))
  | .error .dangling => "dangling"
  | .error .fuel => "fuel"

/-- A permuted copy: slot `s[x]` holds slot `x`, references renamed by `s`. -/
def permute (G : Doc Nat) (s : List Nat) : Doc Nat :=
  (List.range G.length).map fun y =>
    match pos y s with
    | some x => (look G x).map fun d => ⟨d.label, d.refs.map fun z => s.getD z z⟩
    | none => none

/-- A function check: `f` maps each key to one value. Returns the conflicts. -/
def conflicts (pairs : List (String × String)) : Nat := Id.run do
  let mut m : Std.HashMap String String := {}
  let mut bad := 0
  for (k, v) in pairs do
    match m.get? k with
    | some w => if w ≠ v then bad := bad + 1
    | none => m := m.insert k v
  return bad

def distinct (xs : List String) : Nat := Id.run do
  let mut s : Std.HashSet String := {}
  for x in xs do s := s.insert x
  return s.size

def main (args : List String) : IO Unit := do
  let arg := fun (i d : Nat) => ((args[i]?) >>= String.toNat?).getD d
  let N := arg 0 3
  let L := arg 1 2
  let D := arg 2 2
  let space := (List.range N).flatMap fun k => graphs (k + 1) L D
  IO.println s!"N={N} L={L} D={D}: documents with 1..{N} declared slots: {space.length}"
  -- B1
  let mut b1 := 0
  for G in space do
    match encode G 0 with
    | .ok c =>
      let s := toString (repr (c.map fun d => (d.label, d.refs)))
      if !(numberings G 0).contains s then b1 := b1 + 1
    | .error _ => b1 := b1 + 1
  IO.println s!"B1 encoding is not a numbering of the reachable part: {b1}"
  -- B2
  let mut b2 := 0
  let mut b2n := 0
  for G in space do
    let e := encodedStr (encode G 0)
    for s in perms (List.range G.length) do
      b2n := b2n + 1
      if encodedStr (encode (permute G s) (s.getD 0 0)) ≠ e then b2 := b2 + 1
    let junk := G ++ [some ⟨1, [0, G.length]⟩]
    b2n := b2n + 1
    if encodedStr (encode junk 0) ≠ e then b2 := b2 + 1
  IO.println s!"B2 renumbered or padded documents with another encoding: {b2} of {b2n}"
  -- B3, B4
  let enc := space.map fun G => encodedStr (encode G 0)
  let iso := space.map fun G => isoKey G 0
  let qenc := space.map fun G => encodedStr (qencode G 0)
  let unf := space.map fun G => unfoldKey G (2 * N + 1) 0
  IO.println s!"B3 equal encoding, different isoKey: {conflicts (enc.zip iso)}; equal isoKey, different encoding: {conflicts (iso.zip enc)}"
  IO.println s!"B4 equal quotient encoding, not bisimilar: {conflicts (qenc.zip unf)}; bisimilar, different quotient encoding: {conflicts (unf.zip qenc)}"
  IO.println s!"B4 encoding finer than quotient encoding, violations: {conflicts (enc.zip qenc)}"
  let qfail := qenc.filter (· = "fuel") |>.length
  IO.println s!"B4 unstable partitions: {qfail}"
  IO.println s!"classes: isomorphism {distinct enc}, bisimilarity {distinct qenc}"
  -- B5
  let holes := (List.range N).flatMap fun k => graphsWithHoles (k + 1) L D
  let mut b5 := 0
  let mut refused := 0
  for G in holes do
    let closed := (reachSet G 0).all fun x => (look G x).isSome
    let ok := match encode G 0 with
      | .ok _ => true
      | .error _ => false
    if !ok then refused := refused + 1
    if closed ≠ ok then b5 := b5 + 1
  IO.println s!"B5 documents with empty slots: {holes.length}, refused: {refused}, refusal differs from non-closure: {b5}"
