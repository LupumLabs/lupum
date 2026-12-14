import Minerva.Affect.TrajectoryDefinability

/-!
# Uniform routings and relational tests for one-port commands

This module mechanizes the one-port results on top of
`Minerva.Affect.TrajectoryDefinability`. The setting is the setting of that module: one world,
closed Boolean output, the `ud` signature, any fault policy `P`, the owned label `r`.

* `H ρ` is the uniform routing for `ρ : Side → Side`: output port `i` reads input port `ρ i`.
  The four routings are identity, swap, force into both ports and discard into both ports
  (`route_cases`, `H_inj`). `H_comp`: `H ρ ∘ H σ = H (σ ∘ ρ)`. `nf_comp_H`: the normal form
  `c_(n,s)` after `H ρ` is `c_(n, ρ s)`. `H_closed`: `H ρ` keeps the four laws.
* T1, `routing_iff`. For a value map `h`, three statements are equivalent: `h` keeps the four
  laws of every lawful command; `h` keeps them for the two closes `close force` (`j0`) and
  `close discard`; `h` is one uniform routing at every footprint without `r`. The proof uses
  the own word to fix `n = 0` and then cancels the prefix (`pre_inj`). `hSwap_not_route`: the
 map `hSwap` is not a routing.
* T2, `rel_projection_iff`. A selector family keeps every heterogeneous relation between two
  footprints if and only if it is one uniform projection. The reference pair is `z0 ∅`
  (refuse) and `z1 ∅` (diverge), as in `laws_tail`. `rel_routing_iff`: on both coordinates of a
  value map the relational test gives the four routings. `perFootprint_iff`: with relations at
  one footprint at a time the test gives one projection per footprint, and
  `perFootprint_admits_j4` shows that the parity selector of `j4` passes it.
* T2 lifted, `laws_iff_lifted`. With `Lift R = {(pre n a, pre n a') | n, (a, a') ∈ R}`, a
  command sends related inputs to lifted related outputs if and only if it meets the four laws.
* T6 locality, `uniform_of_probe`. `Sealed`, `OneEntry`, `Causal` and the probe equation
  `c_K(z0 K, z1 K) = fr (c_∅(z0 ∅, z1 ∅))` give `UniformChoice`. `frRD` is the partial frame
  on refusal and divergence only. It is undefined at normal and fault answers, so no policy
  condition is necessary. `j4_not_probe`: `j4` fails the probe.
* T4, `tail_profile_iff_laws`. A `TailStrat` gives an enriched play (own path, entered port,
  relayed body answer) for each footprint and pair of alternatives. `TailAdm` asks for relay of
  the selected answer and for one controller word and one port at every footprint. `U` forgets
  the entry and relay markers. A map meets the four laws if and only if it is `U` of an
  admitted tail strategy; `onePort_iff_tail` adds the one-port grammar by `onePort_iff_laws`.
  The profile puts sealing into `TailPlay.own` and `TailAdm.relay` (audit E8). The proved part
  is that one word and one port give `Causal`, `OneEntry` and `UniformChoice`.

Non-claims. `TailAdm` is the tail profile only, not `Adm` for packets (T3). No two-port
characterization for arbitrary captures, no packet category and no Rust type. The relational
tests are probes, not quotients, and not a decision procedure for a black-box map. The four
laws stay predicates on one-port maps; they are not a judgment on `Cmd` (the rule
stands, and `Adm` is not a judgment on `Cmd`).
-/

namespace Minerva.Affect.TrajectoryRouting

open Minerva.Affect.OwnedOnce
open Minerva.Affect.Trajectory
open Minerva.Affect.TrajectoryDefinability

variable {L : Type} [DecidableEq L]

/-! ## Prefix cancellation -/

/-- Composition of paths cancels on the left. -/
theorem comp_cancel {S : Sig L} {H K J : Finset L} (τ : Path S H K) {σ σ' : Path S K J}
    (h : τ.comp σ = τ.comp σ') : σ = σ' :=
  Subtype.ext (List.append_cancel_left (congrArg Subtype.val h))

/-- A prefix cancels on the left. -/
theorem after_inj {S : Sig L} {P : FaultPolicy L} {Y : Fam L} {H K : Finset L}
    (τ : Path S H K) {t t' : T S P Y K} (h : t.after τ = t'.after τ) : t = t' := by
  cases t <;> cases t' <;> simp only [T.after, reduceCtorEq] at h
  case normal.normal =>
    injection h with h1 h2 h3
    subst h1
    rw [comp_cancel τ (eq_of_heq h2), eq_of_heq h3]
  case refuse.refuse =>
    injection h with h1 h2
    subst h1
    rw [comp_cancel τ (eq_of_heq h2)]
  case fault.fault =>
    injection h with h1 h2 h3
    subst h1 h2
    rw [comp_cancel τ (eq_of_heq h3)]
  case diverge.diverge =>
    injection h with h1 h2
    subst h1
    rw [comp_cancel τ (eq_of_heq h2)]

/-- An own prefix cancels: equal prefixed answers have equal uses and equal answers. -/
theorem pre_inj {P : FaultPolicy L} {r : L} {K : Finset L} {hK : r ∉ K} {n m : ℕ}
    {x y : Ans P K} (h : pre hK n x = pre hK m y) : n = m ∧ x = y := by
  have hn := pre_uses (congrArg (ownEvents r) h)
  subst hn
  exact ⟨rfl, after_inj _ h⟩

/-- The two reference answers differ at every footprint. -/
theorem z0_ne_z1 {P : FaultPolicy L} (K : Finset L) : z0 (P := P) K ≠ z1 K :=
  fun h => by cases h

/-! ## Uniform routings -/

/-- A routing: output port `i` reads input port `ρ i`. -/
abbrev Route : Type := Side → Side

/-- The swap of the two ports. -/
def swapSide : Side → Side
  | .force => .discard
  | .discard => .force

/-- There are four routings: identity, swap, force into both, discard into both. -/
theorem route_cases (ρ : Route) :
    ρ = id ∨ ρ = swapSide ∨ ρ = (fun _ => .force) ∨ ρ = (fun _ => .discard) := by
  cases h1 : ρ .force <;> cases h2 : ρ .discard
  · exact Or.inr (Or.inr (Or.inl (funext fun s => by cases s <;> assumption)))
  · exact Or.inl (funext fun s => by cases s <;> assumption)
  · exact Or.inr (Or.inl (funext fun s => by cases s <;> simpa [swapSide]))
  · exact Or.inr (Or.inr (Or.inr (funext fun s => by cases s <;> assumption)))

/-- The uniform routing `H ρ`: `(H ρ a)_i = a_(ρ i)` at every footprint. -/
def H (P : FaultPolicy L) (ρ : Route) : ValMap P :=
  fun _ p => (Side.select (ρ .force) p.1 p.2, Side.select (ρ .discard) p.1 p.2)

/-- Port `s` of `H ρ a` is port `ρ s` of `a`. -/
theorem select_H {P : FaultPolicy L} (ρ : Route) (s : Side) (K : Finset L)
    (p : Ans P K × Ans P K) :
    Side.select s (H P ρ K p).1 (H P ρ K p).2 = Side.select (ρ s) p.1 p.2 := by
  cases s <;> rfl

/-- Routings compose contravariantly: `H ρ ∘ H σ = H (σ ∘ ρ)`. -/
theorem H_comp {P : FaultPolicy L} (ρ σ : Route) (K : Finset L) (p : Ans P K × Ans P K) :
    H P ρ K (H P σ K p) = H P (σ ∘ ρ) K p :=
  Prod.ext (select_H σ (ρ .force) K p) (select_H σ (ρ .discard) K p)

/-- Precomposition by two routings is precomposition by their composite. -/
theorem precomp_H_H {P : FaultPolicy L} {r : L} (c : PortCmd P r) (ρ σ : Route) :
    precomp (precomp c (H P ρ)) (H P σ) = precomp c (H P (σ ∘ ρ)) := by
  funext K hK f d
  simp only [precomp]
  rw [← H_comp]

/-- A one-port denotation after `H ρ` selects port `ρ s`. -/
theorem precomp_H_den {P : FaultPolicy L} {r : L} (p : OnePort) (ρ : Route) (K : Finset L)
    (hK : r ∉ K) (f d : Ans P K) :
    precomp (p.den P r) (H P ρ) K hK f d = pre hK p.uses (Side.select (ρ p.side) f d) := by
  simp only [precomp, OnePort.den_eq]
  rw [select_H]

/-- The normal form action: `c_(n,s) ∘ H ρ = c_(n, ρ s)`. -/
theorem nf_comp_H {P : FaultPolicy L} {r : L} (n : ℕ) (s : Side) (ρ : Route) :
    precomp ((OnePort.nf n s).den P r) (H P ρ) = (OnePort.nf n (ρ s)).den P r := by
  funext K hK f d
  rw [precomp_H_den, OnePort.den_eq, OnePort.uses_nf, OnePort.side_nf, OnePort.uses_nf,
    OnePort.side_nf]

/-- A routing keeps the four laws. -/
theorem H_closed {P : FaultPolicy L} {r : L} {c : PortCmd P r} (h : Laws c) (ρ : Route) :
    Laws (precomp c (H P ρ)) := by
  obtain ⟨n, s, hc⟩ := laws_tail h
  refine tail_laws (n := n) (s := ρ s) fun K hK f d => ?_
  simp only [precomp, hc]
  rw [select_H]

/-- Distinct routings differ at the empty footprint. So the four routings are four maps. -/
theorem H_inj {P : FaultPolicy L} {ρ σ : Route} (h : H P ρ ∅ = H P σ ∅) : ρ = σ := by
  have e := congrFun h (z0 ∅, z1 ∅)
  have key : ∀ s t : Side, Side.select s (z0 (P := P) ∅) (z1 ∅) = Side.select t (z0 ∅) (z1 ∅) →
      s = t := by
    intro s t hst
    cases s <;> cases t
    · rfl
    · exact absurd hst (z0_ne_z1 ∅)
    · exact absurd hst.symm (z0_ne_z1 ∅)
    · rfl
  funext s
  cases s
  · exact key _ _ (congrArg Prod.fst e)
  · exact key _ _ (congrArg Prod.snd e)

/-! ## T1: the maximal law-keeping value maps -/

section Routing

variable {P : FaultPolicy L} {r : L}

/-- `close discard`: dispose `r`, then forward the discard answer. -/
abbrev closeD (P : FaultPolicy L) (r : L) : PortCmd P r := (OnePort.close .discard).den P r

/-- The discard close meets the four laws. -/
theorem closeD_laws : Laws (closeD P r) := (onePort_iff_laws _).mp ⟨_, rfl⟩

/-- T1, (1) to (2): a value map that keeps every lawful command keeps the two closes. -/
theorem closes_of_preserves {h : ValMap P} (hc : ∀ c : PortCmd P r, Laws c → Laws (precomp c h)) :
    Laws (precomp (j0 P r) h) ∧ Laws (precomp (closeD P r) h) :=
  ⟨hc _ j0_laws, hc _ closeD_laws⟩

/-- T1, (2) to (3): a value map that keeps the two closes is one routing at every footprint
without `r`. The own word fixes `n = 0`; prefix cancellation fixes each coordinate. -/
theorem route_of_closes {h : ValMap P} (h0 : Laws (precomp (j0 P r) h))
    (h1 : Laws (precomp (closeD P r) h)) : ∃ ρ : Route, ∀ K, r ∉ K → h K = H P ρ K := by
  obtain ⟨n, s, hs⟩ := laws_tail h0
  obtain ⟨m, t, ht⟩ := laws_tail h1
  refine ⟨fun | .force => s | .discard => t, fun K hK => funext fun p => ?_⟩
  have e1 := (pre_inj (hs K hK p.1 p.2)).2
  have e2 := (pre_inj (ht K hK p.1 p.2)).2
  exact Prod.ext e1 e2

/-- T1, (3) to (1): a routing at every footprint without `r` keeps every lawful command. -/
theorem preserves_of_route {h : ValMap P} (hr : ∃ ρ : Route, ∀ K, r ∉ K → h K = H P ρ K) :
    ∀ c : PortCmd P r, Laws c → Laws (precomp c h) := by
  obtain ⟨ρ, hρ⟩ := hr
  intro c hc
  have e : precomp c h = precomp c (H P ρ) := by
    funext K hK f d
    simp only [precomp, hρ K hK]
  rw [e]
  exact H_closed hc ρ

/-- T1. For a value map `h` and every fault policy, three statements are equivalent:
`h` keeps the four laws of every lawful command; `h` keeps the laws of `close force` and
`close discard`; `h` is one uniform routing at every footprint without `r`. -/
theorem routing_iff (h : ValMap P) :
    ((∀ c : PortCmd P r, Laws c → Laws (precomp c h)) ↔
        (Laws (precomp (j0 P r) h) ∧ Laws (precomp (closeD P r) h))) ∧
      ((Laws (precomp (j0 P r) h) ∧ Laws (precomp (closeD P r) h)) ↔
        ∃ ρ : Route, ∀ K, r ∉ K → h K = H P ρ K) :=
  ⟨⟨closes_of_preserves, fun h2 => preserves_of_route (route_of_closes h2.1 h2.2)⟩,
    ⟨fun h2 => route_of_closes h2.1 h2.2,
      fun h3 => closes_of_preserves (preserves_of_route h3)⟩⟩

/-- `hSwap` is not a routing: by T1 it would keep `j0`, but `j0 ∘ hSwap = j2`. -/
theorem hSwap_not_route {k : L} (hk : k ≠ r) :
    ¬ ∃ ρ : Route, ∀ K, r ∉ K → hSwap P k K = H P ρ K := by
  intro hr
  have := preserves_of_route hr (j0 P r) j0_laws
  rw [j0_comp_h_eq_j2] at this
  exact j2_not_oneEntry hk this.oneEntry

end Routing

/-! ## T2: uniform projections from two-pair relations -/

section Relational

variable {P : FaultPolicy L}

/-- A selector family: one answer from two answers at every footprint. -/
abbrev Sel (P : FaultPolicy L) : Type := ∀ K : Finset L, Ans P K → Ans P K → Ans P K

/-- `q` keeps every heterogeneous relation between two footprints. -/
def RelPres (q : Sel P) : Prop :=
  ∀ (K K' : Finset L) (R : Ans P K → Ans P K' → Prop) (f : Ans P K) (f' : Ans P K')
    (d : Ans P K) (d' : Ans P K'), R f f' → R d d' → R (q K f d) (q K' f' d')

/-- `q` keeps every relation at one footprint at a time. -/
def RelPresAt (q : Sel P) : Prop :=
  ∀ (K : Finset L) (R : Ans P K → Ans P K → Prop) (f f' d d' : Ans P K),
    R f f' → R d d' → R (q K f d) (q K f' d')

/-- The two-pair reduction at one footprint: a selector that keeps `{(u,f),(v,d)}` and
`{(u,u),(v,v)}` for the reference pair `u = z0`, `v = z1` at `K₀` agrees with one projection
at `K`. -/
theorem select_of_pairs {K₀ K : Finset L} {q₀ : Ans P K₀ → Ans P K₀ → Ans P K₀}
    {qK : Ans P K → Ans P K → Ans P K}
    (h0 : q₀ (z0 K₀) (z1 K₀) = z0 K₀ ∨ q₀ (z0 K₀) (z1 K₀) = z1 K₀)
    (h1 : ∀ f d, (q₀ (z0 K₀) (z1 K₀) = z0 K₀ ∧ qK f d = f) ∨
      (q₀ (z0 K₀) (z1 K₀) = z1 K₀ ∧ qK f d = d)) :
    ∃ s : Side, ∀ f d, qK f d = Side.select s f d := by
  rcases h0 with e | e
  · refine ⟨.force, fun f d => ?_⟩
    rcases h1 f d with ⟨-, h⟩ | ⟨h, -⟩
    · exact h
    · exact absurd (e.symm.trans h) (z0_ne_z1 K₀)
  · refine ⟨.discard, fun f d => ?_⟩
    rcases h1 f d with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd (h.symm.trans e) (z0_ne_z1 K₀)
    · exact h

/-- T2. A selector family keeps every heterogeneous relation if and only if it is one
uniform projection. Two-pair relations with the reference pair at `∅` suffice. -/
theorem rel_projection_iff (q : Sel P) :
    RelPres q ↔ ∃ s : Side, ∀ K f d, q K f d = Side.select s f d := by
  constructor
  · intro hq
    have h0 := hq ∅ ∅ (fun a b => (a = z0 ∅ ∧ b = z0 ∅) ∨ (a = z1 ∅ ∧ b = z1 ∅))
      (z0 ∅) (z0 ∅) (z1 ∅) (z1 ∅) (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
    have h0' : q ∅ (z0 ∅) (z1 ∅) = z0 ∅ ∨ q ∅ (z0 ∅) (z1 ∅) = z1 ∅ := by
      rcases h0 with ⟨e, -⟩ | ⟨e, -⟩
      · exact Or.inl e
      · exact Or.inr e
    rcases h0' with e | e
    · refine ⟨.force, fun K f d => ?_⟩
      rcases hq ∅ K (fun a b => (a = z0 ∅ ∧ b = f) ∨ (a = z1 ∅ ∧ b = d)) (z0 ∅) f (z1 ∅) d
        (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd (e.symm.trans h) (z0_ne_z1 ∅)
    · refine ⟨.discard, fun K f d => ?_⟩
      rcases hq ∅ K (fun a b => (a = z0 ∅ ∧ b = f) ∨ (a = z1 ∅ ∧ b = d)) (z0 ∅) f (z1 ∅) d
        (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd (h.symm.trans e) (z0_ne_z1 ∅)
      · exact h
  · rintro ⟨s, hs⟩ K K' R f f' d d' hf hd
    rw [hs, hs]
    cases s
    · exact hf
    · exact hd

/-- With relations at one footprint at a time, the test gives one projection per footprint. The
projection may depend on the footprint. -/
theorem perFootprint_iff (q : Sel P) :
    RelPresAt q ↔ ∀ K, ∃ s : Side, ∀ f d, q K f d = Side.select s f d := by
  constructor
  · intro hq K
    have h0 := hq K (fun a b => (a = z0 K ∧ b = z0 K) ∨ (a = z1 K ∧ b = z1 K))
      (z0 K) (z0 K) (z1 K) (z1 K) (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
    rcases h0 with ⟨e, -⟩ | ⟨e, -⟩
    · refine ⟨.force, fun f d => ?_⟩
      rcases hq K (fun a b => (a = z0 K ∧ b = f) ∨ (a = z1 K ∧ b = d)) (z0 K) f (z1 K) d
        (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd (e.symm.trans h) (z0_ne_z1 K)
    · refine ⟨.discard, fun f d => ?_⟩
      rcases hq K (fun a b => (a = z0 K ∧ b = f) ∨ (a = z1 K ∧ b = d)) (z0 K) f (z1 K) d
        (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩) with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd (h.symm.trans e) (z0_ne_z1 K)
      · exact h
  · intro hq K R f f' d d' hf hd
    obtain ⟨s, hs⟩ := hq K
    rw [hs, hs]
    cases s
    · exact hf
    · exact hd

/-- On the two coordinates of a value map, the relational test gives exactly the four
routings, at every footprint. -/
theorem rel_routing_iff (h : ValMap P) :
    (RelPres (fun K f d => (h K (f, d)).1) ∧ RelPres (fun K f d => (h K (f, d)).2)) ↔
      ∃ ρ : Route, ∀ K, h K = H P ρ K := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨s, hs⟩ := (rel_projection_iff _).mp h1
    obtain ⟨t, ht⟩ := (rel_projection_iff _).mp h2
    exact ⟨fun | .force => s | .discard => t, fun K => funext fun p =>
      Prod.ext (hs K p.1 p.2) (ht K p.1 p.2)⟩
  · rintro ⟨ρ, hρ⟩
    refine ⟨(rel_projection_iff _).mpr ⟨ρ .force, fun K f d => ?_⟩,
      (rel_projection_iff _).mpr ⟨ρ .discard, fun K f d => ?_⟩⟩
    · simp only [hρ]
      rfl
    · simp only [hρ]
      rfl

/-- The selector of `j4`: force at a footprint of even size, discard at odd size. -/
def jSel (P : FaultPolicy L) : Sel P := fun K f d => if K.card % 2 = 0 then f else d

/-- `j4` is the own prefix `dispose r` of its selector. -/
theorem j4_eq_jSel {r : L} (K : Finset L) (hK : r ∉ K) (f d : Ans P K) :
    j4 P r K hK f d = pre hK 0 (jSel P K f d) := by
  unfold j4 jSel
  split_ifs <;> rfl

/-- Relations at one footprint at a time admit the footprint-dependent projection of `j4`;
heterogeneous relations exclude it. -/
theorem perFootprint_admits_j4 (k : L) : RelPresAt (jSel P) ∧ ¬ RelPres (jSel P) := by
  refine ⟨(perFootprint_iff _).mpr fun K => ?_, fun h => ?_⟩
  · by_cases he : K.card % 2 = 0
    · exact ⟨.force, fun f d => by simp only [jSel, if_pos he]; rfl⟩
    · exact ⟨.discard, fun f d => by simp only [jSel, if_neg he]; rfl⟩
  · obtain ⟨s, hs⟩ := (rel_projection_iff _).mp h
    have e0 := hs ∅ (z0 ∅) (z1 ∅)
    have e1 := hs {k} (z0 {k}) (z1 {k})
    simp only [jSel, Finset.card_empty, Nat.zero_mod, if_true, Finset.card_singleton,
      Nat.one_mod, one_ne_zero, if_false] at e0 e1
    cases s
    · exact z0_ne_z1 {k} e1.symm
    · exact z0_ne_z1 ∅ e0

end Relational

/-! ## T2 lifted: a relational form of the four laws -/

section Lifted

variable {P : FaultPolicy L} {r : L}

/-- `Lift R`: the pairs `(pre n a, pre n a')` with one use count `n` and `(a, a') ∈ R`. -/
def Lift {K K' : Finset L} (hK : r ∉ K) (hK' : r ∉ K') (R : Ans P K → Ans P K' → Prop)
    (x : Ans P (insert r K)) (y : Ans P (insert r K')) : Prop :=
  ∃ n a a', R a a' ∧ x = pre hK n a ∧ y = pre hK' n a'

/-- The lifted relational test: related inputs give lifted related outputs. -/
def LiftTest (c : PortCmd P r) : Prop :=
  ∀ (K : Finset L) (hK : r ∉ K) (K' : Finset L) (hK' : r ∉ K')
    (R : Ans P K → Ans P K' → Prop) (f : Ans P K) (f' : Ans P K') (d : Ans P K) (d' : Ans P K'),
    R f f' → R d d' → Lift hK hK' R (c K hK f d) (c K' hK' f' d')

/-- T2 lifted: the lifted relational test is equivalent to the four laws, for every
fault policy. -/
theorem laws_iff_lifted (c : PortCmd P r) : LiftTest c ↔ Laws c := by
  constructor
  · intro hc
    have h0 : r ∉ (∅ : Finset L) := Finset.notMem_empty r
    obtain ⟨n, a, a', ha, e, -⟩ := hc ∅ h0 ∅ h0
      (fun a b => (a = z0 ∅ ∧ b = z0 ∅) ∨ (a = z1 ∅ ∧ b = z1 ∅)) _ _ _ _
      (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
    obtain ⟨s, rfl⟩ : ∃ s, a = Side.select s (z0 ∅) (z1 ∅) := by
      rcases ha with ⟨rfl, -⟩ | ⟨rfl, -⟩
      · exact ⟨.force, rfl⟩
      · exact ⟨.discard, rfl⟩
    refine tail_laws (n := n) (s := s) fun K hK f d => ?_
    obtain ⟨m, b, b', hb, e1, e2⟩ := hc ∅ h0 K hK
      (fun a b => (a = z0 ∅ ∧ b = f) ∨ (a = z1 ∅ ∧ b = d)) (z0 ∅) f (z1 ∅) d
      (Or.inl ⟨rfl, rfl⟩) (Or.inr ⟨rfl, rfl⟩)
    obtain ⟨rfl, hab⟩ := pre_inj (e.symm.trans e1)
    rw [e2]
    congr 1
    cases s
    · rcases hb with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · exact absurd (hab.trans h) (z0_ne_z1 ∅)
    · rcases hb with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd (hab.trans h).symm (z0_ne_z1 ∅)
      · exact h
  · intro h K hK K' hK' R f f' d d' hf hd
    obtain ⟨n, s, hc⟩ := laws_tail h
    refine ⟨n, Side.select s f d, Side.select s f' d', ?_, hc K hK f d, hc K' hK' f' d'⟩
    cases s
    · exact hf
    · exact hd

end Lifted

/-! ## T6 locality: the refusal and divergence probe -/

section Probe

variable {P : FaultPolicy L} {r : L}

/-- A run from `insert r ∅` runs from `insert r K` with the frame `K`. -/
theorem run_frame_r {K J : Finset L} (hK : r ∉ K) (τ : Path ud (insert r ∅) J) :
    (ud : Sig L).run (insert r K) τ.1 = some (J ∪ K) := by
  have hd : Disjoint (insert r ∅) K := by simpa using hK
  have h := (ud : Sig L).run_frame hd τ.2
  rwa [show insert r ∅ ∪ K = insert r K by simp] at h

/-- The partial frame on refusal and divergence: it lifts a payload-free answer at
`insert r ∅` to `insert r K` and keeps the path. It is undefined at normal and fault answers,
so it needs no fault-policy condition. -/
def frRD {K : Finset L} (hK : r ∉ K) : Ans P (insert r ∅) → Option (Ans P (insert r K))
  | .refuse J τ => some (.refuse (J ∪ K) ⟨τ.1, run_frame_r hK τ⟩)
  | .diverge J τ => some (.diverge (J ∪ K) ⟨τ.1, run_frame_r hK τ⟩)
  | _ => none

/-- The partial frame keeps the refusal tag. -/
theorem frRD_refuses {K : Finset L} {hK : r ∉ K} {x : Ans P (insert r ∅)}
    {y : Ans P (insert r K)} (h : frRD hK x = some y) : refuses y = refuses x := by
  cases x <;> simp only [frRD, reduceCtorEq, Option.some.injEq] at h <;> subst h <;> rfl

/-- A prefixed reference answer refuses exactly when the force port is selected. -/
theorem refuses_pre {K : Finset L} (hK : r ∉ K) (n : ℕ) (s : Side) :
    refuses (pre hK n (Side.select s (z0 (P := P) K) (z1 K))) = decide (s = .force) := by
  cases s <;> rfl

/-- The probe equation: at every footprint the reference input gives the partial frame of the
answer at `∅`. -/
def Probe (c : PortCmd P r) : Prop :=
  ∀ K (hK : r ∉ K),
    frRD hK (c ∅ (Finset.notMem_empty r) (z0 ∅) (z1 ∅)) = some (c K hK (z0 K) (z1 K))

/-- T6 locality diagnostic: `Sealed`, `OneEntry`, `Causal` and the probe equation give
`UniformChoice`, for every fault policy. -/
theorem uniform_of_probe {c : PortCmd P r} (hs : Sealed c) (he : OneEntry c) (hc : Causal c)
    (hp : Probe c) : UniformChoice c := by
  obtain ⟨n, hn⟩ := sealed_causal_shape hs hc
  have side : ∀ K (hK : r ∉ K), ∃ s, ∀ f d, c K hK f d = pre hK n (Side.select s f d) := by
    intro K hK
    rcases tail_of_entry (hn K hK) (he K hK) with h | h
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩
  have h0 : r ∉ (∅ : Finset L) := Finset.notMem_empty r
  obtain ⟨s0, hs0⟩ := side ∅ h0
  have key : ∀ K (hK : r ∉ K) (f d : Ans P K), c K hK f d = pre hK n (Side.select s0 f d) := by
    intro K hK
    obtain ⟨s, hsK⟩ := side K hK
    have hpK := frRD_refuses (hp K hK)
    rw [hs0, hsK, refuses_pre, refuses_pre] at hpK
    have hss : s = s0 := by cases s <;> cases s0 <;> simp_all
    subst hss
    exact hsK
  intro K hK K' hK'
  have h1 := reads_of_tail (key K hK)
  have h2 := reads_of_tail (key K' hK')
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

/-- `j4` fails the probe: its answer at `{k}` diverges where its answer at `∅` refuses. -/
theorem j4_not_probe {k : L} (hk : k ≠ r) : ¬ Probe (j4 P r) := by
  intro h
  have e := frRD_refuses (h {k} (not_mem_singleton hk))
  rw [j4_eq_jSel, j4_eq_jSel] at e
  simp only [jSel, Finset.card_empty, Nat.zero_mod, if_true, Finset.card_singleton,
    Nat.one_mod, one_ne_zero, if_false] at e
  simp [refuses, pre, T.after] at e

end Probe

/-! ## T4 at the tail profile -/

section Tail

variable {P : FaultPolicy L} {r : L}

/-- An enriched tail play at `K`: the controller's own path, the entered port, and the body
answer that the controller relays. -/
structure TailPlay (P : FaultPolicy L) (r : L) (K : Finset L) where
  /-- The controller's path before the entry. -/
  word : Path ud (insert r K) K
  /-- The controller acts only on `r`. -/
  own : ∀ a ∈ word.1, onR r a = true
  /-- The entered port. -/
  side : Side
  /-- The relayed body answer. -/
  body : Ans P K

/-- A tail strategy: one enriched play for each footprint and each pair of alternatives. -/
abbrev TailStrat (P : FaultPolicy L) (r : L) : Type :=
  ∀ K : Finset L, r ∉ K → Ans P K → Ans P K → TailPlay P r K

/-- Admission in the tail profile. The body answer is the selected alternative, relayed without
change. Before the entry the view is empty, so the controller word and the entered port depend
on no footprint and no alternative. -/
structure TailAdm (S : TailStrat P r) : Prop where
  relay : ∀ K (hK : r ∉ K) f d, (S K hK f d).body = Side.select (S K hK f d).side f d
  word : ∀ K (hK : r ∉ K) f d K' (hK' : r ∉ K') f' d',
    (S K hK f d).word.1 = (S K' hK' f' d').word.1
  side : ∀ K (hK : r ∉ K) f d K' (hK' : r ∉ K') f' d', (S K hK f d).side = (S K' hK' f' d').side

/-- The forgetful map `U`: the body answer after the controller word. The entry and relay
markers are dropped. -/
def U (S : TailStrat P r) : PortCmd P r := fun K hK f d => (S K hK f d).body.after (S K hK f d).word

/-- T4 at the tail profile: a one-port map meets the four laws if and only if it is `U`
of an admitted tail strategy, for every fault policy. -/
theorem tail_profile_iff_laws (c : PortCmd P r) :
    Laws c ↔ ∃ S : TailStrat P r, TailAdm S ∧ U S = c := by
  constructor
  · intro h
    obtain ⟨n, s, hc⟩ := laws_tail h
    refine ⟨fun K hK f d => ⟨ownPath hK n, ownWord_onR r n, s, Side.select s f d⟩,
      ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl, fun _ _ _ _ _ _ _ _ => rfl⟩, ?_⟩
    funext K hK f d
    exact (hc K hK f d).symm
  · rintro ⟨S, hS, rfl⟩
    have h0 : r ∉ (∅ : Finset L) := Finset.notMem_empty r
    let p0 := S ∅ h0 (z0 ∅) (z0 ∅)
    obtain ⟨n, hn⟩ := ownOnly_word h0 p0.word.1 p0.own p0.word.2
    refine tail_laws (n := n) (s := p0.side) fun K hK f d => ?_
    have hw : (S K hK f d).word = ownPath hK n :=
      Subtype.ext ((hS.word K hK f d ∅ h0 (z0 ∅) (z0 ∅)).trans hn)
    simp only [U, hw, hS.relay K hK f d, hS.side K hK f d ∅ h0 (z0 ∅) (z0 ∅)]
    rfl

/-- The tail profile and the one-port grammar give the same maps. -/
theorem onePort_iff_tail (c : PortCmd P r) :
    (∃ p : OnePort, p.den P r = c) ↔ ∃ S : TailStrat P r, TailAdm S ∧ U S = c :=
  (onePort_iff_laws c).trans (tail_profile_iff_laws c)

end Tail

end Minerva.Affect.TrajectoryRouting

/-! ## Axiom footprint -/

/-- info: 'Minerva.Affect.TrajectoryRouting.comp_cancel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.comp_cancel

/-- info: 'Minerva.Affect.TrajectoryRouting.after_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.after_inj

/-- info: 'Minerva.Affect.TrajectoryRouting.pre_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.pre_inj

/-- info: 'Minerva.Affect.TrajectoryRouting.z0_ne_z1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.z0_ne_z1

/-- info: 'Minerva.Affect.TrajectoryRouting.Route' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.Route

/-- info: 'Minerva.Affect.TrajectoryRouting.swapSide' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.swapSide

/-- info: 'Minerva.Affect.TrajectoryRouting.route_cases' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.route_cases

/-- info: 'Minerva.Affect.TrajectoryRouting.H' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.H

/-- info: 'Minerva.Affect.TrajectoryRouting.select_H' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.select_H

/-- info: 'Minerva.Affect.TrajectoryRouting.H_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.H_comp

/-- info: 'Minerva.Affect.TrajectoryRouting.precomp_H_H' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.precomp_H_H

/-- info: 'Minerva.Affect.TrajectoryRouting.precomp_H_den' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.precomp_H_den

/-- info: 'Minerva.Affect.TrajectoryRouting.nf_comp_H' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.nf_comp_H

/-- info: 'Minerva.Affect.TrajectoryRouting.H_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.H_closed

/-- info: 'Minerva.Affect.TrajectoryRouting.H_inj' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.H_inj

/-- info: 'Minerva.Affect.TrajectoryRouting.closeD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.closeD

/-- info: 'Minerva.Affect.TrajectoryRouting.closeD_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.closeD_laws

/-- info: 'Minerva.Affect.TrajectoryRouting.closes_of_preserves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.closes_of_preserves

/-- info: 'Minerva.Affect.TrajectoryRouting.route_of_closes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.route_of_closes

/-- info: 'Minerva.Affect.TrajectoryRouting.preserves_of_route' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.preserves_of_route

/-- info: 'Minerva.Affect.TrajectoryRouting.routing_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.routing_iff

/-- info: 'Minerva.Affect.TrajectoryRouting.hSwap_not_route' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.hSwap_not_route

/-- info: 'Minerva.Affect.TrajectoryRouting.Sel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.Sel

/-- info: 'Minerva.Affect.TrajectoryRouting.RelPres' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.RelPres

/-- info: 'Minerva.Affect.TrajectoryRouting.RelPresAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.RelPresAt

/-- info: 'Minerva.Affect.TrajectoryRouting.select_of_pairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.select_of_pairs

/-- info: 'Minerva.Affect.TrajectoryRouting.rel_projection_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.rel_projection_iff

/-- info: 'Minerva.Affect.TrajectoryRouting.perFootprint_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.perFootprint_iff

/-- info: 'Minerva.Affect.TrajectoryRouting.rel_routing_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.rel_routing_iff

/-- info: 'Minerva.Affect.TrajectoryRouting.jSel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.jSel

/-- info: 'Minerva.Affect.TrajectoryRouting.j4_eq_jSel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.j4_eq_jSel

/-- info: 'Minerva.Affect.TrajectoryRouting.perFootprint_admits_j4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.perFootprint_admits_j4

/-- info: 'Minerva.Affect.TrajectoryRouting.Lift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.Lift

/-- info: 'Minerva.Affect.TrajectoryRouting.LiftTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.LiftTest

/-- info: 'Minerva.Affect.TrajectoryRouting.laws_iff_lifted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.laws_iff_lifted

/-- info: 'Minerva.Affect.TrajectoryRouting.run_frame_r' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.run_frame_r

/-- info: 'Minerva.Affect.TrajectoryRouting.frRD' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.frRD

/-- info: 'Minerva.Affect.TrajectoryRouting.frRD_refuses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.frRD_refuses

/-- info: 'Minerva.Affect.TrajectoryRouting.refuses_pre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.refuses_pre

/-- info: 'Minerva.Affect.TrajectoryRouting.Probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.Probe

/-- info: 'Minerva.Affect.TrajectoryRouting.uniform_of_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.uniform_of_probe

/-- info: 'Minerva.Affect.TrajectoryRouting.j4_not_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.j4_not_probe

/-- info: 'Minerva.Affect.TrajectoryRouting.TailPlay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.TailPlay

/-- info: 'Minerva.Affect.TrajectoryRouting.TailStrat' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.TailStrat

/-- info: 'Minerva.Affect.TrajectoryRouting.TailAdm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.TailAdm

/-- info: 'Minerva.Affect.TrajectoryRouting.U' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.U

/-- info: 'Minerva.Affect.TrajectoryRouting.tail_profile_iff_laws' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.tail_profile_iff_laws

/-- info: 'Minerva.Affect.TrajectoryRouting.onePort_iff_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Affect.TrajectoryRouting.onePort_iff_tail
