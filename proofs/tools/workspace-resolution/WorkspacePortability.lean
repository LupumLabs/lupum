import WorkspaceResolution

/-!
# mechanization: cross-filesystem portability, whiteout overlays, provenance tries, and Lean 4.31 `SearchPath`

Discharges the core mathematical theorems and counterexamples on core
Lean 4.31.0 (no Mathlib, zero `sorry`), complementing `WorkspaceResolution.lean`:

1. Theorem P: exact cross-host and permutation portability iff singleton outcome union.
2. Theorem J: transitive join over-rejects portable workspaces (3-point Unicode `Å` witness).
3. H2 refutation: ASCII-only queries still fail under Kelvin `U+212A` candidates and Win32 reserved names.
4. Theorem O: whiteout overlays form a left-regular-band monoid; commutativity iff agreement on overlap.
5. Theorem C: exact boundary-path replacement preserves visible reachability even with cycles;
   immediate-edge restriction fails (`K -> X -> E`).
6. Theorem L and provenance trie vs minimal winner automaton: first-winner Moore machines lose
   shadowed overlaps that a 2-owner provenance trie (`TwoOwners`) detects.
7. Theorem I: shifted-language target geometry and non-necessity of `NoNestedSrcDirs`.
8. W8 sharpening: a recursive cone (`andSubmodules`) evades stem-only skip guards unless the
   admitted module alphabet excludes the skipped segment.
9. Lean 4.31 `SearchPath.findWithExt` directory-level prefix whiteout and `ModuleSetup.importArts` repair.
-/

namespace WorkspacePortability

open WorkspaceResolution

/-! ## 1. Theorem P: exact portability characterization -/

/-- Set of outcomes reachable across all hosts `fs` in `family`, all root orders with
identical root membership, and all nondeterministic local outcomes `step fs r m`. -/
def TotalOutcomes {Host Root Out : Type}
    (family : Host → Prop)
    (claims : Root → Bool)
    (step : Host → Root → Out → Prop)
    (fallback : Host → Out → Prop)
    (roots : List Root) (o : Out) : Prop :=
  ∃ fs, family fs ∧
    ∃ roots' : List Root, (∀ r, r ∈ roots' ↔ r ∈ roots) ∧
      match roots'.find? claims with
      | some r => step fs r o
      | none => fallback fs o

/-- Portability: every host, every membership-preserving root ordering, and every admissible
local/fallback outcome yields the exact same result `o`. -/
def Portable {Host Root Out : Type}
    (family : Host → Prop)
    (claims : Root → Bool)
    (step : Host → Root → Out → Prop)
    (fallback : Host → Out → Prop)
    (roots : List Root) : Prop :=
  ∃ o,
    (∃ fs, family fs ∧
      ∃ roots' : List Root, (∀ r, r ∈ roots' ↔ r ∈ roots) ∧
        match roots'.find? claims with
        | some r => step fs r o
        | none => fallback fs o) ∧
    ∀ fs, family fs →
      ∀ roots' : List Root, (∀ r, r ∈ roots' ↔ r ∈ roots) →
        ∀ o',
          (match roots'.find? claims with
           | some r => step fs r o'
           | none => fallback fs o') →
          o' = o

/-- Theorem P (exact portability): portability holds iff the combined outcome set
`TotalOutcomes` is a singleton `{o}`. -/
theorem portable_iff_singleton_outcomes {Host Root Out : Type}
    (family : Host → Prop)
    (claims : Root → Bool)
    (step : Host → Root → Out → Prop)
    (fallback : Host → Out → Prop)
    (roots : List Root) :
    Portable family claims step fallback roots ↔
      ∃ o, TotalOutcomes family claims step fallback roots o ∧
        ∀ o', TotalOutcomes family claims step fallback roots o' → o' = o := by
  constructor
  · rintro ⟨o, hwit, hall⟩
    refine ⟨o, hwit, ?_⟩
    rintro o' ⟨fs, hfs, roots', hsame, hout⟩
    exact hall fs hfs roots' hsame o' hout
  · rintro ⟨o, hwit, huniq⟩
    refine ⟨o, hwit, ?_⟩
    intro fs hfs roots' hsame o' hout
    exact huniq o' ⟨fs, hfs, roots', hsame, hout⟩

/-- Claimant phantom freedom: with an exact host in `family` and a unique claimant holding
physical paths `tree`, lookup is portable across all hosts in `family` iff no distinct
physical path `p ≠ target` collides with `target` under any host equivalence `eqv fs`. -/
def HostMatches {Path Host : Type} (eqv : Host → Path → Path → Prop)
    (tree : List Path) (fs : Host) (target : Path) (res : Option Path) : Prop :=
  match res with
  | some p => p ∈ tree ∧ eqv fs p target
  | none => ∀ p ∈ tree, ¬ eqv fs p target

theorem claimant_portable_iff_no_phantom {Path Host : Type}
    (family : Host → Prop) (exactHost : Host)
    (eqv : Host → Path → Path → Prop)
    (hexact : ∀ p q, eqv exactHost p q ↔ p = q)
    (hrefl : ∀ fs, family fs → ∀ p, eqv fs p p)
    (tree : List Path) (target : Path) :
    (∃ o, HostMatches eqv tree exactHost target o ∧
      ∀ fs, family fs → ∀ o', HostMatches eqv tree fs target o' → o' = o) ↔
    (∀ fs, family fs → ∀ p ∈ tree, eqv fs p target → p = target) := by
  constructor
  · rintro ⟨o, hex, hall⟩ fs hfs p hp heq
    have hso : some p = o := hall fs hfs (some p) ⟨hp, heq⟩
    rw [← hso] at hex
    exact (hexact p target).mp hex.2
  · intro hno
    by_cases hmem : target ∈ tree
    · refine ⟨some target, ⟨hmem, (hexact target target).mpr rfl⟩, ?_⟩
      intro fs hfs o' ho'
      cases o' with
      | some p =>
        have hpeq := hno fs hfs p ho'.1 ho'.2
        exact congrArg some hpeq
      | none =>
        exact absurd (hrefl fs hfs target) (ho' target hmem)
    · refine ⟨none, ?_, ?_⟩
      · intro p hp heq
        exact hmem (((hexact p target).mp heq) ▸ hp)
      · intro fs hfs o' ho'
        cases o' with
        | none => rfl
        | some p =>
          have hpeq := hno fs hfs p ho'.1 ho'.2
          exact absurd (hpeq ▸ ho'.1) hmem

/-! ## 2. Theorem J: union of host equivalences vs transitive join (Unicode `Å` witness) -/

/-- Three Unicode spellings of the `Å` witness:
`u00C5` = `U+00C5` (`Å`, NFC),
`aUpperRing` = `A + U+030A` (NFD of `Å`),
`aLowerRing` = `a + U+030A` (casefolded NFD). -/
inductive UPoint where
  | u00C5
  | aUpperRing
  | aLowerRing
  deriving DecidableEq

/-- Three host comparators: exact bytes, NFD normalization, and case folding (without NFD). -/
inductive UHost where
  | exact
  | nfd
  | casefold
  deriving DecidableEq

def uHostEq : UHost → UPoint → UPoint → Bool
  | .exact, x, y => decide (x = y)
  | .nfd, .u00C5, .aUpperRing => true
  | .nfd, .aUpperRing, .u00C5 => true
  | .nfd, x, y => decide (x = y)
  | .casefold, .aUpperRing, .aLowerRing => true
  | .casefold, .aLowerRing, .aUpperRing => true
  | .casefold, x, y => decide (x = y)

/-- Transitive closure (`~_join`) of the union of `{exact, nfd, casefold}` equivalences. -/
inductive JoinEq : UPoint → UPoint → Prop where
  | base (h : UHost) {x y : UPoint} : uHostEq h x y = true → JoinEq x y
  | trans {x y z : UPoint} : JoinEq x y → JoinEq y z → JoinEq x z

/-- Theorem J (union vs join): on sole file `aLowerRing` and query `u00C5`, every host in
`{exact, nfd, casefold}` disagrees (returns missing), so the workspace is strictly portable;
yet `JoinEq` links `u00C5 ~_nfd aUpperRing ~_casefold aLowerRing` and falsely rejects it. -/
theorem theorem_j_join_overrejects_unicode_witness :
    (∀ h : UHost, uHostEq h .aLowerRing .u00C5 = false) ∧
    JoinEq .u00C5 .aLowerRing := by
  refine ⟨?_, ?_⟩
  · intro h; cases h <;> decide
  · exact JoinEq.trans (y := .aUpperRing)
      (JoinEq.base .nfd (by decide))
      (JoinEq.base .casefold (by decide))

/-- Soundness direction: join-freedom always implies per-host union freedom. -/
theorem join_free_implies_union_free {α Host : Type}
    (eqv : Host → α → α → Prop)
    (join : α → α → Prop)
    (hsub : ∀ h x y, eqv h x y → join x y)
    {target : α} {tree : List α}
    (hjoinFree : ∀ p ∈ tree, join p target → p = target) :
    ∀ h, ∀ p ∈ tree, eqv h p target → p = target :=
  fun h p hp heq => hjoinFree p hp (hsub h p target heq)

/-! ## 3. H2 refutation: ASCII-only query fails on Kelvin candidate and Win32 reserved names -/

inductive CharAtom where
  | asciiK
  | asciiLowerK
  | kelvinSign -- U+212A
  | asciiCON   -- Win32 reserved device stem "CON"
  deriving DecidableEq

def isAsciiAtom : CharAtom → Bool
  | .kelvinSign => false
  | _ => true

def unicodeCasefold : CharAtom → CharAtom
  | .asciiK => .asciiLowerK
  | .kelvinSign => .asciiLowerK
  | x => x

def win32Valid : CharAtom → Bool
  | .asciiCON => false
  | _ => true

/-- H2 refutation:
(a) Restricting only the query (`asciiK`) to ASCII fails when an unrestricted physical
    candidate (`kelvinSign`, U+212A) exists: exact lookup misses, Unicode casefold matches.
(b) Even pure ASCII queries and files fail Win32 validity (`CON.lean`). -/
theorem h2_ascii_query_only_insufficient :
    (isAsciiAtom .asciiK = true ∧
     isAsciiAtom .kelvinSign = false ∧
     decide (CharAtom.kelvinSign = CharAtom.asciiK) = false ∧
     unicodeCasefold .kelvinSign = unicodeCasefold .asciiK) ∧
    (isAsciiAtom .asciiCON = true ∧ win32Valid .asciiCON = false) := by
  decide

/-! ## 4. Theorem O: prioritized whiteout overlays form a left-regular-band monoid -/

/-- Overlay payload: `none` = unclaimed (transparent), `some none` = explicit whiteout,
`some (some v)` = bound to value `v`. -/
abbrev Overlay (K V : Type) := K → Option (Option V)

def Overlay.empty {K V : Type} : Overlay K V := fun _ => none

/-- Left-biased prioritized overlay: `a` wins whenever `a k` is defined (including whiteout). -/
def Overlay.comp {K V : Type} (a b : Overlay K V) : Overlay K V :=
  fun k => match a k with
    | some x => some x
    | none => b k

theorem overlay_empty_left {K V : Type} (a : Overlay K V) :
    Overlay.comp Overlay.empty a = a := by
  funext k; rfl

theorem overlay_empty_right {K V : Type} (a : Overlay K V) :
    Overlay.comp a Overlay.empty = a := by
  funext k; simp only [Overlay.comp, Overlay.empty]; cases a k <;> rfl

theorem overlay_assoc {K V : Type} (a b c : Overlay K V) :
    Overlay.comp (Overlay.comp a b) c = Overlay.comp a (Overlay.comp b c) := by
  funext k; simp only [Overlay.comp]; cases a k <;> rfl

theorem overlay_idemp {K V : Type} (a : Overlay K V) :
    Overlay.comp a a = a := by
  funext k; simp only [Overlay.comp]; cases a k <;> rfl

/-- Theorem O (left-regular-band law): `(a |> b) |> a = a |> b`. -/
theorem overlay_left_regular_band {K V : Type} (a b : Overlay K V) :
    Overlay.comp (Overlay.comp a b) a = Overlay.comp a b := by
  funext k; simp only [Overlay.comp]
  cases a k with
  | some x => rfl
  | none => cases b k <;> rfl

/-- Exact commutativity criterion: `a |> b = b |> a` iff `a` and `b` agree on every key
where both are defined (including agreement on whiteouts). -/
def AgreeOnOverlap {K V : Type} (a b : Overlay K V) : Prop :=
  ∀ k x y, a k = some x → b k = some y → x = y

theorem overlay_comm_iff {K V : Type} (a b : Overlay K V) :
    Overlay.comp a b = Overlay.comp b a ↔ AgreeOnOverlap a b := by
  constructor
  · intro hcomm k x y ha hb
    have hk := congrFun hcomm k
    simp only [Overlay.comp, ha, hb] at hk
    injection hk
  · intro hagree
    funext k
    simp only [Overlay.comp]
    cases ha : a k with
    | none => cases b k <;> rfl
    | some x =>
      cases hb : b k with
      | none => rfl
      | some y => exact congrArg some (hagree k x y ha hb)

/-- Whiteout transparency counterexample: an upper whiteout (`some none`) suppresses a lower
binding (`some (some 1)`) and does NOT commute with it. -/
theorem overlay_whiteout_suppresses_lower :
    let upper : Overlay Unit Nat := fun _ => some none
    let lower : Overlay Unit Nat := fun _ => some (some 1)
    Overlay.comp upper lower () = some none ∧
    Overlay.comp lower upper () = some (some 1) ∧
    Overlay.comp upper lower ≠ Overlay.comp lower upper := by
  refine ⟨rfl, rfl, ?_⟩
  intro h
  have h0 := congrFun h ()
  cases h0

/-! ## 5. Theorem C: exact compositional boundary-path replacement (with cycles!) -/

/-- Nonempty directed reachability (`E+`) in a directed graph `E : V → V → Prop`. -/
inductive Reach {V : Type} (E : V → V → Prop) : V → V → Prop where
  | single {u v : V} : E u v → Reach E u v
  | step {u w v : V} : E u w → Reach E w v → Reach E u v

theorem reach_trans {V : Type} {E : V → V → Prop} {u w v : V}
    (h1 : Reach E u w) (h2 : Reach E w v) : Reach E u v := by
  induction h1 with
  | single e => exact Reach.step e h2
  | step e _ ih => exact Reach.step e (ih h2)

/-- Union of two edge relations. -/
def EdgeUnion {V : Type} (E1 E2 : V → V → Prop) (u v : V) : Prop :=
  E1 u v ∨ E2 u v

/-- A path in `G_P` whose strict internal vertices all satisfy `hidden` (so every vertex
visited after `u` and before `v` is hidden). Direct edges in `G_P` have 0 internal vertices. -/
inductive InternalPath {V : Type} (hidden : V → Prop) (GP : V → V → Prop) : V → V → Prop where
  | edge {u v : V} : GP u v → InternalPath hidden GP u v
  | via {u w v : V} : GP u w → hidden w → InternalPath hidden GP w v → InternalPath hidden GP u v

/-- Boundary summary `S_P` of hidden-subgraph `G_P`: visible-to-visible pairs connected by
an internal path in `G_P` through hidden vertices only. -/
def BoundarySummary {V : Type} (hidden : V → Prop) (GP : V → V → Prop) (u v : V) : Prop :=
  ¬ hidden u ∧ ¬ hidden v ∧ InternalPath hidden GP u v

theorem internalPath_to_reach {V : Type} {hidden : V → Prop} {GP GC : V → V → Prop}
    {u v : V} (hp : InternalPath hidden GP u v) : Reach (EdgeUnion GP GC) u v := by
  induction hp with
  | edge e => exact Reach.single (Or.inl e)
  | via e _ _ ih => exact Reach.step (Or.inl e) ih

/-- Key decomposition lemma: assuming `GC` only touches visible vertices (`¬ hidden`), any
path in `GP ∪ GC` from `x` to visible `v` either starts with an internal `GP`-path to a
visible waypoint followed by a compressed path, or directly compresses when `x` is visible. -/
private theorem compress_aux {V : Type} {hidden : V → Prop} {GP GC : V → V → Prop}
    (hGC : ∀ a b, GC a b → ¬ hidden a ∧ ¬ hidden b)
    {x v : V} (hr : Reach (EdgeUnion GP GC) x v) (hv : ¬ hidden v) :
    (∀ u, ¬ hidden u → InternalPath hidden GP u x →
      Reach (EdgeUnion GC (BoundarySummary hidden GP)) u v) ∧
    (¬ hidden x → Reach (EdgeUnion GC (BoundarySummary hidden GP)) x v) := by
  induction hr with
  | @single a b hab =>
    cases hab with
    | inl hgp =>
      constructor
      · intro u hu hux
        -- If `a` is hidden, extend `u ~> a -> b` into one internal path `u ~> b`.
        -- Wait: we only need the `hidden a` case when chained from an earlier step,
        -- and when `¬ hidden a` we compose two summary edges `u ~> a` and `a -> b`.
        by_cases ha : hidden a
        · -- Extend internal path `hux` by appending edge `hgp` through hidden `a`.
          have hcat : ∀ {s t : V}, InternalPath hidden GP s t → hidden t → GP t b →
              InternalPath hidden GP s b := by
            intro s t hp
            induction hp with
            | edge e => intro ht eb; exact InternalPath.via e ht (InternalPath.edge eb)
            | via e hw _ ih => intro ht eb; exact InternalPath.via e hw (ih ht eb)
          exact Reach.single (Or.inr ⟨hu, hv, hcat hux ha hgp⟩)
        · exact Reach.step (Or.inr ⟨hu, ha, hux⟩) (Reach.single (Or.inr ⟨ha, hv, InternalPath.edge hgp⟩))
      · intro ha
        exact Reach.single (Or.inr ⟨ha, hv, InternalPath.edge hgp⟩)
    | inr hgc =>
      have ⟨ha, _⟩ := hGC a b hgc
      constructor
      · intro u hu hux
        exact Reach.step (Or.inr ⟨hu, ha, hux⟩) (Reach.single (Or.inl hgc))
      · intro _
        exact Reach.single (Or.inl hgc)
  | @step a w b haw hwb ih =>
    have ⟨ih_int, ih_vis⟩ := ih hv
    cases haw with
    | inl hgp =>
      constructor
      · intro u hu hua
        by_cases ha : hidden a
        · have hcat : ∀ {s t : V}, InternalPath hidden GP s t → hidden t → GP t w →
              InternalPath hidden GP s w := by
            intro s t hp
            induction hp with
            | edge e => intro ht ew; exact InternalPath.via e ht (InternalPath.edge ew)
            | via e hw _ ih' => intro ht ew; exact InternalPath.via e hw (ih' ht ew)
          exact ih_int u hu (hcat hua ha hgp)
        · exact Reach.step (Or.inr ⟨hu, ha, hua⟩) (ih_int a ha (InternalPath.edge hgp))
      · intro ha
        exact ih_int a ha (InternalPath.edge hgp)
    | inr hgc =>
      have ⟨ha, hw⟩ := hGC a w hgc
      constructor
      · intro u hu hua
        exact Reach.step (Or.inr ⟨hu, ha, hua⟩) (Reach.step (Or.inl hgc) (ih_vis hw))
      · intro _
        exact Reach.step (Or.inl hgc) (ih_vis hw)

/-- Theorem C (exact compositional boundary-path replacement): for ANY directed graphs `GP`
and `GC` (including arbitrary cycles inside `GP` or across `GP`/`GC`), provided `GC` only
connects visible vertices, visible-to-visible reachability in `GP ∪ GC` equals reachability
in `GC ∪ BoundarySummary hidden GP`. -/
theorem boundary_path_replacement_exact {V : Type} {hidden : V → Prop} {GP GC : V → V → Prop}
    (hGC : ∀ a b, GC a b → ¬ hidden a ∧ ¬ hidden b)
    {u v : V} (hu : ¬ hidden u) (hv : ¬ hidden v) :
    Reach (EdgeUnion GP GC) u v ↔ Reach (EdgeUnion GC (BoundarySummary hidden GP)) u v := by
  constructor
  · intro hr
    exact (compress_aux hGC hr hv).2 hu
  · intro hr
    induction hr with
    | single e =>
      cases e with
      | inl hgc => exact Reach.single (Or.inr hgc)
      | inr hsum => exact internalPath_to_reach hsum.2.2
    | step e _ ih =>
      cases e with
      | inl hgc => exact Reach.step (Or.inr hgc) (ih (hGC _ _ hgc).2 hv)
      | inr hsum => exact reach_trans (internalPath_to_reach hsum.2.2) (ih hsum.2.1 hv)

/-- Counterexample showing immediate-edge boundary restriction is unsound:
in `K -> X -> E` (with `X` hidden), retaining only visible-to-visible edges of `GP` loses
reachability `K -> E`, whereas `BoundarySummary` retains it. -/
inductive V3 where | K | X | E deriving DecidableEq

def hiddenV3 (v : V3) : Prop := v = .X
def gpV3 (u v : V3) : Prop := (u = .K ∧ v = .X) ∨ (u = .X ∧ v = .E)
def immediateGP (u v : V3) : Prop := ¬ hiddenV3 u ∧ ¬ hiddenV3 v ∧ gpV3 u v

theorem immediate_boundary_edge_insufficient :
    Reach gpV3 .K .E ∧
    BoundarySummary hiddenV3 gpV3 .K .E ∧
    ¬ Reach immediateGP .K .E := by
  refine ⟨?_, ?_, ?_⟩
  · exact Reach.step (Or.inl ⟨rfl, rfl⟩) (Reach.single (Or.inr ⟨rfl, rfl⟩))
  · refine ⟨(fun h => by cases h), (fun h => by cases h), ?_⟩
    exact InternalPath.via (Or.inl ⟨rfl, rfl⟩) rfl (InternalPath.edge (Or.inr ⟨rfl, rfl⟩))
  · intro hr
    cases hr with
    | single h =>
      rcases h with ⟨_, hne, hgp⟩
      rcases hgp with ⟨_, hxe⟩ | ⟨hkx, _⟩
      · exact hne hxe
      · cases hkx
    | step h _ =>
      rcases h with ⟨_, hnw, hgp⟩
      rcases hgp with ⟨_, hwx⟩ | ⟨hkx, _⟩
      · exact hnw hwx
      · cases hkx

/-! ## 6. Theorem L: 2-owner provenance trie vs minimal winner automaton -/

/-- Exact provenance lattice tracking 0, 1, or >=2 distinct owners (matching `decision_core.rs`). -/
inductive TwoOwners (Owner : Type) where
  | none
  | one (o : Owner)
  | conflict (o1 o2 : Owner)
  deriving DecidableEq

def TwoOwners.join {Owner : Type} [DecidableEq Owner] :
    TwoOwners Owner → TwoOwners Owner → TwoOwners Owner
  | .none, x => x
  | x, .none => x
  | .one a, .one b => if a = b then .one a else .conflict a b
  | .conflict a b, _ => .conflict a b
  | .one _, .conflict a b => .conflict a b

/-- First-winner function of an ordered root list. -/
def firstWinner {Seg Owner : Type} [DecidableEq Seg]
    (roots : List (LocalRoot Seg Owner)) (m : ModName Seg) : Option Owner :=
  (roots.find? (fun r => r.claims m)).map (·.owner)

/-- Provenance accumulator across all roots in `roots`. -/
def provenanceOwners {Seg Owner : Type} [DecidableEq Seg] [DecidableEq Owner]
    (roots : List (LocalRoot Seg Owner)) (m : ModName Seg) : TwoOwners Owner :=
  roots.foldl (fun acc r => if r.claims m then acc.join (.one r.owner) else acc) .none

/-- Exact `TwoOwners` provenance invariant over a root list:
- `.none` iff no root claims `m`;
- `.one o` iff at least one root claims `m` and every claiming root has owner `o`;
- `.conflict o1 o2` iff `o1 ≠ o2` and both owners appear among claiming roots. -/
private def TwoOwnersSpec {Seg Owner : Type} [DecidableEq Seg]
    (roots : List (LocalRoot Seg Owner)) (m : ModName Seg) : TwoOwners Owner → Prop
  | .none => ∀ r ∈ roots, r.claims m = false
  | .one o =>
    (∃ r ∈ roots, r.claims m = true ∧ r.owner = o) ∧
    (∀ r ∈ roots, r.claims m = true → r.owner = o)
  | .conflict o1 o2 =>
    o1 ≠ o2 ∧
    (∃ r ∈ roots, r.claims m = true ∧ r.owner = o1) ∧
    (∃ r ∈ roots, r.claims m = true ∧ r.owner = o2)

private theorem provenance_foldl_sound {Seg Owner : Type} [DecidableEq Seg] [DecidableEq Owner]
    (roots : List (LocalRoot Seg Owner)) (m : ModName Seg) :
    ∀ (seen : List (LocalRoot Seg Owner)) (acc : TwoOwners Owner),
      TwoOwnersSpec seen m acc →
      TwoOwnersSpec (seen ++ roots) m
        (roots.foldl (fun a r => if r.claims m then a.join (.one r.owner) else a) acc) := by
  induction roots with
  | nil =>
    intro seen acc hacc
    simpa using hacc
  | cons r rest ih =>
    intro seen acc hacc
    simp only [List.foldl_cons]
    have hstep :
        TwoOwnersSpec (seen ++ [r]) m
          (if r.claims m then acc.join (.one r.owner) else acc) := by
      cases hcl : r.claims m with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        cases acc with
        | none =>
          intro x hx
          rcases List.mem_append.mp hx with hs | hr
          · exact hacc x hs
          · simp at hr; subst hr; exact hcl
        | one o =>
          refine ⟨?_, ?_⟩
          · rcases hacc.1 with ⟨x, hx, hxc, hxo⟩
            exact ⟨x, List.mem_append.mpr (Or.inl hx), hxc, hxo⟩
          · intro x hx hxc
            rcases List.mem_append.mp hx with hs | hr
            · exact hacc.2 x hs hxc
            · simp at hr; subst hr; rw [hcl] at hxc; cases hxc
        | conflict o1 o2 =>
          rcases hacc with ⟨hne, ⟨x1, hx1, c1, o1e⟩, ⟨x2, hx2, c2, o2e⟩⟩
          exact ⟨hne,
            ⟨x1, List.mem_append.mpr (Or.inl hx1), c1, o1e⟩,
            ⟨x2, List.mem_append.mpr (Or.inl hx2), c2, o2e⟩⟩
      | true =>
        simp only [↓reduceIte]
        cases acc with
        | none =>
          simp only [TwoOwners.join, TwoOwnersSpec]
          refine ⟨⟨r, by simp, hcl, rfl⟩, ?_⟩
          intro x hx hxc
          rcases List.mem_append.mp hx with hs | hr
          · rw [hacc x hs] at hxc; cases hxc
          · simp at hr; subst hr; rfl
        | one o =>
          simp only [TwoOwners.join]
          by_cases heq : o = r.owner
          · simp only [heq, ↓reduceIte, TwoOwnersSpec]
            refine ⟨⟨r, by simp, hcl, rfl⟩, ?_⟩
            intro x hx hxc
            rcases List.mem_append.mp hx with hs | hr
            · exact heq ▸ hacc.2 x hs hxc
            · simp at hr; subst hr; rfl
          · simp only [heq, ↓reduceIte, TwoOwnersSpec]
            rcases hacc.1 with ⟨x1, hx1, c1, o1e⟩
            exact ⟨heq,
              ⟨x1, List.mem_append.mpr (Or.inl hx1), c1, o1e⟩,
              ⟨r, by simp, hcl, rfl⟩⟩
        | conflict o1 o2 =>
          simp only [TwoOwners.join, TwoOwnersSpec]
          rcases hacc with ⟨hne, ⟨x1, hx1, c1, o1e⟩, ⟨x2, hx2, c2, o2e⟩⟩
          exact ⟨hne,
            ⟨x1, List.mem_append.mpr (Or.inl hx1), c1, o1e⟩,
            ⟨x2, List.mem_append.mpr (Or.inl hx2), c2, o2e⟩⟩
    have hnext := ih (seen ++ [r]) _ hstep
    simpa [List.append_assoc] using hnext

/-- Exact soundness of the 2-owner provenance lattice (`TwoOwners`). -/
theorem provenanceOwners_sound {Seg Owner : Type} [DecidableEq Seg] [DecidableEq Owner]
    (roots : List (LocalRoot Seg Owner)) (m : ModName Seg) :
    TwoOwnersSpec roots m (provenanceOwners roots m) := by
  have h := provenance_foldl_sound roots m [] .none (by intro r hr; cases hr)
  simpa [provenanceOwners] using h

/-- Minimal winner automaton counterexample:
Workspaces `ws1 = [R1: andSubmodules [A]]` and `ws2 = [R1: andSubmodules [A], R2: one [A]]`
have the EXACT SAME `firstWinner` function for EVERY module `m : ModName Seg` (hence the
same minimal winner Moore automaton), yet `ws1` has disjoint claims while `ws2` has a
shadowed overlap at `[A]` caught by `provenanceOwners`. -/
theorem minimal_winner_loses_shadowed_overlap :
    let lib1 : Library Seg := ⟨[], [[.A]], [.andSubmodules [.A]]⟩
    let lib2 : Library Seg := ⟨[], [[.A]], [.one [.A]]⟩
    let r1 : LocalRoot Seg Nat := ⟨1, [], [lib1], []⟩
    let r2 : LocalRoot Seg Nat := ⟨2, [], [lib2], []⟩
    (∀ m : ModName Seg, firstWinner [r1] m = firstWinner [r1, r2] m) ∧
    provenanceOwners [r1] [.A] = .one 1 ∧
    provenanceOwners [r1, r2] [.A] = .conflict 1 2 := by
  refine ⟨?_, by decide, by decide⟩
  intro m
  simp only [firstWinner, List.find?_cons]
  cases hc : (LocalRoot.mk 1 [] [⟨[], [[.A]], [.andSubmodules [.A]]⟩] []).claims m with
  | true => rfl
  | false =>
    -- If `r1` does not claim `m`, then `m` does not start with `A`, so `r2` cannot claim `m` either!
    have h2 : (LocalRoot.mk 2 [] [⟨[], [[.A]], [.one [.A]]⟩] []).claims m = false := by
      cases m with
      | nil => decide
      | cons s tl =>
        cases s with
        | A => simp [LocalRoot.claims, Library.claims, Glob.matches, isWithin, isPrefix] at hc
        | a | B | b | X | dotLake =>
          simp [LocalRoot.claims, Library.claims, Glob.matches, isWithin, isPrefix]
    simp [h2]

/-! ## 7. Theorem I: shifted-language target geometry and nested-`srcDir` non-necessity -/

/-- Exact shifted-language target geometry (`Theorem I`): two physical paths
`d1 ++ m1` and `d2 ++ m2` coincide iff one directory extends the other by a shift `tail`
that prefixes the other's module name. -/
theorem target_geometry_iff {α : Type} (d1 d2 m1 m2 : List α) :
    d1 ++ m1 = d2 ++ m2 ↔
      (∃ tail, d1 ++ tail = d2 ∧ m1 = tail ++ m2) ∨
      (∃ tail, d2 ++ tail = d1 ∧ m2 = tail ++ m1) := by
  constructor
  · intro h
    induction d1 generalizing d2 with
    | nil =>
      left
      exact ⟨d2, by simp, by simpa using h⟩
    | cons x xs ih =>
      cases d2 with
      | nil =>
        right
        exact ⟨x :: xs, by simp, by simpa using h.symm⟩
      | cons y ys =>
        simp only [List.cons_append, List.cons.injEq] at h
        rcases h with ⟨rfl, htl⟩
        rcases ih ys htl with ⟨tail, hd, hm⟩ | ⟨tail, hd, hm⟩
        · left; exact ⟨tail, by simp [hd], hm⟩
        · right; exact ⟨tail, by simp [hd], hm⟩
  · rintro (⟨tail, rfl, rfl⟩ | ⟨tail, rfl, rfl⟩)
    · simp [List.append_assoc]
    · simp [List.append_assoc]

/-- Non-necessity of `NoNestedSrcDirs`: `root1` at `.` (`[]`) claiming `{[X]}` and `root2`
at `[A]` claiming `{[B]}` have nested source directories (`isPrefix [] [A] = true`), yet
their claimed physical targets are completely disjoint for all module pairs! -/
theorem nested_srcdir_not_necessary :
    let r1 : LocalRoot Seg Nat := ⟨1, [], [⟨[], [[.X]], [.one [.X]]⟩], []⟩
    let r2 : LocalRoot Seg Nat := ⟨2, [.A], [⟨[.A], [[.B]], [.one [.B]]⟩], []⟩
    isPrefix r1.srcDir r2.srcDir = true ∧
    ∀ m1 m2 : ModName Seg,
      r1.claims m1 = true → r2.claims m2 = true → r1.srcDir ++ m1 ≠ r2.srcDir ++ m2 := by
  refine ⟨by decide, ?_⟩
  intro m1 m2 h1 h2 heq
  cases m1 with
  | nil => simp [LocalRoot.claims, Library.claims, Glob.matches, isWithin, isPrefix] at h1
  | cons s1 tl1 =>
    cases s1 with
    | X =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
      cases heq.1
    | A | a | B | b | dotLake =>
      simp [LocalRoot.claims, Library.claims, Glob.matches, isWithin, isPrefix] at h1

/-! ## 8. W8 sharpening: recursive cones evade stem-only skip guards -/

/-- Stem-only check: neither `srcDir`, nor any root, nor any glob stem mentions `.dotLake`. -/
def stemOnlyNoDotLake (lib : Library Seg) : Bool :=
  !pathHasDotLake lib.srcDir &&
  lib.roots.all (fun r => !pathHasDotLake r) &&
  lib.globs.all (fun g =>
    match g with
    | .one s | .andSubmodules s | .submodules s => !pathHasDotLake s)

/-- W8 sharpening: a stem-only skip guard is INSUFFICIENT when a recursive
cone (`andSubmodules [A]`) is active and the segment alphabet permits the skipped label:
`lib` passes `stemOnlyNoDotLake` yet claims `[A, .dotLake, B]`. -/
theorem w8_cone_evades_stem_only_skip_guard :
    let lib : Library Seg := ⟨[], [[.A]], [.andSubmodules [.A]]⟩
    stemOnlyNoDotLake lib = true ∧
    lib.claims [.A, .dotLake, .B] = true ∧
    pathHasDotLake (lib.srcDir ++ [.A, .dotLake, .B]) = true := by
  decide

/-! ## 9. Lean 4.31 `SearchPath.findWithExt` directory-level prefix whiteout -/

/-- Model of one search-path entry on `LEAN_PATH`:
`topDirs` = top-level module directories present directly in this entry (e.g. `Std/`),
`oleans` = leaf `.olean` modules present in this entry. -/
structure SearchEntry (Seg : Type) where
  topDirs : List Seg
  oleans : List (ModName Seg)
  deriving DecidableEq

/-- Lean 4.31 `SearchPath.findWithExt` (`Lean/Util/Path.lean:58-72`):
selects the FIRST entry containing the top-level directory `rootSeg` (or root `.olean`),
and ONLY checks leaf `.olean` existence inside THAT committed entry! -/
def leanSearchFindWithExt {Seg : Type} [DecidableEq Seg]
    (sp : List (SearchEntry Seg)) (m : ModName Seg) : Option (Nat × ModName Seg) :=
  match m with
  | [] => none
  | head :: _ =>
    let rec go (idx : Nat) : List (SearchEntry Seg) → Option (Nat × ModName Seg)
      | [] => none
      | e :: rest =>
        if e.topDirs.any (fun d => decide (d = head)) || e.oleans.any (fun o => decide (o = [head])) then
          -- Committed to entry `e`: if leaf `m` is missing here, Lean fails without continuing!
          if e.oleans.any (fun o => decide (o = m)) then some (idx, m) else none
        else
          go (idx + 1) rest
    go 0 sp

/-- Explicit `ModuleSetup.importArts` lookup (`Lean/Setup.lean:173-190`): resolves directly
from the authenticated map, falling back to `SearchPath` only if absent. -/
def resolveWithImportArts {Seg : Type} [DecidableEq Seg]
    (importArts : ModName Seg → Option (Nat × ModName Seg))
    (sp : List (SearchEntry Seg)) (m : ModName Seg) : Option (Nat × ModName Seg) :=
  match importArts m with
  | some art => some art
  | none => leanSearchFindWithExt sp m

/-- Lean 4.31 directory-level prefix whiteout counterexample:
Build dir #0 contains an EMPTY `A/` directory and ZERO `.olean` files (so a leaf-only
`.olean` audit passes it as clean). Toolchain dir #1 contains `A/B.olean`.
`leanSearchFindWithExt` commits to dir #0 on `A/` and returns `none` (whiteout!),
whereas a complete `ModuleSetup.importArts` map bypasses the whiteout and returns `(1, [A, B])`. -/
theorem searchpath_dir_prefix_whiteout_and_importArts_repair :
    let buildDir : SearchEntry Seg := ⟨[.A], []⟩
    let toolchainDir : SearchEntry Seg := ⟨[.A], [[.A, .B]]⟩
    let sp := [buildDir, toolchainDir]
    let importArts : ModName Seg → Option (Nat × ModName Seg) :=
      fun m => if m = [.A, .B] then some (1, [.A, .B]) else none
    buildDir.oleans = [] ∧
    leanSearchFindWithExt sp [.A, .B] = none ∧
    leanSearchFindWithExt [toolchainDir] [.A, .B] = some (0, [.A, .B]) ∧
    resolveWithImportArts importArts sp [.A, .B] = some (1, [.A, .B]) := by
  decide

/-! ## 10. Exhaustive finite controls (`#guard`) -/

/-- Check left-regular-band and overlap-commutativity laws over all 16 two-key overlays
on `{false, true}` with `{none, whiteout, val0, val1}` (restricted to 2 values -> 3^2=9
or full 4^2=16 pairs: `16 * 16 = 256` pairs). -/
def smallOverlayVals : List (Option (Option Bool)) := [none, some none, some (some false), some (some true)]

def smallOverlays : List (Bool → Option (Option Bool)) :=
  smallOverlayVals.flatMap fun v0 =>
    smallOverlayVals.map fun v1 =>
      fun b => if b then v1 else v0

#guard smallOverlays.length == 16
#guard smallOverlays.all fun a =>
  smallOverlays.all fun b =>
    let ab := Overlay.comp a b
    let aba := Overlay.comp ab a
    aba false == ab false && aba true == ab true

#guard smallOverlays.all fun a =>
  smallOverlays.all fun b =>
    let comm := Overlay.comp a b false == Overlay.comp b a false &&
                Overlay.comp a b true == Overlay.comp b a true
    let agree :=
      (match a false, b false with | some x, some y => x == y | _, _ => true) &&
      (match a true, b true with | some x, some y => x == y | _, _ => true)
    comm == agree

end WorkspacePortability

#print axioms WorkspacePortability.portable_iff_singleton_outcomes
#print axioms WorkspacePortability.claimant_portable_iff_no_phantom
#print axioms WorkspacePortability.theorem_j_join_overrejects_unicode_witness
#print axioms WorkspacePortability.join_free_implies_union_free
#print axioms WorkspacePortability.h2_ascii_query_only_insufficient
#print axioms WorkspacePortability.overlay_left_regular_band
#print axioms WorkspacePortability.overlay_comm_iff
#print axioms WorkspacePortability.overlay_whiteout_suppresses_lower
#print axioms WorkspacePortability.boundary_path_replacement_exact
#print axioms WorkspacePortability.immediate_boundary_edge_insufficient
#print axioms WorkspacePortability.minimal_winner_loses_shadowed_overlap
#print axioms WorkspacePortability.provenanceOwners_sound
#print axioms WorkspacePortability.target_geometry_iff
#print axioms WorkspacePortability.nested_srcdir_not_necessary
#print axioms WorkspacePortability.w8_cone_evades_stem_only_skip_guard
#print axioms WorkspacePortability.searchpath_dir_prefix_whiteout_and_importArts_repair
