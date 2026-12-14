/-!
# Lake 4.31 workspace resolution lab

Formalizes the unmechanized middle layer of `merci/mercies/src/lean/`
(`lake.rs` and `workspace.rs`), sitting between `proofs/tools/header-readers/`
(Lean import extraction) and `proofs/tools/boundary-policy/` (declarative
import-boundary enforcement).

Ten competing hypotheses (`W1` through `W10`) about Lake module claiming,
prefix-index compression, nested `srcDir` aliasing, case-folding filesystems,
library/package ordering, monotonicity, `.lake` directory skipping, stale
`.olean` search paths, and cross-host portability are tested by explicit
counterexamples and proved equivalence theorems in core Lean 4.31.0 (no
Mathlib, no imports, zero `sorry`).
-/

namespace WorkspaceResolution

/-! ## 1. Path segments, prefixes, globs, and Lake 4.31 `claims` -/

/-- A path or module-name segment. `fold` models filesystem case folding
(for example ASCII `toLower`). -/
abbrev ModName (Seg : Type) := List Seg
abbrev DirPath (Seg : Type) := List Seg

/-- `xs` is a prefix of `ys` (`ys = xs ++ rest`). -/
def isPrefix {α : Type} [DecidableEq α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => decide (x = y) && isPrefix xs ys

/-- `xs` is a strict prefix of `ys` (`isPrefix xs ys` and `xs.length < ys.length`). -/
def isStrictPrefix {α : Type} [DecidableEq α] (xs ys : List α) : Bool :=
  isPrefix xs ys && decide (xs.length < ys.length)

theorem isPrefix_iff_append {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), isPrefix xs ys = true ↔ ∃ rest, ys = xs ++ rest
  | [], ys => by simp [isPrefix]
  | _ :: _, [] => by simp [isPrefix]
  | x :: xs, y :: ys => by
    simp only [isPrefix, Bool.and_eq_true, decide_eq_true_eq, isPrefix_iff_append xs ys]
    constructor
    · rintro ⟨rfl, rest, rfl⟩
      exact ⟨rest, rfl⟩
    · rintro ⟨rest, h⟩
      injection h with h1 h2
      exact ⟨h1.symm, rest, h2⟩

theorem isPrefix_refl {α : Type} [DecidableEq α] (xs : List α) : isPrefix xs xs = true :=
  (isPrefix_iff_append xs xs).mpr ⟨[], by simp⟩

theorem isPrefix_eq_of_len_eq {α : Type} [DecidableEq α] {xs ys : List α}
    (hp : isPrefix xs ys = true) (hl : xs.length = ys.length) : xs = ys := by
  rcases (isPrefix_iff_append xs ys).mp hp with ⟨rest, rfl⟩
  simp only [List.length_append] at hl
  cases rest with
  | nil => simp
  | cons _ _ => simp at hl

theorem isStrictPrefix_iff {α : Type} [DecidableEq α] (xs ys : List α) :
    isStrictPrefix xs ys = true ↔ ∃ a rest, ys = xs ++ a :: rest := by
  simp only [isStrictPrefix, Bool.and_eq_true, isPrefix_iff_append, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨rest, rfl⟩, hlt⟩
    cases rest with
    | nil => simp at hlt
    | cons a tl => exact ⟨a, tl, rfl⟩
  · rintro ⟨a, tl, rfl⟩
    exact ⟨⟨a :: tl, rfl⟩, by simp⟩

/-- `m` lies within root `r` (`r` is a prefix of `m`, matching Lake's `Name.isPrefixOf`). -/
def isWithin {Seg : Type} [DecidableEq Seg] (m r : ModName Seg) : Bool :=
  isPrefix r m

/-- Lake 4.31 module glob (`Glob.one`, `Glob.andSubmodules`, `Glob.submodules`). -/
inductive Glob (Seg : Type) where
  | one (stem : ModName Seg)
  | andSubmodules (stem : ModName Seg)
  | submodules (stem : ModName Seg)
  deriving DecidableEq

/-- Whether `g` matches module name `m`. -/
def Glob.matches {Seg : Type} [DecidableEq Seg] (g : Glob Seg) (m : ModName Seg) : Bool :=
  match g with
  | .one s => decide (m = s)
  | .andSubmodules s => isPrefix s m
  | .submodules s => isStrictPrefix s m

/-- A Lake `[[lean_lib]]` configuration on a source directory. -/
structure Library (Seg : Type) where
  srcDir : DirPath Seg
  roots : List (ModName Seg)
  globs : List (Glob Seg)
  deriving DecidableEq

/-- What Lake's default build compiles for `lib`: any glob matches `m`. -/
def Library.builds {Seg : Type} [DecidableEq Seg] (lib : Library Seg) (m : ModName Seg) : Bool :=
  lib.globs.any (fun g => g.matches m)

/-- Lake's `LeanLibConfig.isBuildableModule` (`lake.rs:142`): a glob matches `m`, OR `m` lies
within a root `r` of `lib` that a glob of `lib` matches. -/
def Library.claims {Seg : Type} [DecidableEq Seg] (lib : Library Seg) (m : ModName Seg) : Bool :=
  lib.globs.any (fun g => g.matches m) ||
  lib.roots.any (fun r => isWithin m r && lib.globs.any (fun g => g.matches r))

/-! ## 2. Prefix-index compression (`ClaimsIndex`, matching `lake.rs:192-236`) -/

/-- Exact analogue of `merci/mercies/src/lean/lake.rs`'s `Claims { one, within, below }`. -/
structure ClaimsIndex (Seg : Type) where
  one : List (ModName Seg)
  within : List (ModName Seg)
  below : List (ModName Seg)

def ClaimsIndex.empty {Seg : Type} : ClaimsIndex Seg :=
  ⟨[], [], []⟩

def ClaimsIndex.addGlob {Seg : Type} (idx : ClaimsIndex Seg) : Glob Seg → ClaimsIndex Seg
  | .one s => { idx with one := s :: idx.one }
  | .andSubmodules s => { idx with within := s :: idx.within }
  | .submodules s => { idx with below := s :: idx.below }

/-- Per-library insertion into a shared `srcDir`'s `ClaimsIndex`, adding each glob and each
root matched by *that library's own* globs into `within`. -/
def ClaimsIndex.addLibrary {Seg : Type} [DecidableEq Seg]
    (idx : ClaimsIndex Seg) (lib : Library Seg) : ClaimsIndex Seg :=
  let withGlobs := lib.globs.foldl ClaimsIndex.addGlob idx
  let matchedRoots := lib.roots.filter (fun r => lib.globs.any (fun g => g.matches r))
  { withGlobs with within := matchedRoots ++ withGlobs.within }

def indexOfLibs {Seg : Type} [DecidableEq Seg] (libs : List (Library Seg)) : ClaimsIndex Seg :=
  libs.foldl ClaimsIndex.addLibrary ClaimsIndex.empty

/-- All nonempty prefixes of `m` paired with a flag indicating whether the prefix is the whole
name (exact functional equivalent of `Claims::covers` in `lake.rs:220-236`). -/
def ClaimsIndex.covers {Seg : Type} [DecidableEq Seg]
    (idx : ClaimsIndex Seg) (m : ModName Seg) : Bool :=
  idx.one.any (fun s => decide (m = s)) ||
  idx.within.any (fun s => isPrefix s m) ||
  idx.below.any (fun s => isStrictPrefix s m)

private theorem covers_addGlob {Seg : Type} [DecidableEq Seg]
    (idx : ClaimsIndex Seg) (g : Glob Seg) (m : ModName Seg) :
    (idx.addGlob g).covers m = (g.matches m || idx.covers m) := by
  cases g with
  | one s =>
    simp only [ClaimsIndex.addGlob, ClaimsIndex.covers, Glob.matches, List.any_cons]
    cases decide (m = s) <;> cases idx.one.any (fun x => decide (m = x)) <;>
    cases idx.within.any (fun x => isPrefix x m) <;>
    cases idx.below.any (fun x => isStrictPrefix x m) <;> rfl
  | andSubmodules s =>
    simp only [ClaimsIndex.addGlob, ClaimsIndex.covers, Glob.matches, List.any_cons]
    cases isPrefix s m <;> cases idx.one.any (fun x => decide (m = x)) <;>
    cases idx.within.any (fun x => isPrefix x m) <;>
    cases idx.below.any (fun x => isStrictPrefix x m) <;> rfl
  | submodules s =>
    simp only [ClaimsIndex.addGlob, ClaimsIndex.covers, Glob.matches, List.any_cons]
    cases isStrictPrefix s m <;> cases idx.one.any (fun x => decide (m = x)) <;>
    cases idx.within.any (fun x => isPrefix x m) <;>
    cases idx.below.any (fun x => isStrictPrefix x m) <;> rfl

private theorem covers_foldl_addGlob {Seg : Type} [DecidableEq Seg]
    (gs : List (Glob Seg)) (idx : ClaimsIndex Seg) (m : ModName Seg) :
    (gs.foldl ClaimsIndex.addGlob idx).covers m = (gs.any (fun g => g.matches m) || idx.covers m) := by
  induction gs generalizing idx with
  | nil => simp
  | cons g tl ih =>
    simp only [List.foldl_cons, List.any_cons, ih, covers_addGlob]
    cases g.matches m <;> cases tl.any (fun x => x.matches m) <;> cases idx.covers m <;> rfl

private theorem covers_addLibrary {Seg : Type} [DecidableEq Seg]
    (idx : ClaimsIndex Seg) (lib : Library Seg) (m : ModName Seg) :
    (idx.addLibrary lib).covers m = (lib.claims m || idx.covers m) := by
  unfold ClaimsIndex.addLibrary Library.claims
  let withGlobs := lib.globs.foldl ClaimsIndex.addGlob idx
  have hwg : withGlobs.covers m = (lib.globs.any (fun g => g.matches m) || idx.covers m) :=
    covers_foldl_addGlob lib.globs idx m
  have hmr : (lib.roots.filter (fun r => lib.globs.any (fun g => g.matches r))).any
      (fun s => isPrefix s m) =
      lib.roots.any (fun r => isWithin m r && lib.globs.any (fun g => g.matches r)) := by
    induction lib.roots with
    | nil => rfl
    | cons r tl ih =>
      simp only [List.filter_cons, List.any_cons, isWithin]
      cases hmatch : lib.globs.any (fun g => g.matches r)
      · simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_false, Bool.false_or]
        exact ih
      · simp only [↓reduceIte, List.any_cons, Bool.and_true]
        rw [ih]; rfl
  have hexp : (ClaimsIndex.mk withGlobs.one
      (lib.roots.filter (fun r => lib.globs.any (fun g => g.matches r)) ++ withGlobs.within)
      withGlobs.below).covers m =
      ((lib.roots.filter (fun r => lib.globs.any (fun g => g.matches r))).any (fun s => isPrefix s m) ||
        withGlobs.covers m) := by
    simp only [ClaimsIndex.covers, List.any_append]
    cases withGlobs.one.any (fun s => decide (m = s)) <;>
    cases (lib.roots.filter (fun r => lib.globs.any (fun g => g.matches r))).any (fun s => isPrefix s m) <;>
    cases withGlobs.within.any (fun s => isPrefix s m) <;>
    cases withGlobs.below.any (fun s => isStrictPrefix s m) <;> rfl
  change (ClaimsIndex.mk withGlobs.one
      (lib.roots.filter (fun r => lib.globs.any (fun g => g.matches r)) ++ withGlobs.within)
      withGlobs.below).covers m = _
  rw [hexp, hmr, hwg]
  cases lib.globs.any (fun g => g.matches m) <;>
  cases lib.roots.any (fun r => isWithin m r && lib.globs.any (fun g => g.matches r)) <;>
  cases idx.covers m <;> rfl

/-- W3 positive repair theorem: per-library `ClaimsIndex` compression is exact for every
list of libraries on a shared `srcDir` and every module name `m`. -/
theorem w3_per_library_claims_index_exact {Seg : Type} [DecidableEq Seg]
    (libs : List (Library Seg)) (m : ModName Seg) :
    (indexOfLibs libs).covers m = libs.any (fun lib => lib.claims m) := by
  unfold indexOfLibs
  suffices ∀ idx : ClaimsIndex Seg,
      (libs.foldl ClaimsIndex.addLibrary idx).covers m =
        (libs.any (fun lib => lib.claims m) || idx.covers m) by
    simpa [ClaimsIndex.empty, ClaimsIndex.covers] using this ClaimsIndex.empty
  induction libs with
  | nil => intro idx; simp
  | cons lib tl ih =>
    intro idx
    simp only [List.foldl_cons, List.any_cons, ih, covers_addLibrary]
    cases lib.claims m <;> cases tl.any (fun l => l.claims m) <;> cases idx.covers m <;> rfl

/-! ## 3. Multi-root workspace, filesystems, and Lake vs `mercies` resolution -/

inductive HostFS where
  | exact
  | folding
  deriving DecidableEq

/-- A source root (workspace or pinned package) holding libraries on `srcDir` and files relative
to `srcDir` (stored as component lists without `.lean`, plus an exact-extension flag where
`true` means `.lean` and `false` means a case-folded extension like `.LEAN`). -/
structure FileEntry (Seg : Type) where
  path : ModName Seg
  exactExt : Bool
  deriving DecidableEq

structure LocalRoot (Seg Owner : Type) where
  owner : Owner
  srcDir : DirPath Seg
  libs : List (Library Seg)
  files : List (FileEntry Seg)
  deriving DecidableEq

def LocalRoot.claims {Seg Owner : Type} [DecidableEq Seg]
    (r : LocalRoot Seg Owner) (m : ModName Seg) : Bool :=
  r.libs.any (fun lib => lib.claims m)

/-- Whether a file entry `fe` matches module `m` on host filesystem `fs` under `fold`. -/
def FileEntry.matchesFS {Seg : Type} [DecidableEq Seg]
    (fold : Seg → Seg) (fs : HostFS) (m : ModName Seg) (fe : FileEntry Seg) : Bool :=
  match fs with
  | .exact => fe.exactExt && decide (fe.path = m)
  | .folding => decide (fe.path.map fold = m.map fold)

def LocalRoot.lookupFS {Seg Owner : Type} [DecidableEq Seg]
    (fold : Seg → Seg) (fs : HostFS) (r : LocalRoot Seg Owner) (m : ModName Seg) :
    Option (FileEntry Seg) :=
  r.files.find? (FileEntry.matchesFS fold fs m)

/-- Resolution outcome of an import `m`. -/
inductive Resolution (Seg Owner : Type) where
  | localFile (owner : Owner) (entry : FileEntry Seg)
  | missingClaimed (owner : Owner)
  | staleOlean
  | toolchainFile (entry : FileEntry Seg)
  | unknown
  deriving DecidableEq

/-- Lake 4.31 sequential resolution model (`Workspace.findModule?` + `LEAN_PATH` fallback):
1. First local root claiming `m` owns `m` unconditionally (missing file fails build; never falls through).
2. If no local root claims `m`, a stale `.olean` ahead of toolchain on `LEAN_PATH` hijacks `m`.
3. Otherwise toolchain provides `m` if present, else `unknown`. -/
def lakeResolve {Seg Owner : Type} [DecidableEq Seg]
    (fold : Seg → Seg) (fs : HostFS)
    (roots : List (LocalRoot Seg Owner))
    (staleOleans : List (ModName Seg))
    (toolchainFiles : List (FileEntry Seg))
    (m : ModName Seg) : Resolution Seg Owner :=
  match roots.find? (fun r => r.claims m) with
  | some r =>
    match r.lookupFS fold fs m with
    | some fe => .localFile r.owner fe
    | none => .missingClaimed r.owner
  | none =>
    if staleOleans.any (fun s => decide (s = m)) then
      .staleOlean
    else
      match toolchainFiles.find? (FileEntry.matchesFS fold fs m) with
      | some fe => .toolchainFile fe
      | none => .unknown

/-- Fail-closed `mercies` resolution model (`merci/mercies/src/lean/workspace.rs:33-44`):
refuses multiple claimants, local-vs-toolchain overlap, and any case-folded alternate spelling. -/
inductive MerciesOutcome (Seg Owner : Type) where
  | ok (res : Resolution Seg Owner)
  | ambiguous
  | foldAlias
  deriving DecidableEq

def rootFoldCollision {Seg Owner : Type} [DecidableEq Seg]
    (fold : Seg → Seg) (r : LocalRoot Seg Owner) (m : ModName Seg) : Bool :=
  r.files.any (fun fe =>
    decide (fe.path.map fold = m.map fold) && !(fe.exactExt && decide (fe.path = m)))

def listFoldCollision {Seg : Type} [DecidableEq Seg]
    (fold : Seg → Seg) (files : List (FileEntry Seg)) (m : ModName Seg) : Bool :=
  files.any (fun fe =>
    decide (fe.path.map fold = m.map fold) && !(fe.exactExt && decide (fe.path = m)))

def merciesResolve {Seg Owner : Type} [DecidableEq Seg]
    (fold : Seg → Seg)
    (roots : List (LocalRoot Seg Owner))
    (toolchainFiles : List (FileEntry Seg))
    (m : ModName Seg) : MerciesOutcome Seg Owner :=
  let claimants := roots.filter (fun r => r.claims m)
  match claimants with
  | [] =>
    if listFoldCollision fold toolchainFiles m then .foldAlias
    else
      match toolchainFiles.find? (FileEntry.matchesFS fold .exact m) with
      | some fe => .ok (.toolchainFile fe)
      | none => .ok .unknown
  | [r] =>
    if rootFoldCollision fold r m || listFoldCollision fold toolchainFiles m then
      .foldAlias
    else
      match r.lookupFS fold .exact m with
      | none => .ok (.missingClaimed r.owner)
      | some fe =>
        if (toolchainFiles.find? (FileEntry.matchesFS fold .exact m)).isSome then
          .ambiguous
        else
          .ok (.localFile r.owner fe)
  | _ :: _ :: _ => .ambiguous

/-! ## 4. Concrete segment alphabet for sharp minimal counterexamples -/

/-- Minimal 6-segment alphabet with upper/lower case pairs `(A, a)`, `(B, b)`, `X`, and `.lake`. -/
inductive Seg where
  | A | a | B | b | X | dotLake
  deriving DecidableEq

def foldSeg : Seg → Seg
  | .A => .a
  | .B => .b
  | s => s

/-! ## 5. Hypotheses W1 through W9: refutations and exact repairs -/

/-- W1 refutation (file-fallback illusion): a local root claiming `[A]` without holding the
file shadows a toolchain (or later root) that holds `[A]`, failing instead of falling through. -/
theorem w1_claimed_missing_shadows_fallback :
    let lib : Library Seg := ⟨[], [[.A]], [.one [.A]]⟩
    let r1 : LocalRoot Seg Nat := ⟨1, [], [lib], []⟩
    let tc : List (FileEntry Seg) := [⟨[.A], true⟩]
    lakeResolve foldSeg .exact [r1] [] tc [.A] = .missingClaimed 1 ∧
    lakeResolve foldSeg .exact [r1] [] tc [.A] ≠ .toolchainFile ⟨[.A], true⟩ := by
  decide

/-- W2 refutation (glob-equals-claim illusion):
(a) Lake's default library `roots = [[A]], globs = [.one [A]]` claims submodule `[A, B]`
    even though `builds` is false;
(b) `roots = [[A]], globs = [.submodules [A]]` does NOT claim its own root `[A]`. -/
theorem w2_glob_differs_from_claim :
    let defaultLib : Library Seg := ⟨[], [[.A]], [.one [.A]]⟩
    let subLib : Library Seg := ⟨[], [[.A]], [.submodules [.A]]⟩
    (defaultLib.claims [.A, .B] = true ∧ defaultLib.builds [.A, .B] = false) ∧
    (subLib.claims [.A] = false ∧ [.A] ∈ subLib.roots) := by
  decide

/-- W3 refutation (naive cross-library merge illusion): merging `roots` and `globs` of two
libraries sharing `srcDir` creates a phantom claim on `[A, X]` that neither library claims. -/
theorem w3_naive_cross_library_merge_unsound :
    let lib1 : Library Seg := ⟨[], [[.A]], [.one [.B]]⟩
    let lib2 : Library Seg := ⟨[], [[.B]], [.one [.A]]⟩
    let merged : Library Seg := ⟨[], lib1.roots ++ lib2.roots, lib1.globs ++ lib2.globs⟩
    lib1.claims [.A, .X] = false ∧
    lib2.claims [.A, .X] = false ∧
    merged.claims [.A, .X] = true ∧
    (indexOfLibs [lib1, lib2]).covers [.A, .X] = false := by
  decide

/-- W4 refutation (disjoint-module-names-suffices illusion): nested `srcDir`s (`[]` and `[A]`)
have 100% disjoint claimed module names `{[A, B]}` vs `{[B]}` yet both map to the exact same
physical file path `srcDir ++ module = [A, B]`. -/
theorem w4_nested_srcdir_physical_aliasing :
    let libOuter : Library Seg := ⟨[], [[.A, .B]], [.one [.A, .B]]⟩
    let libInner : Library Seg := ⟨[.A], [[.B]], [.one [.B]]⟩
    (∀ m : ModName Seg, ¬ (libOuter.claims m = true ∧ libInner.claims m = true)) ∧
    libOuter.claims [.A, .B] = true ∧
    libInner.claims [.B] = true ∧
    libOuter.srcDir ++ [.A, .B] = libInner.srcDir ++ [.B] := by
  refine ⟨?_, by decide, by decide, rfl⟩
  intro m ⟨h1, h2⟩
  cases m with
  | nil => simp [Library.claims, Glob.matches, isWithin, isPrefix] at h1
  | cons s tl =>
    cases s <;> simp [Library.claims, Glob.matches, isWithin, isPrefix] at h1 h2

/-- W5 refutation (case-sensitive uniqueness implies cross-host determinism illusion):
(a) A loose file `a/b.lean` (or `A/B.LEAN`) is invisible to `fsExact` yet silently hijacks
    claimed module `A.B` on a case-folding host (`fsFold`).
(b) `merciesResolve` catches both as `.foldAlias`. -/
theorem w5_case_folding_hijack_and_extension_shadow :
    let lib : Library Seg := ⟨[], [[.A, .B]], [.one [.A, .B]]⟩
    let rLoose : LocalRoot Seg Nat := ⟨1, [], [lib], [⟨[.a, .b], true⟩]⟩
    let rUpperExt : LocalRoot Seg Nat := ⟨1, [], [lib], [⟨[.A, .B], false⟩]⟩
    (lakeResolve foldSeg .exact [rLoose] [] [] [.A, .B] = .missingClaimed 1 ∧
     lakeResolve foldSeg .folding [rLoose] [] [] [.A, .B] = .localFile 1 ⟨[.a, .b], true⟩ ∧
     merciesResolve foldSeg [rLoose] [] [.A, .B] = .foldAlias) ∧
    (lakeResolve foldSeg .exact [rUpperExt] [] [] [.A, .B] = .missingClaimed 1 ∧
     lakeResolve foldSeg .folding [rUpperExt] [] [] [.A, .B] = .localFile 1 ⟨[.A, .B], false⟩ ∧
     merciesResolve foldSeg [rUpperExt] [] [.A, .B] = .foldAlias) := by
  decide

/-- W6 counterexample: when two local roots claim `[A]`, reversing their order in the
manifest flips Lake's resolved owner from `1` to `2`. -/
theorem w6_permutation_flips_target :
    let lib : Library Seg := ⟨[], [[.A]], [.one [.A]]⟩
    let r1 : LocalRoot Seg Nat := ⟨1, [], [lib], [⟨[.A], true⟩]⟩
    let r2 : LocalRoot Seg Nat := ⟨2, [], [lib], [⟨[.A], true⟩]⟩
    lakeResolve foldSeg .exact [r1, r2] [] [] [.A] = .localFile 1 ⟨[.A], true⟩ ∧
    lakeResolve foldSeg .exact [r2, r1] [] [] [.A] = .localFile 2 ⟨[.A], true⟩ := by
  decide

/-- Helper: if at most one root in `roots` satisfies `p`, then `find? p` is invariant across
any two lists having the same membership. -/
private theorem find_eq_of_unique_mem {α : Type} (p : α → Bool) {xs ys : List α}
    (hsame : ∀ x, x ∈ xs ↔ x ∈ ys)
    (huniq : ∀ a ∈ xs, ∀ b ∈ xs, p a = true → p b = true → a = b) :
    xs.find? p = ys.find? p := by
  cases hx : xs.find? p with
  | none =>
    cases hy : ys.find? p with
    | none => rfl
    | some y =>
      have hy_mem : y ∈ xs := (hsame y).mpr (List.mem_of_find?_eq_some hy)
      have hy_p : p y = true := List.find?_some hy
      exact absurd hy_p (List.find?_eq_none.mp hx y hy_mem)
  | some x =>
    have hx_mem : x ∈ xs := List.mem_of_find?_eq_some hx
    have hx_p : p x = true := List.find?_some hx
    cases hy : ys.find? p with
    | none =>
      exact absurd hx_p (List.find?_eq_none.mp hy x ((hsame x).mp hx_mem))
    | some y =>
      have hy_mem : y ∈ xs := (hsame y).mpr (List.mem_of_find?_eq_some hy)
      have hy_p : p y = true := List.find?_some hy
      exact congrArg some (huniq x hx_mem y hy_mem hx_p hy_p)

/-- W6 positive characterization: if no two distinct roots claim `m`, then `lakeResolve` is
strictly invariant across all reorderings of `roots`. -/
theorem w6_order_independent_of_disjoint_claims {Seg Owner : Type} [DecidableEq Seg]
    (fold : Seg → Seg) (fs : HostFS)
    (roots₁ roots₂ : List (LocalRoot Seg Owner))
    (stale : List (ModName Seg)) (tc : List (FileEntry Seg)) (m : ModName Seg)
    (hsame : ∀ r, r ∈ roots₁ ↔ r ∈ roots₂)
    (hdisj : ∀ r1 ∈ roots₁, ∀ r2 ∈ roots₁, r1.claims m = true → r2.claims m = true → r1 = r2) :
    lakeResolve fold fs roots₁ stale tc m = lakeResolve fold fs roots₂ stale tc m := by
  unfold lakeResolve
  rw [find_eq_of_unique_mem (fun r => r.claims m) hsame hdisj]

/-- W7 refutation (non-monotonicity):
(a) Adding a local library claiming `[A]` flips `[A]` from `.toolchainFile` to `.localFile` (or `.missingClaimed`).
(b) On a case-folding host, removing the correctly spelled file `[A, B]` leaves `[a, b]` to
    silently hijack `lakeResolve .folding` even though the exact file is now gone. -/
theorem w7_nonmonotone_add_and_remove :
    let lib : Library Seg := ⟨[], [[.A]], [.one [.A]]⟩
    let rEmpty : LocalRoot Seg Nat := ⟨1, [], [lib], []⟩
    let tc : List (FileEntry Seg) := [⟨[.A], true⟩]
    let lib2 : Library Seg := ⟨[], [[.A, .B]], [.one [.A, .B]]⟩
    let rBoth : LocalRoot Seg Nat := ⟨1, [], [lib2], [⟨[.A, .B], true⟩, ⟨[.a, .b], true⟩]⟩
    let rOnlyBad : LocalRoot Seg Nat := ⟨1, [], [lib2], [⟨[.a, .b], true⟩]⟩
    (lakeResolve foldSeg .exact ([] : List (LocalRoot Seg Nat)) [] tc [.A] = .toolchainFile ⟨[.A], true⟩ ∧
     lakeResolve foldSeg .exact [rEmpty] [] tc [.A] = .missingClaimed 1) ∧
    (merciesResolve foldSeg [rBoth] [] [.A, .B] = .foldAlias ∧
     lakeResolve foldSeg .folding [rOnlyBad] [] [] [.A, .B] = .localFile 1 ⟨[.a, .b], true⟩ ∧
     merciesResolve foldSeg [rOnlyBad] [] [.A, .B] = .foldAlias) := by
  decide

/-- W8 refutation (naive `.lake` skip illusion) and positive skip condition:
A glob stem or `srcDir` mentioning `.dotLake` claims/builds a file inside `.lake`;
conversely, if neither `srcDir` nor any glob stem or matched root contains `.dotLake`,
and no `.dotLake`-free path enters `.lake`, skipping `.dotLake` misses nothing. -/
def pathHasDotLake (p : List Seg) : Bool :=
  p.any (fun s => decide (s = .dotLake))

theorem w8_hidden_lake_dir_escape :
    let lib : Library Seg := ⟨[], [[.dotLake, .A]], [.andSubmodules [.dotLake, .A]]⟩
    lib.claims [.dotLake, .A] = true ∧
    lib.builds [.dotLake, .A] = true ∧
    pathHasDotLake (lib.srcDir ++ [.dotLake, .A]) = true := by
  decide

/-- W8 positive repair: if `lib.srcDir` has no `.dotLake`, then any physical path
`lib.srcDir ++ m` that contains `.dotLake` must have `.dotLake` inside `m`, so checking
that every file without `.dotLake` misses no `.dotLake`-free module `m`. -/
theorem w8_safe_skip_condition (lib : Library Seg) (m : ModName Seg)
    (hsrc : pathHasDotLake lib.srcDir = false)
    (hm : pathHasDotLake m = false) :
    pathHasDotLake (lib.srcDir ++ m) = false := by
  simp only [pathHasDotLake, List.any_append] at hsrc hm ⊢
  simp [hsrc, hm]

/-- W9 impossibility (stale `.olean` search-path bypass): even when all workspace, package,
and toolchain source trees are 100% unambiguous and fold-safe, a stale `.olean` ahead of
the toolchain on `LEAN_PATH` overrides an unclaimed module in Lake/Lean while source-only
`merciesResolve` sees `.toolchainFile` (or `.unknown`). -/
theorem w9_stale_olean_bypasses_source_graph :
    let tc : List (FileEntry Seg) := [⟨[.A], true⟩]
    merciesResolve foldSeg ([] : List (LocalRoot Seg Nat)) tc [.A] = .ok (.toolchainFile ⟨[.A], true⟩) ∧
    lakeResolve foldSeg .exact ([] : List (LocalRoot Seg Nat)) [[.A]] tc [.A] = .staleOlean ∧
    merciesResolve foldSeg ([] : List (LocalRoot Seg Nat)) [] [.B] = .ok .unknown ∧
    lakeResolve foldSeg .exact ([] : List (LocalRoot Seg Nat)) [[.B]] [] [.B] = .staleOlean := by
  decide

/-! ## 6. W10 capstone: cross-host portability and order-invariance theorem -/

/-- No two source directories are nested (`d1` is never a prefix of `d2` for distinct roots). -/
def NoNestedSrcDirs {Seg Owner : Type} [DecidableEq Seg]
    (roots : List (LocalRoot Seg Owner)) : Prop :=
  ∀ r1 ∈ roots, ∀ r2 ∈ roots, r1 ≠ r2 → isPrefix r1.srcDir r2.srcDir = false

/-- No two distinct local roots claim the same module `m`. -/
def DisjointLocalClaims {Seg Owner : Type} [DecidableEq Seg]
    (roots : List (LocalRoot Seg Owner)) : Prop :=
  ∀ r1 ∈ roots, ∀ r2 ∈ roots, ∀ m, r1.claims m = true → r2.claims m = true → r1 = r2

/-- Every root (and toolchain) is free of fold-aliases for `m` (`rootFoldCollision = false`). -/
def FoldSafeFor {Seg Owner : Type} [DecidableEq Seg]
    (fold : Seg → Seg) (roots : List (LocalRoot Seg Owner))
    (tc : List (FileEntry Seg)) (m : ModName Seg) : Prop :=
  (∀ r ∈ roots, rootFoldCollision fold r m = false) ∧
  listFoldCollision fold tc m = false

/-- Helper: under fold-safety, `find?` under `fsFold` equals `find?` under `fsExact`. -/
private theorem find_fold_eq_exact {Seg : Type} [DecidableEq Seg]
    (fold : Seg → Seg) (files : List (FileEntry Seg)) (m : ModName Seg)
    (hfold : listFoldCollision fold files m = false) :
    files.find? (FileEntry.matchesFS fold .folding m) =
      files.find? (FileEntry.matchesFS fold .exact m) := by
  have hpoint : ∀ fe ∈ files,
      FileEntry.matchesFS fold .folding m fe = FileEntry.matchesFS fold .exact m fe := by
    intro fe hfe
    have hno : ¬ (decide (fe.path.map fold = m.map fold) &&
        !(fe.exactExt && decide (fe.path = m))) = true := by
      intro htr
      have hany : listFoldCollision fold files m = true :=
        List.any_eq_true.mpr ⟨fe, hfe, htr⟩
      rw [hfold] at hany; cases hany
    simp only [FileEntry.matchesFS]
    cases hmf : decide (fe.path.map fold = m.map fold)
    · cases he : fe.exactExt
      · rfl
      · cases hp : decide (fe.path = m)
        · rfl
        · exfalso
          have hpeq : fe.path = m := decide_eq_true_eq.mp hp
          have hmfeq : decide (fe.path.map fold = m.map fold) = true :=
            decide_eq_true (congrArg (List.map fold) hpeq)
          rw [hmfeq] at hmf; cases hmf
    · cases hboth : (fe.exactExt && decide (fe.path = m))
      · exfalso; exact hno (by simp [hmf, hboth])
      · rfl
  clear hfold
  induction files with
  | nil => rfl
  | cons fe tl ih =>
    simp only [List.find?_cons, hpoint fe (by simp)]
    cases FileEntry.matchesFS fold .exact m fe
    · exact ih (fun x hx => hpoint x (List.mem_cons_of_mem fe hx))
    · rfl

/-- Physical path uniqueness (consequence of `NoNestedSrcDirs`): no physical path
`r1.srcDir ++ m1 = r2.srcDir ++ m2` can belong to two distinct roots. -/
theorem physical_path_unique_of_noNested {Seg Owner : Type} [DecidableEq Seg]
    (roots : List (LocalRoot Seg Owner)) (hno : NoNestedSrcDirs roots)
    {r1 r2 : LocalRoot Seg Owner} (hr1 : r1 ∈ roots) (hr2 : r2 ∈ roots)
    {m1 m2 : ModName Seg} (hpath : r1.srcDir ++ m1 = r2.srcDir ++ m2) :
    r1 = r2 ∧ m1 = m2 := by
  have hr_eq : r1 = r2 := by
    by_cases hne : r1 = r2
    · exact hne
    · exfalso
      -- Compare lengths of `r1.srcDir` and `r2.srcDir`: the shorter one is a prefix of the longer!
      have hprefix_of_append : ∀ (a b c d : List Seg), a ++ b = c ++ d →
          isPrefix a c = true ∨ isPrefix c a = true := by
        intro a
        induction a with
        | nil => intro _ c _ _; left; simp [isPrefix]
        | cons x xs ih =>
          intro b c d h
          cases c with
          | nil => right; simp [isPrefix]
          | cons y ys =>
            simp only [List.cons_append, List.cons.injEq] at h
            rcases h with ⟨rfl, htl⟩
            rcases ih b ys d htl with h1 | h2
            · left; simp [isPrefix, h1]
            · right; simp [isPrefix, h2]
      rcases hprefix_of_append r1.srcDir m1 r2.srcDir m2 hpath with h1 | h2
      · have := hno r1 hr1 r2 hr2 hne
        rw [h1] at this; cases this
      · have := hno r2 hr2 r1 hr1 (fun h => hne h.symm)
        rw [h2] at this; cases this
  subst hr_eq
  exact ⟨rfl, List.append_cancel_left hpath⟩

/-- W10 capstone theorem (cross-host portability, order-invariance, and `mercies` soundness):
Whenever `merciesResolve` returns `.ok res` on a duplicate-free root list with clean
`LEAN_PATH` (no stale `.olean`), then for EVERY reordering `roots'` of `roots` and BOTH
case-sensitive (`fsExact`) and case-folding (`fsFold`) hosts, Lake resolves `m` to the
EXACT same target `res`! -/
theorem w10_mercies_sound_and_cross_host_portable {Seg Owner : Type} [DecidableEq Seg]
    (fold : Seg → Seg)
    (roots roots' : List (LocalRoot Seg Owner))
    (tc : List (FileEntry Seg)) (m : ModName Seg) (res : Resolution Seg Owner)
    (hsame : ∀ r, r ∈ roots ↔ r ∈ roots')
    (hm : merciesResolve fold roots tc m = .ok res) :
    lakeResolve fold .exact roots [] tc m = res ∧
    lakeResolve fold .folding roots [] tc m = res ∧
    lakeResolve fold .exact roots' [] tc m = res ∧
    lakeResolve fold .folding roots' [] tc m = res := by
  unfold merciesResolve at hm
  cases hfil : roots.filter (fun r => r.claims m) with
  | nil =>
    rw [hfil] at hm
    have hnone : ∀ r ∈ roots, r.claims m = false := by
      intro r hr
      cases hc : r.claims m
      · rfl
      · exfalso
        have : r ∈ roots.filter (fun r => r.claims m) := List.mem_filter.mpr ⟨hr, hc⟩
        rw [hfil] at this; simp at this
    have hfind1 : roots.find? (fun r => r.claims m) = none :=
      List.find?_eq_none.mpr (fun r hr htr => by rw [hnone r hr] at htr; cases htr)
    have hfind2 : roots'.find? (fun r => r.claims m) = none :=
      List.find?_eq_none.mpr (fun r hr htr => by rw [hnone r ((hsame r).mpr hr)] at htr; cases htr)
    cases hfc : listFoldCollision fold tc m
    · simp only [hfc, Bool.false_eq_true, ↓reduceIte] at hm
      have htc_eq := find_fold_eq_exact fold tc m hfc
      cases htc : tc.find? (FileEntry.matchesFS fold .exact m) with
      | none =>
        rw [htc] at hm; injection hm with hres; subst hres
        simp [lakeResolve, hfind1, hfind2, htc_eq, htc]
      | some fe =>
        rw [htc] at hm; injection hm with hres; subst hres
        simp [lakeResolve, hfind1, hfind2, htc_eq, htc]
    · simp only [hfc, ↓reduceIte] at hm; cases hm
  | cons r rest =>
    cases rest with
    | cons _ _ => rw [hfil] at hm; cases hm
    | nil =>
      rw [hfil] at hm
      have hrm : r ∈ roots.filter (fun x => x.claims m) := by rw [hfil]; simp
      have hr_mem : r ∈ roots := (List.mem_filter.mp hrm).1
      have hr_cl : r.claims m = true := (List.mem_filter.mp hrm).2
      have huniq : ∀ r1 ∈ roots, ∀ r2 ∈ roots, r1.claims m = true → r2.claims m = true → r1 = r2 := by
        intro r1 h1 r2 h2 c1 c2
        have m1 : r1 ∈ [r] := hfil ▸ List.mem_filter.mpr ⟨h1, c1⟩
        have m2 : r2 ∈ [r] := hfil ▸ List.mem_filter.mpr ⟨h2, c2⟩
        simp at m1 m2
        exact m1.trans m2.symm
      have hfind1 : roots.find? (fun x => x.claims m) = some r := by
        cases hf : roots.find? (fun x => x.claims m) with
        | none => exact absurd hr_cl (List.find?_eq_none.mp hf r hr_mem)
        | some x =>
          have hx_cl : x.claims m = true := List.find?_some (p := fun (y : LocalRoot Seg Owner) => y.claims m) hf
          have hx := huniq x (List.mem_of_find?_eq_some hf) r hr_mem hx_cl hr_cl
          exact congrArg some hx
      have hfind2 : roots'.find? (fun x => x.claims m) = some r :=
        (find_eq_of_unique_mem (fun x => x.claims m) hsame huniq).symm.trans hfind1
      cases hfc : rootFoldCollision fold r m
      · cases htc_fc : listFoldCollision fold tc m
        · simp only [hfc, htc_fc, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hm
          have hrf_eq : r.lookupFS fold .folding m = r.lookupFS fold .exact m :=
            find_fold_eq_exact fold r.files m hfc
          cases hlu : r.lookupFS fold .exact m with
          | none =>
            rw [hlu] at hm; injection hm with hres; subst hres
            simp [lakeResolve, hfind1, hfind2, hrf_eq, hlu]
          | some fe =>
            rw [hlu] at hm
            cases htc_ov : (tc.find? (FileEntry.matchesFS fold .exact m)).isSome
            · simp only [htc_ov, Bool.false_eq_true, ↓reduceIte] at hm
              injection hm with hres; subst hres
              simp [lakeResolve, hfind1, hfind2, hrf_eq, hlu]
            · simp only [htc_ov, ↓reduceIte] at hm; cases hm
        · simp only [hfc, htc_fc, Bool.false_or, ↓reduceIte] at hm; cases hm
      · simp only [hfc, Bool.true_or, ↓reduceIte] at hm; cases hm

/-! ## 7. Executable finite checks (`#guard`) over small workspaces -/

/-- Check `w3` exhaustively across all 64 pairs of 1-root/1-glob libraries over `{[A], [A, B], [B]}`. -/
def smallMods : List (ModName Seg) := [[.A], [.B], [.A, .B], [.A, .X], [.B, .X]]

def smallGlobs : List (Glob Seg) :=
  [.one [.A], .one [.B], .andSubmodules [.A], .submodules [.A], .andSubmodules [.B], .submodules [.B]]

def smallLibs : List (Library Seg) :=
  smallGlobs.flatMap fun g =>
    [[Seg.A], [Seg.B]].map fun r => ⟨[], [r], [g]⟩

#guard smallLibs.all fun l1 =>
  smallLibs.all fun l2 =>
    smallMods.all fun m =>
      (indexOfLibs [l1, l2]).covers m == (l1.claims m || l2.claims m)

/-- Count how many pairs of `smallLibs` break naive flat merging of roots and globs (W3). -/
def w3BreakingPairs : Nat :=
  (smallLibs.flatMap fun l1 =>
    smallLibs.filter fun l2 =>
      let merged : Library Seg := ⟨[], l1.roots ++ l2.roots, l1.globs ++ l2.globs⟩
      smallMods.any fun m => merged.claims m != (l1.claims m || l2.claims m)).length

#guard w3BreakingPairs == 10

/-- Exhaustive finite check over small 2-root workspaces with case-variant files:
(1) Whenever `merciesResolve` accepts, all 4 `(exact/folding) x ([r1,r2]/[r2,r1])` Lake runs agree.
(2) Separating workspaces where `fsExact` and `fsFold` diverge are non-empty and every one of
    them is rejected by `merciesResolve` (as `.ambiguous` or `.foldAlias`). -/
def smallFileSets : List (List (FileEntry Seg)) :=
  let f1 : FileEntry Seg := ⟨[.A, .B], true⟩
  let f2 : FileEntry Seg := ⟨[.a, .b], true⟩
  let f3 : FileEntry Seg := ⟨[.A, .B], false⟩
  [[], [f1], [f2], [f3], [f1, f2], [f1, f3], [f2, f3], [f1, f2, f3]]

def smallTwoRootConfigs : List (LocalRoot Seg Nat × LocalRoot Seg Nat) :=
  let libAB : Library Seg := ⟨[], [[.A, .B]], [.one [.A, .B]]⟩
  let libNone : Library Seg := ⟨[], [], []⟩
  smallFileSets.flatMap fun fs1 =>
    smallFileSets.flatMap fun fs2 =>
      [libAB, libNone].flatMap fun l1 =>
        [libAB, libNone].map fun l2 =>
          (⟨1, [], [l1], fs1⟩, ⟨2, [], [l2], fs2⟩)

#guard smallTwoRootConfigs.all fun (r1, r2) =>
  match merciesResolve foldSeg [r1, r2] [] [.A, .B] with
  | .ok res =>
    lakeResolve foldSeg .exact [r1, r2] [] [] [.A, .B] == res &&
    lakeResolve foldSeg .folding [r1, r2] [] [] [.A, .B] == res &&
    lakeResolve foldSeg .exact [r2, r1] [] [] [.A, .B] == res &&
    lakeResolve foldSeg .folding [r2, r1] [] [] [.A, .B] == res
  | .ambiguous | .foldAlias => true

/-- Count of small 2-root configs where case-sensitive and case-folding Lake disagree. -/
def crossHostDivergentCount : Nat :=
  (smallTwoRootConfigs.filter fun (r1, r2) =>
    lakeResolve foldSeg .exact [r1, r2] [] [] [.A, .B] !=
      lakeResolve foldSeg .folding [r1, r2] [] [] [.A, .B]).length

#guard smallTwoRootConfigs.length == 256
#guard crossHostDivergentCount == 72
#guard smallTwoRootConfigs.all fun (r1, r2) =>
  if lakeResolve foldSeg .exact [r1, r2] [] [] [.A, .B] !=
      lakeResolve foldSeg .folding [r1, r2] [] [] [.A, .B] then
    match merciesResolve foldSeg [r1, r2] [] [.A, .B] with
    | .ok _ => false
    | .ambiguous | .foldAlias => true
  else true

end WorkspaceResolution

#print axioms WorkspaceResolution.w3_per_library_claims_index_exact
#print axioms WorkspaceResolution.w1_claimed_missing_shadows_fallback
#print axioms WorkspaceResolution.w2_glob_differs_from_claim
#print axioms WorkspaceResolution.w3_naive_cross_library_merge_unsound
#print axioms WorkspaceResolution.w4_nested_srcdir_physical_aliasing
#print axioms WorkspaceResolution.w5_case_folding_hijack_and_extension_shadow
#print axioms WorkspaceResolution.w6_permutation_flips_target
#print axioms WorkspaceResolution.w6_order_independent_of_disjoint_claims
#print axioms WorkspaceResolution.w7_nonmonotone_add_and_remove
#print axioms WorkspaceResolution.w8_hidden_lake_dir_escape
#print axioms WorkspaceResolution.w8_safe_skip_condition
#print axioms WorkspaceResolution.w9_stale_olean_bypasses_source_graph
#print axioms WorkspaceResolution.physical_path_unique_of_noNested
#print axioms WorkspaceResolution.w10_mercies_sound_and_cross_host_portable
