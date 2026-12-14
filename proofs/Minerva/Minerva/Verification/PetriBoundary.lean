import Minerva.Verification.PetriEvent
import Minerva.Integration.PetriBoundaryLayout
import Minerva.Integration.PetriBoundarySelection

/-!
# Shared-resource interfaces from selected generated event rows

Each global event selects an optional action from each component's own alphabet.
The witness retains only the actual admitted calls, their intermediate buffers,
and their returned rows. None contributes no RowCall. Successful families inherit
contextual replacement proved on the original component interfaces.

The production descriptor loop must still construct these witnesses and relate
its raw selected rows and maps to their semantic indices. The public constructor
separately rejects all-None events; an empty row trace does not prove admission.
-/
namespace Minerva.Verification.PetriBoundary
open Aeneas Aeneas.Std
open MinervaOrder.PetriNet MinervaOrder.Spine Minerva.Petri
open Minerva.Integration.PetriBoundary
open Minerva.Verification.PetriEvent Minerva.Verification.PetriAssembly

variable {B L R C E X Y : Type*} [Fintype B] [Fintype L] [Fintype C]
  [DecidableEq B] [DecidableEq L] [DecidableEq C]

/-- An omitted selection contributes no call, not a fictitious zero-row call. -/
def selectedCalls {P G A : Type*} [Fintype P] [DecidableEq G]
    (place : P ↪ G) (N : Net P A) (selected : Option A) : List (Net G Unit) :=
  selected.toList.map (fun a => align (fun _ => 0) place (fun _ => some a) N)

structure BoundaryTraces {width : ℕ} (layout : B ⊕ (L ⊕ C) ≃ Fin width)
    (N : Net (B ⊕ L) X) (K : Net (B ⊕ C) Y)
    (left : E → Option X) (right : E → Option Y)
    (eventIndex : E → Std.Usize) (before after : E → Rows) : Prop where
  calls : ∀ e, RowTrace width (eventIndex e)
    (selectedCalls (leftPlace layout) N (left e) ++
     selectedCalls (rightPlace layout) K (right e)) (before e) (after e)
  preWidth : ∀ e, (before e).1.val.length = width
  postWidth : ∀ e, (before e).2.val.length = width
  zero : ∀ e (p : Fin width), cell (before e).1 0#u64 p.val = 0#u64 ∧
    cell (before e).2 0#u64 p.val = 0#u64

def readEvents {width : ℕ} (initial : Fin width → ℕ) (after : E → Rows) : Net (Fin width) E where
  pre p e := (readRows initial (after e)).pre p ()
  post p e := (readRows initial (after e)).post p ()
  initial := initial

theorem BoundaryTraces.rows {width : ℕ} {layout : B ⊕ (L ⊕ C) ≃ Fin width}
    {N : Net (B ⊕ L) X} {K : Net (B ⊕ C) Y}
    {left : E → Option X} {right : E → Option Y}
    {eventIndex : E → Std.Usize} {before after : E → Rows}
    (traces : BoundaryTraces layout N K left right eventIndex before after)
    (initial : Fin width → ℕ) (e : E) :
    (after e).1.val.length = width ∧ (after e).2.val.length = width ∧
      ∀ p : B ⊕ (L ⊕ C),
        (readEvents initial after).pre (layout p) e =
          (plug (initial ∘ layout)
            (align N.initial (Function.Embedding.refl _) left N)
            (align K.initial (Function.Embedding.refl _) right K)).pre p e ∧
        (readEvents initial after).post (layout p) e =
          (plug (initial ∘ layout)
            (align N.initial (Function.Embedding.refl _) left N)
            (align K.initial (Function.Embedding.refl _) right K)).post p e := by
  obtain ⟨preWidth, postWidth, compiled⟩ := (traces.calls e).compiles initial
    (traces.preWidth e) (traces.postWidth e) (traces.zero e)
  refine ⟨preWidth, postWidth, ?_⟩
  intro p
  have hp := congrArg (fun net => net.pre (layout p) ()) compiled
  have hq := congrArg (fun net => net.post (layout p) ()) compiled
  cases hl : left e <;> cases hr : right e <;>
    simp only [selectedCalls, hl, hr, Option.toList_none, Option.toList_some,
      List.map_nil, List.map_cons, List.nil_append, List.cons_append,
      synchronizeAll, synchronize, align, Option.elim_some,
      Nat.add_zero, left_extend, right_extend] at hp hq
  all_goals
    rcases p with b | (l | c) <;>
      simpa [readEvents, plug, synchronize, align, hl, hr, extendRow] using And.intro hp hq

theorem BoundaryTraces.bisimulation {width : ℕ} {layout : B ⊕ (L ⊕ C) ≃ Fin width}
    {N : Net (B ⊕ L) X} {K : Net (B ⊕ C) Y}
    {left : E → Option X} {right : E → Option Y}
    {eventIndex : E → Std.Usize} {before after : E → Rows}
    (traces : BoundaryTraces layout N K left right eventIndex before after)
    (initial : Fin width → ℕ) :
    Bisimulation (system (plug (initial ∘ layout)
      (align N.initial (Function.Embedding.refl _) left N)
      (align K.initial (Function.Embedding.refl _) right K)))
      (system (readEvents initial after)) (fun m n => ∀ p, m p = n (layout p)) :=
  coordinate_bisimulation layout _ _ (fun p e => ((traces.rows initial e).2.2 p).1)
    (fun p e => ((traces.rows initial e).2.2 p).2)

/-- Replacement can be established before selecting or omitting local actions. -/
theorem BoundaryTraces.replacement [Fintype R] [DecidableEq R]
    {leftWidth rightWidth : ℕ}
    {leftLayout : B ⊕ (L ⊕ C) ≃ Fin leftWidth}
    {rightLayout : B ⊕ (R ⊕ C) ≃ Fin rightWidth}
    {N : Net (B ⊕ L) X} {M : Net (B ⊕ R) X} {K : Net (B ⊕ C) Y}
    {left : E → Option X} {right : E → Option Y}
    {leftIndex rightIndex : E → Std.Usize}
    {leftBefore leftAfter rightBefore rightAfter : E → Rows}
    (leftTraces : BoundaryTraces leftLayout N K left right leftIndex leftBefore leftAfter)
    (rightTraces : BoundaryTraces rightLayout M K left right rightIndex rightBefore rightAfter)
    {rel : (L → ℕ) → (R → ℕ) → Prop}
    (bisim : Bisimulation (interface N) (interface M) rel)
    (leftInitial : Fin leftWidth → ℕ) (rightInitial : Fin rightWidth → ℕ)
    (initials : Related rel (leftInitial ∘ leftLayout) (rightInitial ∘ rightLayout)) :
    Bisimilar (system (readEvents leftInitial leftAfter))
      (system (readEvents rightInitial rightAfter)) leftInitial rightInitial := by
  have leftRun : Bisimilar (system (plug (leftInitial ∘ leftLayout)
      (align N.initial (Function.Embedding.refl _) left N)
      (align K.initial (Function.Embedding.refl _) right K)))
      (system (readEvents leftInitial leftAfter)) (leftInitial ∘ leftLayout) leftInitial :=
    ⟨_, leftTraces.bisimulation leftInitial, fun _ => rfl⟩
  have rightRun : Bisimilar (system (plug (rightInitial ∘ rightLayout)
      (align M.initial (Function.Embedding.refl _) left M)
      (align K.initial (Function.Embedding.refl _) right K)))
      (system (readEvents rightInitial rightAfter)) (rightInitial ∘ rightLayout) rightInitial :=
    ⟨_, rightTraces.bisimulation rightInitial, fun _ => rfl⟩
  exact leftRun.symm.trans
    ((plug_bisimilar (interface_selection_bisimulation bisim left)
      (align K.initial (Function.Embedding.refl _) right K) initials).trans rightRun)

end Minerva.Verification.PetriBoundary
/-- info: 'Minerva.Verification.PetriBoundary.BoundaryTraces.rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriBoundary.BoundaryTraces.rows
/-- info: 'Minerva.Verification.PetriBoundary.BoundaryTraces.bisimulation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriBoundary.BoundaryTraces.bisimulation

/-- info: 'Minerva.Verification.PetriBoundary.BoundaryTraces.replacement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.PetriBoundary.BoundaryTraces.replacement
