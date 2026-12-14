import Minerva.Transition.FixedCapHistory
import Minerva.Transition.PairedRowBudget

set_option autoImplicit false

/-!
# A masking reduction for all-cap observations

A finite weighted automaton may have missing transitions and missing initial or
final weights. Two such automata share the same public start, input and tick
grammar. A common masking run attains the entire early exposure. After commit,
only accepting source runs keep earning tick fees. Every row delivers unit.
-/

namespace Minerva.Transition.AllCapWeightedEmbedding

open TypedExitTesting PairedRowSpend FixedCapHistory

/-- Lists retain the actual alternatives, including parallel edges. -/
structure Automaton (letters : Nat) (Weight : Type) where
  size : Nat
  initial : List (Fin size × Weight)
  edges : Fin size → Fin letters → List (Fin size × Weight)
  final : Fin size → Option Weight

variable {l : Nat}

private def extendCosts {Q W : Type} [Add W] (rows : List (Q × W)) (tail : Q → List W) :
    List W := rows.flatMap fun (t, f) => (tail t).map (f + ·)

private theorem mem_extend {Q W : Type} [Add W] {rows : List (Q × W)} {tail : Q → List W}
    {k : W} : k ∈ extendCosts rows tail ↔ ∃ t f j, (t, f) ∈ rows ∧ j ∈ tail t ∧ k = f + j := by
  simp only [extendCosts, List.mem_flatMap, Prod.exists, List.mem_map]
  constructor
  · rintro ⟨t, f, hr, j, hj, rfl⟩
    exact ⟨t, f, j, hr, hj, rfl⟩
  · rintro ⟨t, f, j, hr, hj, rfl⟩
    exact ⟨t, f, hr, j, hj, rfl⟩

def Automaton.suffix {W : Type} [Add W] (A : Automaton l W) :
    List (Fin l) → Fin A.size → List W
  | [], q => (A.final q).toList
  | a :: w, q => extendCosts (A.edges q a) (A.suffix w)

/-- The maximum ranges over complete accepting paths, with none for an empty fiber. -/
def Automaton.scores {W : Type} [Add W] (A : Automaton l W) (w : List (Fin l)) : List W :=
  extendCosts A.initial (A.suffix w)

def Automaton.series {W : Type} [Add W] [Max W] (A : Automaton l W) (w : List (Fin l)) :
    Option W := (A.scores w).max?

abbrev Pair (l : Nat) := Bool → Automaton l Nat

/-- Common prices paid by the mask. Overestimates are also sound. -/
structure Charges where
  start : Nat
  letter : Nat
  commit : Nat
  deriving DecidableEq

structure Bounded (M : Pair l) (b : Charges) : Prop where
  initial : ∀ i q f, (q, f) ∈ (M i).initial → f ≤ b.start
  edges : ∀ i q a t f, (t, f) ∈ (M i).edges q a → f ≤ b.letter
  final : ∀ i q f, (M i).final q = some f → f ≤ b.commit

inductive Phase where | start | input | tick
  deriving DecidableEq

inductive Command (l : Nat) : Phase → Type where
  | start : Command l .start
  | read (letter : Fin l) : Command l .input
  | commit : Command l .input
  | tick : Command l .tick

abbrev Command.next : {v : Phase} → Command l v → Phase
  | _, .start | _, .read _ => .input
  | _, .commit | _, .tick => .tick

inductive InputState (M : Pair l) where
  | src (i : Bool) (q : Fin (M i).size)
  | mask
  | sink
  deriving DecidableEq

abbrev State (M : Pair l) : Phase → Type
  | .start => Bool
  | .input => InputState M
  | .tick => Bool

private def tag (M : Pair l) (i : Bool) (rows : List (Fin (M i).size × Nat)) :=
  rows.map fun (q, f) => (InputState.src i q, f)

private theorem mem_tag {M : Pair l} {i : Bool} {rows : List (Fin (M i).size × Nat)}
    {s f} : (s, f) ∈ tag M i rows ↔ ∃ q, (q, f) ∈ rows ∧ s = .src i q := by
  simp [tag, eq_comm, and_comm]

private def readRows (M : Pair l) (b : Charges) (a : Fin l) :
    InputState M → List (InputState M × Nat)
  | .mask => [(.mask, b.letter)]
  | .sink => [(.sink, 0)]
  | .src i q => if (M i).edges q a = [] then [(.sink, 0)] else tag M i ((M i).edges q a)

private def commitRow (M : Pair l) (b : Charges) : InputState M → Bool × Nat
  | .mask => (false, b.commit)
  | .sink => (false, 0)
  | .src i q => match (M i).final q with
    | none => (false, 0)
    | some f => (true, f)

def cell (M : Pair l) (b : Charges) : {v : Phase} → (a : Command l v) →
    State M v → List (State M a.next × Nat)
  | _, .start, i => (.mask, b.start) :: tag M i (M i).initial
  | _, .read a, s => readRows M b a s
  | _, .commit, s => [commitRow M b s]
  | _, .tick, high => [(high, if high then 1 else 0)]

private theorem cell_nonempty (M : Pair l) (b : Charges) {v : Phase} (a : Command l v)
    (s : State M v) : cell M b a s ≠ [] := by
  cases a with
  | start | commit | tick => simp [cell]
  | read a =>
    cases s with
    | mask | sink => simp [cell, readRows]
    | src i q => by_cases he : (M i).edges q a = [] <;> simp [cell, readRows, tag, he]

def interface (M : Pair l) (b : Charges) : Interface where
  View := Phase
  Command := Command l
  Response := fun _ => Unit
  next := fun {v} {a} _ => a.next
  State := State M
  Terminal := Empty
  row := fun s a o => match o with
    | .inl ⟨(), t⟩ => ∃ f, (t, f) ∈ cell M b a s
    | .inr z => nomatch z
  total := by
    intro v s a
    obtain ⟨⟨t,f⟩, hm⟩ := List.exists_mem_of_ne_nil _ (cell_nonempty M b a s)
    exact ⟨.inl ⟨(),t⟩, f, hm⟩

def pricing (M : Pair l) (b : Charges) : Pricing (interface M b) where
  priced := fun s a o f => match o with
    | .inl ⟨(), t⟩ => (t, f) ∈ cell M b a s
    | .inr z => nomatch z
  project := by
    rintro v s a (⟨⟨⟩,t⟩ | z)
    · rfl
    · exact nomatch z

private def statesAt (M : Pair l) : (v : Phase) → List (State M v)
  | .start | .tick => [false,true]
  | .input => .mask :: .sink ::
    ((List.finRange (M false).size).map (.src false) ++ (List.finRange (M true).size).map (.src true))

private def commandsAt (l : Nat) : (v : Phase) → List (Command l v)
  | .start => [.start]
  | .input => .commit :: (List.finRange l).map .read
  | .tick => [.tick]

private theorem all_states (M : Pair l) {v : Phase} (s : State M v) : s ∈ statesAt M v := by
  cases v with
  | start | tick => cases s <;> simp [statesAt]
  | input =>
    cases s with
    | mask | sink => simp [statesAt]
    | src i q => cases i <;> simp [statesAt,List.mem_finRange]

private theorem all_commands {v : Phase} (a : Command l v) : a ∈ commandsAt l v := by
  cases a <;> simp [commandsAt,List.mem_finRange]

/-- The executable table enumerates every state, command, unit reply, and
actual outcome/fee pair required by the existing finite table interface. -/
def table (M : Pair l) (b : Charges) : PairedRowBudget.Table (pricing M b) where
  views := [.start,.input,.tick]
  states := statesAt M
  commands := commandsAt l
  responses := fun _ => [()]
  allViews v := by cases v <;> simp
  allStates := all_states M
  allCommands := all_commands
  allResponses := by rintro v a ⟨⟩; exact List.mem_singleton.mpr rfl
  rows := fun s a => (cell M b a s).map fun (t,f) => (.inl ⟨(),t⟩,f)
  exactRow := by
    rintro v s a (⟨⟨⟩,t⟩ | z) f
    · constructor
      · intro hm
        obtain ⟨⟨u,j⟩,hu,eq⟩ := List.mem_map.mp hm
        cases eq
        exact hu
      · intro h
        exact List.mem_map.mpr ⟨(t,f),h,rfl⟩
    · exact nomatch z

def rooted (M : Pair l) (b : Charges) (i : Bool) : Residual (interface M b) .start :=
  root (initial (· = i))

/-- Follow the word from an arbitrary input history, then commit. This retains
every predecessor spend in the existing priced history semantics. -/
def commitHistory {M : Pair l} {b : Charges}
    (H : History (interface M b) .input) : List (Fin l) → History (interface M b) .tick
  | [] => advance (pricing M b) H .commit ()
  | a::w => commitHistory (advance (pricing M b) H (.read a) ()) w

private theorem read_to_src {M : Pair l} {b : Charges} {s : InputState M} {i : Bool}
    {t : Fin (M i).size} {a : Fin l} {f : Nat} :
    (.src i t,f) ∈ readRows M b a s ↔ ∃ q, s = .src i q ∧ (t,f) ∈ (M i).edges q a := by
  cases s with
  | mask | sink => simp [readRows]
  | src j q =>
    by_cases hf : (M j).edges q a = []
    · constructor
      · intro h; simp [readRows,hf] at h
      · rintro ⟨q',he,hm⟩
        cases he
        simp [hf] at hm
    · rw [readRows,if_neg hf,mem_tag]
      constructor
      · rintro ⟨u,hm,he⟩
        cases he
        exact ⟨q,rfl,hm⟩
      · rintro ⟨q',he,hm⟩
        cases he
        exact ⟨t,hm,rfl⟩

private theorem commit_high {M : Pair l} {b : Charges} {s : InputState M} {f : Nat} :
    (true,f) ∈ cell M b .commit s ↔ ∃ i q, s = .src i q ∧ (M i).final q = some f := by
  change (true,f) ∈ [commitRow M b s] ↔ _
  rw [List.mem_singleton]
  cases s with
  | mask | sink => simp [commitRow]
  | src i q =>
    constructor
    · intro he
      cases hf : (M i).final q with
      | none => simp [commitRow,hf] at he
      | some x =>
        have eq : f=x := (Prod.mk.inj (by simpa only [commitRow,hf] using he :
          (true,f) = (true,x))).2
        exact ⟨i,q,rfl,eq ▸ hf⟩
    · rintro ⟨j,t,ht,hm⟩
      cases ht
      simp [commitRow,hm]

private theorem commitHistory_high {M : Pair l} {b : Charges} (w : List (Fin l))
    (H : History (interface M b) .input) (k : Nat) :
    commitHistory H w true k ↔
      ∃ i q past z, H (.src i q) past ∧ z ∈ (M i).suffix w q ∧ k = past+z := by
  induction w generalizing H with
  | nil =>
    constructor
    · rintro ⟨s,past,f,hs,hr,rfl⟩
      obtain ⟨i,q,rfl,hq⟩ := commit_high.1 hr
      exact ⟨i,q,past,f,hs,by simp [Automaton.suffix,hq],rfl⟩
    · rintro ⟨i,q,past,f,hs,hf,rfl⟩
      exact ⟨.src i q,past,f,hs,commit_high.2 ⟨i,q,rfl,by simpa [Automaton.suffix] using hf⟩,rfl⟩
  | cons a w ih =>
    rw [commitHistory,ih]
    constructor
    · rintro ⟨i,t,_,z,⟨s,past,f,hs,hr,rfl⟩,hz,rfl⟩
      obtain ⟨q,rfl,hq⟩ := read_to_src.1 hr
      exact ⟨i,q,past,f+z,hs,mem_extend.2 ⟨t,f,z,hq,hz,rfl⟩,by omega⟩
    · rintro ⟨i,q,past,r,hs,hm,rfl⟩
      obtain ⟨t,f,z,hr,hz,rfl⟩ := mem_extend.1 hm
      exact ⟨i,t,past+f,z,⟨.src i q,past,f,hs,(read_to_src (b := b)).2 ⟨q,rfl,hr⟩,rfl⟩,hz,by omega⟩

/-- In the actual committed history, reaching hidden high with expenditure k
is equivalent to an accepting source run with precisely that total weight. -/
theorem high_iff_accepting (M : Pair l) (b : Charges) (i : Bool) (w : List (Fin l)) (k : Nat) :
    commitHistory (advance (pricing M b) (rooted M b i).history .start ()) w true k ↔
      k ∈ (M i).scores w := by
  rw [commitHistory_high]
  constructor
  · rintro ⟨j,q,_,z,⟨s,_,f,⟨rfl,rfl⟩,hr,rfl⟩,hz,rfl⟩
    rcases List.mem_cons.mp hr with he | ht
    · cases he
    · obtain ⟨t,hm,eq⟩ := mem_tag.1 ht
      cases eq
      exact mem_extend.2 ⟨q,f,z,hm,hz,by omega⟩
  · intro hk
    obtain ⟨q,f,z,hr,hz,rfl⟩ := mem_extend.1 hk
    exact ⟨i,q,f,z,⟨i,0,f,⟨rfl,rfl⟩,List.mem_cons_of_mem _ (mem_tag.2 ⟨q,hr,rfl⟩),by omega⟩,hz,rfl⟩

/-- A post-commit suffix is counted by its number of ticks. An absent commit
means the client halts in the input phase. -/
private abbrev InputPlan (l : Nat) := List (Fin l) × Option Nat

private abbrev Plan (l : Nat) : Phase → Type
  | .start => Option (InputPlan l)
  | .input => InputPlan l
  | .tick => Nat

private def stop (l : Nat) : (v : Phase) → Plan l v
  | .start => none
  | .input => ([], none)
  | .tick => 0

private def issue : {v : Phase} → (a : Command l v) → Plan l a.next → Plan l v
  | _, .start, x => some x
  | _, .read a, (w,t) => (a :: w,t)
  | _, .commit, n => ([],some n)
  | _, .tick, n => n+1

private def plan {M : Pair l} {b : Charges} {d v} (c : Client (interface M b) d v) : Plan l v :=
  match c with
  | .halt _ => stop l v
  | .act a child => issue a (plan (child ()))

private def verdict {M : Pair l} {b : Charges} {d v} (c : Client (interface M b) d v) : Bool :=
  match c with
  | .halt pass => pass
  | .act _ child => verdict (child ())

private def tickCost (high : Bool) (n : Nat) := if high then n else 0

private def inputCosts (M : Pair l) (b : Charges) (post : Option Nat) :
    List (Fin l) → InputState M → List Nat
  | [], s => match post with
    | none => [0]
    | some n => let (high, f) := commitRow M b s; [f + tickCost high n]
  | a :: w, s => extendCosts (readRows M b a s) (inputCosts M b post w)

private def costs (M : Pair l) (b : Charges) : {v : Phase} → Plan l v → State M v → List Nat
  | .start, none, _ => [0]
  | .start, some (w,post), i => extendCosts (cell M b .start i) (inputCosts M b post w)
  | .input, (w,post), s => inputCosts M b post w s
  | .tick, n, high => [tickCost high n]

private theorem mem_issue {M : Pair l} {b : Charges} {v : Phase} (a : Command l v) (x : Plan l a.next)
    (s : State M v) (k : Nat) : k ∈ costs M b (issue a x) s ↔
      ∃ t f j, (t,f) ∈ cell M b a s ∧ j ∈ costs M b x t ∧ k = f+j := by
  cases a with
  | start => rcases x with ⟨w,post⟩; exact mem_extend
  | read a => rcases x with ⟨w,post⟩; exact mem_extend
  | commit =>
    obtain ⟨hi,f,hf⟩ : ∃ hi f, commitRow M b s = (hi,f) := ⟨_,_,rfl⟩
    cases hi <;> simp [issue,costs,inputCosts,cell,hf]
  | tick => cases s <;> simp [issue, costs, cell, tickCost, Nat.add_comm]

private theorem runs_iff {M : Pair l} {b : Charges} {d v} (c : Client (interface M b) d v)
    (s : State M v) (e : Ending Empty) (k : Nat) :
    Runs (pricing M b) c s e k ↔ e = .verdict (verdict c) ∧ k ∈ costs M b (plan c) s := by
  induction c generalizing k with
  | @halt d u pass =>
    cases u <;> simp [Runs, verdict, plan, stop, costs, inputCosts, tickCost] <;> exact fun _ => Iff.rfl
  | act a child ih =>
    rw [show plan (Client.act a child) = issue a (plan (child ())) from rfl, mem_issue]
    change _ ↔ e = .verdict (verdict (child ())) ∧ _
    constructor
    · rintro (⟨z, _⟩ | ⟨⟨⟩, t, f, j, row, run, rfl⟩)
      · exact nomatch z
      · obtain ⟨he, hm⟩ := (ih () t j).1 run
        exact ⟨he, t,f,j,row,hm,rfl⟩
    · rintro ⟨he,t,f,j,hr,hm,rfl⟩
      exact Or.inr ⟨(),t,f,j,hr,(ih () t j).2 ⟨he,hm⟩,rfl⟩


private def inputBound (b : Charges) (w : List (Fin l)) (post : Option Nat) :=
  w.length * b.letter + post.elim 0 (fun _ => b.commit)

private theorem inputBound_cons (b : Charges) (a : Fin l) (w : List (Fin l)) (p : Option Nat) :
    inputBound b (a::w) p = b.letter + inputBound b w p := by
  simp [inputBound, Nat.add_mul]; omega

private theorem mask_costs (M : Pair l) (b : Charges) (w : List (Fin l)) (p : Option Nat) :
    inputCosts M b p w .mask = [inputBound b w p] := by
  induction w with
  | nil => cases p <;> simp [inputCosts, commitRow, tickCost, inputBound, Option.elim]
  | cons a w ih => simp [inputCosts, readRows, extendCosts, ih, inputBound_cons]

private theorem sink_costs (M : Pair l) (b : Charges) (w : List (Fin l)) (p : Option Nat) :
    inputCosts M b p w .sink = [0] := by
  induction w with
  | nil => cases p <;> simp [inputCosts, commitRow, tickCost]
  | cons a w ih => simp [inputCosts, readRows, extendCosts, ih]

private theorem src_upper {M : Pair l} {b : Charges} (hb : Bounded M b) (i : Bool)
    (w : List (Fin l)) (p : Option Nat) (q : Fin (M i).size) {k : Nat}
    (hm : k ∈ inputCosts M b p w (.src i q)) :
    k ≤ inputBound b w p ∨ ∃ n x, p = some n ∧ x ∈ (M i).suffix w q ∧ k = x+n := by
  induction w generalizing q k with
  | nil =>
    cases p with
    | none => simpa [inputCosts, inputBound, Option.elim] using hm
    | some n =>
      cases hf : (M i).final q with
      | none => simp [inputCosts, commitRow, hf, tickCost] at hm; exact Or.inl (by omega)
      | some f =>
        simp [inputCosts, commitRow, hf, tickCost] at hm
        exact Or.inr ⟨n,f,rfl,by simp [Automaton.suffix,hf],hm⟩
  | cons a w ih =>
    change k ∈ extendCosts _ _ at hm
    obtain ⟨t,f,j,hr,hj,rfl⟩ := mem_extend.1 hm
    by_cases he : (M i).edges q a = []
    · simp [readRows,he] at hr
      obtain ⟨rfl,rfl⟩ := hr
      simp [sink_costs] at hj
      exact Or.inl (by omega)
    · have htag : (t,f) ∈ tag M i ((M i).edges q a) := by simpa [readRows,he] using hr
      obtain ⟨q',hq,rfl⟩ := mem_tag.1 htag
      rcases ih q' hj with bound | ⟨n,x,hp,hx,rfl⟩
      · have hfee := hb.edges i q a q' f hq
        rw [inputBound_cons]
        exact Or.inl (by omega)
      · exact Or.inr ⟨n,f+x,hp,mem_extend.2 ⟨q',f,x,hq,hx,rfl⟩,by omega⟩

private theorem src_attains {M : Pair l} {b : Charges} (i : Bool) (w : List (Fin l))
    (q : Fin (M i).size) (n : Nat) {x : Nat} (hx : x ∈ (M i).suffix w q) :
    x+n ∈ inputCosts M b (some n) w (.src i q) := by
  induction w generalizing q x with
  | nil =>
    change x ∈ ((M i).final q).toList at hx
    cases hf : (M i).final q <;> simp_all [inputCosts,commitRow,tickCost]
  | cons a w ih =>
    obtain ⟨q',f,j,hq,hj,rfl⟩ := mem_extend.1 hx
    have he : (M i).edges q a ≠ [] := fun h => by simp [h] at hq
    apply mem_extend.2
    refine ⟨.src i q', f, j+n, ?_, ih q' hj, by omega⟩
    simpa [readRows,he] using (mem_tag.2 ⟨q',hq,rfl⟩ : (InputState.src i q',f) ∈ tag M i ((M i).edges q a))

private def baseline (b : Charges) (w : List (Fin l)) (post : Option Nat) := b.start + inputBound b w post

/-- A post-commit mask remains at this amount for every number of ticks. -/
def exposure (b : Charges) (w : List (Fin l)) := b.start + w.length * b.letter + b.commit

private theorem baseline_some (b : Charges) (w : List (Fin l)) (n : Nat) :
    baseline b w (some n) = exposure b w := by simp [baseline,exposure,inputBound,Option.elim,Nat.add_assoc]

private theorem mask_attains (M : Pair l) (b : Charges) (i : Bool) (w : List (Fin l)) (p : Option Nat) :
    baseline b w p ∈ costs M b (v := .start) (some (w,p)) i :=
  mem_extend.2 ⟨.mask,b.start,inputBound b w p, by simp [cell], by simp [mask_costs], rfl⟩

private theorem start_upper {M : Pair l} {b : Charges} (hb : Bounded M b) (i : Bool)
    (w : List (Fin l)) (p : Option Nat) {k : Nat}
    (hm : k ∈ costs M b (v := .start) (some (w,p)) i) :
    k ≤ baseline b w p ∨ ∃ n x, p = some n ∧ x ∈ (M i).scores w ∧ k = x+n := by
  obtain ⟨s,f,j,hr,hj,rfl⟩ := mem_extend.1 hm
  rcases List.mem_cons.mp hr with eq | hr
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    simp [mask_costs] at hj
    exact Or.inl (by simp [baseline,hj])
  · obtain ⟨q,hq,rfl⟩ := mem_tag.1 hr
    rcases src_upper hb i w p q hj with bound | ⟨n,x,hp,hx,rfl⟩
    · exact Or.inl (Nat.add_le_add (hb.initial i q f hq) bound)
    · exact Or.inr ⟨n,f+x,hp,mem_extend.2 ⟨q,f,x,hq,hx,rfl⟩,by omega⟩

private theorem start_attains {M : Pair l} {b : Charges} (i : Bool) (w : List (Fin l))
    (n : Nat) {x : Nat} (hx : x ∈ (M i).scores w) :
    x+n ∈ costs M b (v := .start) (some (w,some n)) i := by
  obtain ⟨q,f,j,hq,hj,rfl⟩ := mem_extend.1 hx
  exact mem_extend.2 ⟨.src i q,f,j+n,List.mem_cons_of_mem _ (mem_tag.2 ⟨q,hq,rfl⟩),
    src_attains i w q n hj,by omega⟩

private theorem suffix_le {M : Pair l} {b : Charges} (hb : Bounded M b) (i : Bool)
    (w : List (Fin l)) (q : Fin (M i).size) {x : Nat} (hx : x ∈ (M i).suffix w q) :
    x ≤ inputBound b w (some 0) := by
  induction w generalizing q x with
  | nil =>
    simpa [inputBound,Option.elim] using hb.final i q x (by simpa [Automaton.suffix] using hx)
  | cons a w ih =>
    obtain ⟨t,f,j,hr,hj,rfl⟩ := mem_extend.1 hx
    rw [inputBound_cons]
    exact Nat.add_le_add (hb.edges i q a t f hr) (ih t hj)

theorem series_le_exposure {M : Pair l} {b : Charges} (hb : Bounded M b) (i : Bool)
    (w : List (Fin l)) {x : Nat} (hx : (M i).series w = some x) : x ≤ exposure b w := by
  obtain ⟨q,f,j,hr,hj,rfl⟩ := mem_extend.1 (List.max?_mem hx)
  rw [← baseline_some b w 0]
  exact Nat.add_le_add (hb.initial i q f hr) (suffix_le hb i w q hj)

private def threshold (b : Charges) (w : List (Fin l)) (p : Option Nat) (score : Option Nat) :=
  match p,score with
  | some n,some x => max (exposure b w) (x+n)
  | _,_ => baseline b w p

private theorem costs_peak {M : Pair l} {b : Charges} (hb : Bounded M b) (i : Bool)
    (w : List (Fin l)) (p : Option Nat) :
    let peak := threshold b w p ((M i).series w)
    let amounts := costs M b (v := .start) (some (w,p)) i
    peak ∈ amounts ∧ ∀ k ∈ amounts, k ≤ peak := by
  dsimp only
  have mask := mask_attains M b i w p
  cases p with
  | none =>
    refine ⟨mask, fun k hk => ?_⟩
    rcases start_upper hb i w none hk with h | ⟨n,_,h,_⟩
    · exact h
    · cases h
  | some n =>
    rw [baseline_some] at mask
    cases hm : (M i).series w with
    | none =>
      have hempty := List.max?_eq_none_iff.mp hm
      refine ⟨by simpa [threshold,baseline_some] using mask, fun k hk => ?_⟩
      rcases start_upper hb i w (some n) hk with h | ⟨_,x,_,hx,_⟩
      · exact h
      · simp [hempty] at hx
    | some x =>
      obtain ⟨mem,upper⟩ := List.max?_eq_some_iff.mp hm
      have high := start_attains (b := b) i w n mem
      constructor
      · change max (exposure b w) (x+n) ∈ _
        rcases le_total (exposure b w) (x+n) with h | h
        · simpa [max_eq_right h] using high
        · simpa [max_eq_left h] using mask
      · intro k hk
        change k ≤ max (exposure b w) (x+n)
        rcases start_upper hb i w (some n) hk with h | ⟨m,j,hm,hj,rfl⟩
        · exact (by simpa [baseline_some] using h : k ≤ exposure b w).trans (le_max_left ..)
        · cases hm
          exact (Nat.add_le_add_right (upper j hj) _).trans (le_max_right ..)


private def ticks (M : Pair l) (b : Charges) (pass : Bool) :
    (n : Nat) → Client (interface M b) n .tick
  | 0 => .halt pass
  | n+1 => .act .tick (fun _ => ticks M b pass n)

private def readWord {M : Pair l} {b : Charges} {d : Nat}
    (tail : Client (interface M b) d .input) :
    (w : List (Fin l)) → Client (interface M b) (d+w.length) .input
  | [] => tail
  | a::w => .act (.read a) (fun _ => readWord tail w)

/-- Start, read the word, commit, tick the indicated number of times, then deliver the verdict. -/
def test (M : Pair l) (b : Charges) (w : List (Fin l)) (n : Nat) (pass : Bool) :
    Client (interface M b) (n+1+w.length+1) .start :=
  .act .start (fun _ => readWord (.act .commit (fun _ => ticks M b pass n)) w)

/-- A legal halt during input, including immediately after start. -/
def earlyTest (M : Pair l) (b : Charges) (w : List (Fin l)) (pass : Bool) :
    Client (interface M b) (0+w.length+1) .start :=
  .act .start (fun _ => readWord (.halt pass) w)

private theorem plan_ticks (M : Pair l) (b : Charges) (pass : Bool) (n : Nat) :
    plan (ticks M b pass n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => change (plan (ticks M b pass n) : Nat) + 1 = n+1; rw [ih]

private theorem plan_readWord {M : Pair l} {b : Charges} {d : Nat}
    (tail : Client (interface M b) d .input) (w : List (Fin l)) :
    plan (readWord tail w) = (w ++ (plan tail).1, (plan tail).2) := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change issue (.read a) (plan (readWord tail w)) = _
    rw [ih]
    rfl

private theorem plan_test (M : Pair l) (b : Charges) (w : List (Fin l)) (n : Nat) (pass : Bool) :
    plan (test M b w n pass) = some (w,some n) := by
  change some (plan (readWord _ w)) = _
  rw [plan_readWord]
  simp [plan, issue, plan_ticks]

private theorem plan_early (M : Pair l) (b : Charges) (w : List (Fin l)) (pass : Bool) :
    plan (earlyTest M b w pass) = some (w,none) := by
  change some (plan (readWord _ w)) = _
  rw [plan_readWord]
  simp [plan,stop]

/-- A worst expenditure is an actual complete run and bounds every complete run. -/
def Worst {M : Pair l} {b : Charges} {d : Nat} (c : Client (interface M b) d .start)
    (i : Bool) (k : Nat) : Prop :=
  (∃ e, Runs (pricing M b) c i e k) ∧ ∀ e j, Runs (pricing M b) c i e j → j ≤ k

theorem worst_root_halt (M : Pair l) (b : Charges) (i : Bool) (d : Nat) (pass : Bool) :
    Worst (M := M) (b := b) (.halt (depth := d) pass) i 0 :=
  ⟨⟨.verdict pass,rfl,rfl⟩,fun _ _ h => h.2.le⟩

private def peakFor {M : Pair l} {b : Charges} {d : Nat} (c : Client (interface M b) d .start)
    (i : Bool) : Nat :=
  match plan c with
  | none => 0
  | some (w,p) => threshold b w p ((M i).series w)

private theorem worst_peak {M : Pair l} {b : Charges} (hb : Bounded M b) {d : Nat}
    (c : Client (interface M b) d .start) (i : Bool) : Worst c i (peakFor c i) := by
  have hm : peakFor c i ∈ costs M b (plan c) i ∧ ∀ j ∈ costs M b (plan c) i, j ≤ peakFor c i := by
    unfold peakFor
    cases h : plan c with
    | none => simp [costs]
    | some p => obtain ⟨w,post⟩ := p; exact costs_peak hb i w post
  exact ⟨⟨.verdict (verdict c), (runs_iff ..).2 ⟨rfl,hm.1⟩⟩,
    fun e j run => hm.2 j ((runs_iff ..).1 run).2⟩

theorem worst_early {M : Pair l} {b : Charges} (hb : Bounded M b) (i : Bool)
    (w : List (Fin l)) (pass : Bool) :
    Worst (earlyTest M b w pass) i (b.start+w.length*b.letter) := by
  simpa [peakFor,plan_early,threshold,baseline,inputBound,Option.elim] using
    worst_peak hb (earlyTest M b w pass) i

/-- An absent accepting run leaves exactly the masking exposure, even after arbitrarily many ticks. -/
theorem worst_test {M : Pair l} {b : Charges} (hb : Bounded M b) (i : Bool)
    (w : List (Fin l)) (n : Nat) (pass : Bool) :
    Worst (test M b w n pass) i
      (((M i).series w).elim (exposure b w) (fun x => max (exposure b w) (x+n))) := by
  have h := worst_peak hb (test M b w n pass) i
  cases hs : (M i).series w <;> simpa [peakFor,plan_test,threshold,hs,baseline_some,Option.elim] using h

private theorem fits_worst {M : Pair l} {b : Charges} {d : Nat}
    {c : Client (interface M b) d .start} {i : Bool} {k : Nat} (h : Worst c i k) (B : Nat) :
    Fits (pricing M b) B (rooted M b i) c ↔ k ≤ B := by
  change True ∧ Safe _ _ (initial _) B ↔ _
  rw [true_and, safe_initial_iff]
  constructor
  · intro safe
    obtain ⟨e,he⟩ := h.1
    exact safe i rfl e k he
  · rintro bound s rfl e j run
    exact (h.2 e j run).trans bound

private theorem ends_iff_verdict {M : Pair l} {b : Charges} {d : Nat}
    (c : Client (interface M b) d .start) (i : Bool) (e : Ending Empty) :
    Possible (rooted M b i).history c e ↔ e = .verdict (verdict c) := by
  constructor
  · rintro ⟨s,_,⟨rfl,rfl⟩,he⟩
    obtain ⟨k,hk⟩ := (ends_iff_exists_runs (pricing M b) c s e).1 he
    exact ((runs_iff ..).1 hk).1
  · intro he
    obtain ⟨e',he'⟩ := c.exists_ending i
    obtain ⟨k,hk⟩ := (ends_iff_exists_runs (pricing M b) c i e').1 he'
    have eq := ((runs_iff ..).1 hk).1
    exact ⟨i,0,⟨rfl,rfl⟩,he.trans eq.symm ▸ he'⟩

theorem ending_support {M : Pair l} {b : Charges} {d : Nat}
    (c : Client (interface M b) d .start) (e : Ending Empty) :
    Possible (rooted M b false).history c e ↔ Possible (rooted M b true).history c e :=
  (ends_iff_verdict c false e).trans (ends_iff_verdict c true e).symm

/-- A larger finite score supplies a concrete separating cap and tick count.
The other score may be absent or strictly smaller, including present zero. -/
theorem separator {M : Pair l} {b : Charges} (hb : Bounded M b) (w : List (Fin l))
    (large small : Bool) {h : Nat} (high : (M large).series w = some h)
    (lower : ∀ x, (M small).series w = some x → x < h) (pass : Bool) :
    let D := exposure b w
    let c := test M b w (D-h+1) pass
    Worst c large (D+1) ∧ Worst c small D ∧
      ¬ Fits (pricing M b) D (rooted M b large) c ∧ Fits (pricing M b) D (rooted M b small) c := by
  dsimp only
  have hh := series_le_exposure hb large w high
  have big := worst_test hb large w (exposure b w-h+1) pass
  have lit := worst_test hb small w (exposure b w-h+1) pass
  rw [high] at big
  simp only [Option.elim] at big
  have eq : max (exposure b w) (h+(exposure b w-h+1)) = exposure b w+1 := by omega
  rw [eq] at big
  have smallPeak : Worst (test M b w (exposure b w-h+1) pass) small (exposure b w) := by
    cases hs : (M small).series w with
    | none => simpa [hs,Option.elim] using lit
    | some x =>
      have lt := lower x hs
      have le : x+(exposure b w-h+1) ≤ exposure b w := by omega
      simpa [hs,Option.elim,max_eq_left le] using lit
  exact ⟨big,smallPeak,fun fits => (by have := (fits_worst big _).1 fits; omega),
    (fits_worst smallPeak _).2 (Nat.le_refl _)⟩

private theorem diff_oriented {x y : Option Nat} (ne : x ≠ y) :
    (∃ h, x = some h ∧ ∀ j, y = some j → j < h) ∨
    (∃ h, y = some h ∧ ∀ j, x = some j → j < h) := by
  cases x <;> cases y <;> simp_all
  omega

/-- Equality of the accepting max-plus series is equivalent to the existing
all-cap observation of all finite typed clients, including arbitrary early halts. -/
theorem series_eq_iff_all_clients {M : Pair l} {b : Charges} (hb : Bounded M b) :
    (∀ w, (M false).series w = (M true).series w) ↔
    ∀ B d (c : Client (interface M b) d .start),
      ClientAgree (pricing M b) B (rooted M b false) (rooted M b true) c := by
  constructor
  · intro agree B d c
    refine ⟨fun t => ending_support c (.verdict t),(fun z => nomatch z),?_⟩
    rw [fits_worst (worst_peak hb c false),fits_worst (worst_peak hb c true)]
    unfold peakFor
    cases hp : plan c with
    | none => rfl
    | some p => obtain ⟨w,post⟩ := p; dsimp only; rw [agree w]
  · intro agree w
    by_contra ne
    rcases diff_oriented ne with ⟨h,hi,lo⟩ | ⟨h,hi,lo⟩
    · obtain ⟨_,_,bad,good⟩ := separator hb w false true hi lo true
      exact bad ((agree _ _ _).2.2.mpr good)
    · obtain ⟨_,_,bad,good⟩ := separator hb w true false hi lo true
      exact bad ((agree _ _ _).2.2.mp good)


/-- Common shifts are admissible when they make every actual entry natural. -/
structure Admissible (A : Automaton l Int) (s : Charges) : Prop where
  initial : ∀ q f, (q,f) ∈ A.initial → 0 ≤ f+s.start
  edges : ∀ q a t f, (t,f) ∈ A.edges q a → 0 ≤ f+s.letter
  final : ∀ q f, A.final q = some f → 0 ≤ f+s.commit

private def shiftRows {Q : Type} (k : Nat) (rs : List (Q × Int)) :=
  rs.map fun (q,z) => (q,(z+k).toNat)

def normalize (A : Automaton l Int) (s : Charges) : Automaton l Nat where
  size := A.size
  initial := shiftRows s.start A.initial
  edges q a := shiftRows s.letter (A.edges q a)
  final q := (A.final q).map (fun z : Int => (z+s.commit).toNat)

private theorem mem_shiftRows {Q : Type} {s : Nat} {rs : List (Q × Int)} {q n} :
    (q,n) ∈ shiftRows s rs ↔ ∃ z, (q,z) ∈ rs ∧ n = (z+s).toNat := by
  simp [shiftRows,eq_comm,and_comm]

private def Shifted (ns : List Nat) (zs : List Int) (δ : Int) : Prop :=
  (∀ n ∈ ns, ∃ z ∈ zs, (n : Int) = z+δ) ∧ (∀ z ∈ zs, ∃ n ∈ ns, (n : Int) = z+δ)

private theorem shifted_extend {Q : Type} (rs : List (Q × Int)) (s : Nat)
    (ht : ∀ q z, (q,z) ∈ rs → 0 ≤ z+s) {N : Q → List Nat} {Z : Q → List Int} {δ : Int}
    (tail : ∀ q, Shifted (N q) (Z q) δ) :
    Shifted (extendCosts (shiftRows s rs) N) (extendCosts rs Z) (s+δ) := by
  constructor
  · intro k hk
    obtain ⟨q,f,j,hr,hj,rfl⟩ := mem_extend.1 hk
    obtain ⟨z,hz,rfl⟩ := mem_shiftRows.1 hr
    obtain ⟨u,hu,eq⟩ := (tail q).1 j hj
    have nonneg := ht q z hz
    exact ⟨z+u, mem_extend.2 ⟨q,z,u,hz,hu,rfl⟩, by omega⟩
  · intro x hx
    obtain ⟨q,z,u,hz,hu,rfl⟩ := mem_extend.1 hx
    obtain ⟨j,hj,eq⟩ := (tail q).2 u hu
    have nonneg := ht q z hz
    exact ⟨(z+s).toNat+j, mem_extend.2 ⟨q,_,j,mem_shiftRows.2 ⟨z,hz,rfl⟩,hj,rfl⟩, by omega⟩

private theorem shifted_suffix {A : Automaton l Int} {s : Charges} (hs : Admissible A s)
    (w : List (Fin l)) (q : Fin A.size) :
    Shifted ((normalize A s).suffix w q) (A.suffix w q) (w.length * (s.letter:Int) + s.commit) := by
  induction w generalizing q with
  | nil =>
    cases hf : A.final q with
    | none => simp [Shifted,Automaton.suffix,normalize,hf]
    | some z =>
      have h := hs.final q z hf
      simp [Shifted,Automaton.suffix,normalize,hf,Int.toNat_of_nonneg h]
  | cons a w ih =>
    have h := shifted_extend (A.edges q a) s.letter (hs.edges q a) ih
    simpa only [Automaton.suffix,normalize,List.length_cons,Int.natCast_succ,Int.add_mul,Int.one_mul,add_assoc,add_comm,add_left_comm]
      using h

private theorem shifted_max {ns : List Nat} {zs : List Int} {δ : Int} (h : Shifted ns zs δ) :
    ns.max?.map Int.ofNat = zs.max?.map (· + δ) := by
  cases hz : zs.max? with
  | none =>
    have zempty := List.max?_eq_none_iff.mp hz
    have nempty : ns = [] := by
      cases ns with
      | nil => rfl
      | cons k ks =>
        obtain ⟨z,hm,_⟩ := h.1 k (by simp)
        simp [zempty] at hm
    simp [nempty]
  | some z =>
    obtain ⟨zm,zu⟩ := List.max?_eq_some_iff.mp hz
    obtain ⟨k,km,eq⟩ := h.2 z zm
    have kn : ns.max? = some k := List.max?_eq_some_iff.mpr ⟨km, by
      intro j hj
      obtain ⟨u,hu,eq'⟩ := h.1 j hj
      have := zu u hu
      omega⟩
    simp [kn,eq]

/-- All finite complete scores receive the same affine offset, while absence is preserved. -/
theorem normalize_series {A : Automaton l Int} {s : Charges} (hs : Admissible A s)
    (w : List (Fin l)) :
    ((normalize A s).series w).map Int.ofNat =
      (A.series w).map (· + ((s.start:Int) + (w.length:Int)*s.letter + s.commit)) := by
  have h := shifted_extend A.initial s.start hs.initial (shifted_suffix hs w)
  simpa only [Automaton.series,Automaton.scores,normalize,add_assoc] using shifted_max h

private theorem option_map_injective {X Y : Type} {f : X → Y} (inj : Function.Injective f)
    {x y : Option X} (h : x.map f = y.map f) : x=y := by
  cases x <;> cases y <;> simp_all
  exact inj h

theorem signed_series_eq_iff_all_clients (A : Bool → Automaton l Int) (s b : Charges)
    (hs : ∀ i, Admissible (A i) s) (hb : Bounded (fun i => normalize (A i) s) b) :
    (∀ w, (A false).series w = (A true).series w) ↔
    ∀ B d (c : Client (interface (fun i => normalize (A i) s) b) d .start),
      ClientAgree (pricing _ b) B (rooted _ b false) (rooted _ b true) c := by
  rw [← series_eq_iff_all_clients hb]
  apply forall_congr'
  intro w
  constructor
  · intro heq
    apply option_map_injective (f := Int.ofNat) (fun _ _ h => Int.ofNat_inj.mp h)
    rw [normalize_series (hs false),normalize_series (hs true),heq]
  · intro heq
    apply option_map_injective (f := (· + ((s.start:Int) + (w.length:Int)*s.letter + s.commit)))
      (fun _ _ h => add_right_cancel h)
    rw [← normalize_series (hs false),← normalize_series (hs true),heq]


/-! ## Binary pointwise nonnegativity on nonempty words -/

private def liftRows (A : Automaton l Int) (rs : List (Fin A.size × Int)) :
    List (Fin (A.size+2) × Int) := rs.map fun (q,f) => (q.succ.succ,f)

private def firstRows (A : Automaton l Int) (a : Fin l) : List (Fin (A.size+2) × Int) :=
  A.initial.flatMap fun (q,f) => (A.edges q a).map fun (t,j) => (t.succ.succ,f+j)

/-- State zero is fresh and nonfinal. State one accepts the constant zero
series. Only the right-hand machine can enter it, and only after a letter. -/
def positivitySide (A : Automaton l Int) (addZero : Bool) : Automaton l Int where
  size := A.size+2
  initial := [(0,0)]
  edges := Fin.cases (fun a => firstRows A a ++ (if addZero then [(1,0)] else []))
    (Fin.cases (fun _ => [(1,0)]) (fun q a => liftRows A (A.edges q a)))
  final := Fin.cases none (Fin.cases (some 0) A.final)

private theorem mem_liftRows {A : Automaton l Int} {rs : List (Fin A.size × Int)} {s f} :
    (s,f) ∈ liftRows A rs ↔ ∃ q, (q,f) ∈ rs ∧ s=q.succ.succ := by
  simp [liftRows,eq_comm,and_comm]

private theorem mem_firstRows {A : Automaton l Int} {a : Fin l} {s f} :
    (s,f) ∈ firstRows A a ↔
    ∃ q i t j, (q,i) ∈ A.initial ∧ (t,j) ∈ A.edges q a ∧ s=t.succ.succ ∧ f=i+j := by
  simp only [firstRows,List.mem_flatMap,Prod.exists,List.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨q,i,hi,t,j,hj,rfl,rfl⟩
    exact ⟨q,i,t,j,hi,hj,rfl,rfl⟩
  · rintro ⟨q,i,t,j,hi,hj,rfl,rfl⟩
    exact ⟨q,i,hi,t,j,hj,rfl,rfl⟩

private theorem suffix_old (A : Automaton l Int) (z : Bool) (w : List (Fin l)) (q : Fin A.size)
    (x : Int) : x ∈ (positivitySide A z).suffix w q.succ.succ ↔ x ∈ A.suffix w q := by
  induction w generalizing q x with
  | nil => simp [Automaton.suffix,positivitySide]
  | cons a w ih =>
    simp only [Automaton.suffix,mem_extend]
    change (∃ t f j, (t,f) ∈ liftRows A (A.edges q a) ∧ _ ∧ _) ↔ _
    constructor
    · rintro ⟨t,f,j,hr,hj,rfl⟩
      obtain ⟨q',he,rfl⟩ := mem_liftRows.1 hr
      exact ⟨q',f,j,he,(ih q' j).1 hj,rfl⟩
    · rintro ⟨q',f,j,he,hj,rfl⟩
      exact ⟨q'.succ.succ,f,j,mem_liftRows.2 ⟨q',he,rfl⟩,(ih q' j).2 hj,rfl⟩

private theorem suffix_zero (A : Automaton l Int) (z : Bool) (w : List (Fin l)) :
    (positivitySide A z).suffix w (1 : Fin (A.size+2)) = [0] := by
  induction w with
  | nil => rfl
  | cons a w ih =>
    change extendCosts [((1 : Fin (A.size+2)),(0:Int))] ((positivitySide A z).suffix w) = _
    simp [extendCosts,ih]

private theorem scores_side_root (A : Automaton l Int) (z : Bool) (w : List (Fin l)) :
    (positivitySide A z).scores w = (positivitySide A z).suffix w (0 : Fin (A.size+2)) := by
  change extendCosts [((0 : Fin (A.size+2)),(0:Int))] ((positivitySide A z).suffix w) = _
  simp [extendCosts]

private theorem scores_side_nonempty (A : Automaton l Int) (z : Bool) (a : Fin l) (w : List (Fin l))
    (x : Int) : x ∈ (positivitySide A z).scores (a::w) ↔ x ∈ A.scores (a::w) ∨ z=true ∧ x=0 := by
  rw [scores_side_root]
  change x ∈ extendCosts (firstRows A a ++ (if z then [(1,0)] else []))
    ((positivitySide A z).suffix w) ↔ _
  constructor
  · intro hm
    obtain ⟨t,f,j,hr,hj,rfl⟩ := mem_extend.1 hm
    rcases List.mem_append.mp hr with he | hz
    · obtain ⟨q,i,t',p,hi,hp,rfl,rfl⟩ := mem_firstRows.1 he
      exact Or.inl (mem_extend.2 ⟨q,i,p+j,hi,
        mem_extend.2 ⟨t',p,j,hp,(suffix_old A z w t' j).1 hj,rfl⟩,by omega⟩)
    · cases z with
      | false => exact False.elim (List.not_mem_nil hz)
      | true =>
        have heq : (t,f) = ((1 : Fin (A.size+2)),(0:Int)) := List.mem_singleton.mp hz
        obtain ⟨ht,hf⟩ := Prod.mk.inj heq
        rw [ht,suffix_zero] at hj
        exact Or.inr ⟨rfl,by rw [hf,List.mem_singleton.mp hj]; rfl⟩
  · rintro (hx | ⟨rfl,rfl⟩)
    · obtain ⟨q,i,r,hi,hh,rfl⟩ := mem_extend.1 hx
      obtain ⟨t,p,j,hp,hj,rfl⟩ := mem_extend.1 hh
      exact mem_extend.2 ⟨t.succ.succ,i+p,j,List.mem_append_left _ (mem_firstRows.2
        ⟨q,i,t,p,hi,hp,rfl,rfl⟩),(suffix_old A z w t j).2 hj,by omega⟩
    · exact mem_extend.2 ⟨(1 : Fin (A.size+2)),0,0,List.mem_append_right _ (List.mem_singleton.mpr rfl),by simp [suffix_zero],rfl⟩

/-- Absence (the tropical bottom) also fails a nonnegative output requirement. -/
def NonnegativeNonempty (A : Automaton l Int) : Prop :=
  ∀ a w, ∃ x, A.series (a::w) = some x ∧ 0 ≤ x

theorem nonnegative_iff_side_series (A : Automaton l Int) :
    NonnegativeNonempty A ↔ ∀ w, (positivitySide A false).series w = (positivitySide A true).series w := by
  have left (a : Fin l) (w : List (Fin l)) (x : Int) :
      x ∈ (positivitySide A false).scores (a::w) ↔ x ∈ A.scores (a::w) := by
    simp [scores_side_nonempty]
  have right (a : Fin l) (w : List (Fin l)) (x : Int) :
      x ∈ (positivitySide A true).scores (a::w) ↔ x ∈ A.scores (a::w) ∨ x=0 := by
    simp [scores_side_nonempty]
  constructor
  · intro pos w
    cases w with
    | nil => rfl
    | cons a w =>
      obtain ⟨x,hm,hn⟩ := pos a w
      obtain ⟨hm,hu⟩ := List.max?_eq_some_iff.mp hm
      apply Eq.trans (b := some x)
      · exact List.max?_eq_some_iff.mpr ⟨(left ..).2 hm, fun j hj => hu j ((left ..).1 hj)⟩
      · symm
        apply List.max?_eq_some_iff.mpr
        refine ⟨(right ..).2 (Or.inl hm),fun j hj => ?_⟩
        rcases (right ..).1 hj with hs | rfl
        · exact hu _ hs
        · exact hn
  · intro agree a w
    have zero := (right a w 0).2 (Or.inr rfl)
    cases h : (positivitySide A true).series (a::w) with
    | none => simp [List.max?_eq_none_iff.mp h] at zero
    | some x =>
      have hl := (agree (a::w)).trans h
      obtain ⟨hm,hu⟩ := List.max?_eq_some_iff.mp hl
      exact ⟨x,List.max?_eq_some_iff.mpr ⟨(left ..).1 hm,fun j hj => hu j ((left ..).2 hj)⟩,
        (List.max?_eq_some_iff.mp h).2 0 zero⟩


/-- The source restrictions in Daviaud, Guillon and Merlet, MFCS 2017,
Theorem 2. Initial and final membership carries weight zero. -/
structure SignedUnit (A : Automaton 2 Int) : Prop where
  initial : ∀ q f, (q,f) ∈ A.initial → f=0
  edges : ∀ q a t f, (t,f) ∈ A.edges q a → f = -1 ∨ f=1
  final : ∀ q f, A.final q = some f → f=0

private structure Small (A : Automaton l Int) : Prop where
  initial : ∀ q f, (q,f) ∈ A.initial → f=0
  edges : ∀ q a t f, (t,f) ∈ A.edges q a → -1 ≤ f ∧ f ≤ 1
  final : ∀ q f, A.final q = some f → f=0

private theorem small_side {A : Automaton 2 Int} (h : SignedUnit A) (z : Bool) :
    Small (positivitySide A z) := by
  constructor
  · intro q f hm
    exact (Prod.mk.inj (List.mem_singleton.mp hm)).2
  · intro q
    refine Fin.cases ?_ (Fin.cases ?_ ?_) q
    · intro a t f hm
      rcases List.mem_append.mp hm with he | hz
      · obtain ⟨q',i,t',j,hi,hj,_,rfl⟩ := mem_firstRows.1 he
        have := h.initial q' i hi
        have := h.edges q' a t' j hj
        omega
      · cases z with
        | false => exact False.elim (List.not_mem_nil hz)
        | true =>
          have eq := (Prod.mk.inj (List.mem_singleton.mp hz)).2
          omega
    · intro a t f hm
      have eq := (Prod.mk.inj (List.mem_singleton.mp hm)).2
      omega
    · intro q' a t f hm
      obtain ⟨t',he,_⟩ := mem_liftRows.1 hm
      have := h.edges q' a t' f he
      omega
  · intro q
    refine Fin.cases ?_ (Fin.cases ?_ ?_) q
    · intro f eq; cases eq
    · intro f eq; exact (Option.some.inj eq).symm
    · exact h.final

def unitShift : Charges := ⟨0,1,0⟩
def unitMask : Charges := ⟨0,2,0⟩

private theorem small_admissible {A : Automaton l Int} (h : Small A) : Admissible A unitShift where
  initial q f hm := by rw [h.initial q f hm]; decide
  edges q a t f hm := by have := (h.edges q a t f hm).1; change 0 ≤ f+1; omega
  final q f hm := by rw [h.final q f hm]; decide

private theorem small_bounded {A : Bool → Automaton l Int} (h : ∀ i, Small (A i)) :
    Bounded (fun i => normalize (A i) unitShift) unitMask where
  initial i q f hm := by
    obtain ⟨z,hz,rfl⟩ := mem_shiftRows.1 hm
    rw [(h i).initial q z hz]
    decide
  edges i q a t f hm := by
    obtain ⟨z,hz,rfl⟩ := mem_shiftRows.1 hm
    have := ((h i).edges q a t z hz).2
    change (z+1).toNat ≤ 2
    omega
  final i q f hm := by
    change ((A i).final q).map _ = some f at hm
    cases hz : (A i).final q with
    | none => simp [hz] at hm
    | some z =>
      rw [hz,Option.map_some] at hm
      rw [← Option.some.inj hm,(h i).final q z hz]
      decide

def positivityPair (A : Automaton 2 Int) : Pair 2 :=
  fun i => normalize (positivitySide A i) unitShift

/-- Direct semantic reduction of binary signed-unit nonnegativity to all-cap
agreement of the two singleton roots of one finite, three-phase interface. -/
theorem nonnegative_iff_all_clients {A : Automaton 2 Int} (h : SignedUnit A) :
    NonnegativeNonempty A ↔ ∀ B d (c : Client (interface (positivityPair A) unitMask) d .start),
      ClientAgree (pricing _ unitMask) B (rooted _ unitMask false) (rooted _ unitMask true) c :=
  (nonnegative_iff_side_series A).trans (signed_series_eq_iff_all_clients (positivitySide A)
    unitShift unitMask (fun i => small_admissible (small_side h i)) (small_bounded (small_side h)))

/-- The restricted embedding charges only 0, 1 or 2, on every actual row. -/
theorem cell_fee_le_two {M : Pair l} (hb : Bounded M unitMask) {v : Phase}
    (a : Command l v) (s : State M v) {t f} (row : (t,f) ∈ cell M unitMask a s) : f ≤ 2 := by
  cases a with
  | start =>
    rcases List.mem_cons.mp row with eq | hm
    · rw [(Prod.mk.inj eq).2]; decide
    · obtain ⟨q,hq,_⟩ := mem_tag.1 hm
      have := hb.initial s q f hq
      exact Nat.le_trans this (by decide)
  | read a =>
    cases s with
    | mask => exact (Prod.mk.inj (List.mem_singleton.mp row)).2 ▸ Nat.le_refl _
    | sink => rw [(Prod.mk.inj (List.mem_singleton.mp row)).2]; decide
    | src i q =>
      by_cases he : (M i).edges q a = []
      · change (t,f) ∈ readRows M unitMask a (.src i q) at row
        rw [readRows,if_pos he] at row
        rw [(Prod.mk.inj (List.mem_singleton.mp row)).2]; decide
      · change (t,f) ∈ readRows M unitMask a (.src i q) at row
        rw [readRows,if_neg he] at row
        obtain ⟨t',ht,_⟩ := mem_tag.1 row
        exact hb.edges i q a t' f ht
  | commit =>
    have hf := (Prod.mk.inj (List.mem_singleton.mp row)).2
    cases s with
    | mask | sink => rw [hf]; exact Nat.zero_le _
    | src i q =>
      cases he : (M i).final q with
      | none => simp [he] at hf; omega
      | some j =>
        have le := hb.final i q j he
        simp [he] at hf
        exact hf ▸ le.trans (by decide)
  | tick =>
    cases s <;> rw [(Prod.mk.inj (List.mem_singleton.mp row)).2] <;> decide

theorem positivity_fee_le_two {A : Automaton 2 Int} (h : SignedUnit A) {v : Phase}
    (a : Command 2 v) (s : State (positivityPair A) v) {t f}
    (row : (t,f) ∈ cell (positivityPair A) unitMask a s) : f ≤ 2 :=
  cell_fee_le_two (small_bounded (small_side h)) a s row


/-! ## Computing common shifts and mask prices from finite entries -/

private def initialEntries {W : Type} (A : Automaton l W) := A.initial.map Prod.snd

private def edgeEntries {W : Type} (A : Automaton l W) :=
  (List.finRange A.size).flatMap fun q => (List.finRange l).flatMap fun a => (A.edges q a).map Prod.snd

private def finalEntries {W : Type} (A : Automaton l W) :=
  (List.finRange A.size).flatMap fun q => (A.final q).toList

private theorem mem_initialEntries {W : Type} {A : Automaton l W} {x : W} :
    x ∈ initialEntries A ↔ ∃ q, (q,x) ∈ A.initial := by
  simp [initialEntries]

private theorem mem_edgeEntries {W : Type} {A : Automaton l W} {x : W} :
    x ∈ edgeEntries A ↔ ∃ q a t, (t,x) ∈ A.edges q a := by
  simp [edgeEntries,List.mem_finRange]

private theorem mem_finalEntries {W : Type} {A : Automaton l W} {x : W} :
    x ∈ finalEntries A ↔ ∃ q, A.final q = some x := by
  simp [finalEntries,List.mem_finRange]

private def jointMax {W : Type} (A : Bool → Automaton l W) (f : W → Nat)
    (entries : Automaton l W → List W) : Nat :=
  ((entries (A false) ++ entries (A true)).map f).foldr max 0

private theorem jointMax_le {W : Type} (A : Bool → Automaton l W) (f : W → Nat)
    (entries : Automaton l W → List W) (cap : Nat) :
    jointMax A f entries ≤ cap ↔ ∀ i x, x ∈ entries (A i) → f x ≤ cap := by
  have fold (ns : List Nat) : ns.foldr max 0 ≤ cap ↔ ∀ n ∈ ns, n ≤ cap := by
    induction ns with
    | nil => simp
    | cons x xs ih => simp [ih]
  simp only [jointMax,fold,List.mem_map,forall_exists_index,and_imp,List.mem_append]
  constructor
  · intro h i x hx
    cases i with
    | false => exact h _ _ (Or.inl hx) rfl
    | true => exact h _ _ (Or.inr hx) rfl
  · intro h _ x hx rfl
    exact hx.elim (h false x) (h true x)

private theorem le_jointMax {W : Type} (A : Bool → Automaton l W) (f : W → Nat)
    (entries : Automaton l W → List W) (i : Bool) (x : W) (mem : x ∈ entries (A i)) :
    f x ≤ jointMax A f entries := (jointMax_le A f entries _).mp (Nat.le_refl _) i x mem

/-- Exact coordinatewise maxima, including a baseline of zero for empty registries. -/
def commonMask (M : Pair l) : Charges :=
  ⟨jointMax M id initialEntries,jointMax M id edgeEntries,jointMax M id finalEntries⟩

theorem commonMask_bounded (M : Pair l) : Bounded M (commonMask M) where
  initial i q f hm := le_jointMax M id initialEntries i f (mem_initialEntries.mpr ⟨q,hm⟩)
  edges i q a t f hm := le_jointMax M id edgeEntries i f (mem_edgeEntries.mpr ⟨q,a,t,hm⟩)
  final i q f hm := le_jointMax M id finalEntries i f (mem_finalEntries.mpr ⟨q,hm⟩)

theorem commonMask_le {M : Pair l} {b : Charges} (h : Bounded M b) :
    (commonMask M).start ≤ b.start ∧ (commonMask M).letter ≤ b.letter ∧ (commonMask M).commit ≤ b.commit := by
  refine ⟨(jointMax_le ..).2 ?_,(jointMax_le ..).2 ?_,(jointMax_le ..).2 ?_⟩
  · intro i f hf
    obtain ⟨q,hm⟩ := mem_initialEntries.mp hf
    exact h.initial i q f hm
  · intro i f hf
    obtain ⟨q,a,t,hm⟩ := mem_edgeEntries.mp hf
    exact h.edges i q a t f hm
  · intro i f hf
    obtain ⟨q,hm⟩ := mem_finalEntries.mp hf
    exact h.final i q f hm

def commonShift (A : Bool → Automaton l Int) : Charges :=
  let need := fun z : Int => (-z).toNat
  ⟨jointMax A need initialEntries,jointMax A need edgeEntries,jointMax A need finalEntries⟩

theorem commonShift_admissible (A : Bool → Automaton l Int) (i : Bool) : Admissible (A i) (commonShift A) where
  initial q f hm := by
    have h := le_jointMax A (fun z => (-z).toNat) initialEntries i f (mem_initialEntries.mpr ⟨q,hm⟩)
    change 0 ≤ f + (jointMax A _ initialEntries : Nat)
    omega
  edges q a t f hm := by
    have h := le_jointMax A (fun z => (-z).toNat) edgeEntries i f (mem_edgeEntries.mpr ⟨q,a,t,hm⟩)
    change 0 ≤ f + (jointMax A _ edgeEntries : Nat)
    omega
  final q f hm := by
    have h := le_jointMax A (fun z => (-z).toNat) finalEntries i f (mem_finalEntries.mpr ⟨q,hm⟩)
    change 0 ≤ f + (jointMax A _ finalEntries : Nat)
    omega

/-- The complete finite translation computes both common shifts and common fees. -/
theorem signed_embedding (A : Bool → Automaton l Int) :
    let M := fun i => normalize (A i) (commonShift A)
    let b := commonMask M
    (∀ w, (A false).series w = (A true).series w) ↔
      ∀ B d (c : Client (interface M b) d .start),
        ClientAgree (pricing M b) B (rooted M b false) (rooted M b true) c :=
  signed_series_eq_iff_all_clients A _ _ (commonShift_admissible A) (commonMask_bounded _)


private def control : Automaton 2 Int where
  size := 1
  initial := [(0,0)]
  edges _ a := if a = 0 then [(0,-1)] else []
  final _ := some 0

private theorem control_restricted : SignedUnit control where
  initial q f h := (Prod.mk.inj (List.mem_singleton.mp h)).2
  edges q a t f h := by
    by_cases ha : a = 0
    · change (t,f) ∈ (if a = 0 then [(_,(-1:Int))] else []) at h
      rw [if_pos ha] at h
      exact Or.inl (Prod.mk.inj (List.mem_singleton.mp h)).2
    · change (t,f) ∈ (if a = 0 then [(_,(-1:Int))] else []) at h
      rw [if_neg ha] at h
      exact False.elim (List.not_mem_nil h)
  final q f h := (Option.some.inj h).symm

-- One minus-one letter has shifted score zero on the left and one on the right.
-- A missing letter is absent on the left and has the zero-branch score on the right.
example : control.series [0] = some (-1) ∧ control.series [1] = none ∧
    (positivityPair control false).series [0] = some 0 ∧
    (positivityPair control true).series [0] = some 1 ∧
    (positivityPair control false).series [1] = none ∧
    (positivityPair control true).series [1] = some 1 := by decide

private theorem control_bounds : Bounded (positivityPair control) unitMask :=
  small_bounded (small_side control_restricted)

-- Even after commit and the first tick both attained thresholds are two.
example (i : Bool) :
    Worst (earlyTest (positivityPair control) unitMask [0] false) i 2 ∧
    Worst (test (positivityPair control) unitMask [0] 0 false) i 2 ∧
    Worst (test (positivityPair control) unitMask [0] 1 false) i 2 := by
  cases i <;> exact ⟨worst_early control_bounds _ _ _, worst_test control_bounds _ _ _ _,
    worst_test control_bounds _ _ _ _⟩

-- The second tick distinguishes the actual clients at cap two, with equal rejecting verdicts.
example :
    let M := positivityPair control
    let c := test M unitMask [0] 2 false
    Worst c true 3 ∧ Worst c false 2 ∧
      ¬ Fits (pricing M unitMask) 2 (rooted M unitMask true) c ∧
      Fits (pricing M unitMask) 2 (rooted M unitMask false) c := by
  apply separator control_bounds [0] true false (h := 1) (by decide)
  intro x hx
  have eq : (positivityPair control false).series [0] = some 0 := by decide
  rw [eq] at hx
  cases hx
  decide

private def noEdges : Automaton 2 Int := { control with edges := fun _ _ => [] }

private def absentZero (i : Bool) := normalize (if i then control else noEdges) unitShift

-- With an absent score versus present zero, the mask can hide the difference
-- through two ticks, and tick three separates at cap two.
example : (absentZero false).series [0] = none ∧ (absentZero true).series [0] = some 0 := by decide


private theorem absentZero_bounded : Bounded absentZero unitMask := by
  apply small_bounded (A := fun i => if i then control else noEdges)
  intro i
  cases i with
  | false =>
    refine ⟨control_restricted.initial,?_,control_restricted.final⟩
    intro q a t f h
    exact False.elim (List.not_mem_nil h)
  | true =>
    refine ⟨control_restricted.initial,?_,control_restricted.final⟩
    intro q a t f h
    have := control_restricted.edges q a t f h
    omega

example (i : Bool) : Worst (test absentZero unitMask [0] 2 true) i 2 := by
  cases i <;> exact worst_test absentZero_bounded _ _ _ _

example :
    let c := test absentZero unitMask [0] 3 true
    Worst c true 3 ∧ Worst c false 2 ∧
      ¬ Fits (pricing absentZero unitMask) 2 (rooted absentZero unitMask true) c ∧
      Fits (pricing absentZero unitMask) 2 (rooted absentZero unitMask false) c := by
  apply separator absentZero_bounded [0] true false (h := 0) (by decide)
  intro x hx
  have eq : (absentZero false).series [0] = none := by decide
  rw [eq] at hx
  cases hx

private def signedBoundary (i : Bool) : Automaton 1 Int where
  size := 1
  initial := [(0,if i then 4 else -5)]
  edges _ _ := [(0,if i then 1 else -2)]
  final _ := some (if i then -1 else -3)

-- The two-letter affine offset is 12. The normalized scores are 0 and 17.
example :
    let s := commonShift signedBoundary
    let M := fun i => normalize (signedBoundary i) s
    let w : List (Fin 1) := [0,0]
    s = ⟨5,2,3⟩ ∧ commonMask M = ⟨9,3,2⟩ ∧
    (signedBoundary false).series w = some (-12) ∧ (signedBoundary true).series w = some 5 ∧
    (M false).series w = some 0 ∧ (M true).series w = some 17 := by decide

end Minerva.Transition.AllCapWeightedEmbedding

/-- info: 'Minerva.Transition.AllCapWeightedEmbedding.table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AllCapWeightedEmbedding.table

/-- info: 'Minerva.Transition.AllCapWeightedEmbedding.high_iff_accepting' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AllCapWeightedEmbedding.high_iff_accepting

/-- info: 'Minerva.Transition.AllCapWeightedEmbedding.series_le_exposure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AllCapWeightedEmbedding.series_le_exposure

/-- info: 'Minerva.Transition.AllCapWeightedEmbedding.worst_root_halt' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.AllCapWeightedEmbedding.worst_root_halt

/-- info: 'Minerva.Transition.AllCapWeightedEmbedding.worst_early' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AllCapWeightedEmbedding.worst_early

/-- info: 'Minerva.Transition.AllCapWeightedEmbedding.worst_test' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AllCapWeightedEmbedding.worst_test

/-- info: 'Minerva.Transition.AllCapWeightedEmbedding.ending_support' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AllCapWeightedEmbedding.ending_support

/-- info: 'Minerva.Transition.AllCapWeightedEmbedding.separator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AllCapWeightedEmbedding.separator

/-- info: 'Minerva.Transition.AllCapWeightedEmbedding.series_eq_iff_all_clients' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AllCapWeightedEmbedding.series_eq_iff_all_clients

/-- info: 'Minerva.Transition.AllCapWeightedEmbedding.normalize_series' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AllCapWeightedEmbedding.normalize_series

/-- info: 'Minerva.Transition.AllCapWeightedEmbedding.signed_series_eq_iff_all_clients' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AllCapWeightedEmbedding.signed_series_eq_iff_all_clients

/-- info: 'Minerva.Transition.AllCapWeightedEmbedding.nonnegative_iff_side_series' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AllCapWeightedEmbedding.nonnegative_iff_side_series

/-- info: 'Minerva.Transition.AllCapWeightedEmbedding.nonnegative_iff_all_clients' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AllCapWeightedEmbedding.nonnegative_iff_all_clients

/-- info: 'Minerva.Transition.AllCapWeightedEmbedding.cell_fee_le_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AllCapWeightedEmbedding.cell_fee_le_two

/-- info: 'Minerva.Transition.AllCapWeightedEmbedding.positivity_fee_le_two' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AllCapWeightedEmbedding.positivity_fee_le_two

/-- info: 'Minerva.Transition.AllCapWeightedEmbedding.commonMask_bounded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AllCapWeightedEmbedding.commonMask_bounded

/-- info: 'Minerva.Transition.AllCapWeightedEmbedding.commonMask_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AllCapWeightedEmbedding.commonMask_le

/-- info: 'Minerva.Transition.AllCapWeightedEmbedding.commonShift_admissible' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AllCapWeightedEmbedding.commonShift_admissible

/-- info: 'Minerva.Transition.AllCapWeightedEmbedding.signed_embedding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.AllCapWeightedEmbedding.signed_embedding
