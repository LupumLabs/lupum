import Minerva.Transition.Matching

/-! Recorded replies retain intermediate states, so fixed matching composes without choice. -/

namespace Minerva.Transition

open MinervaOrder.Spine

universe u v w x y z q r s t k l

/-- Each edge stores its label and reached state; its source is the preceding state. -/
abbrev RecordedEdges (S : Type u) (A : Type v) := List (A × S)

namespace RecordedEdges

variable {S : Type u} {A : Type v}

def word (edges : RecordedEdges S A) : List A := edges.map Prod.fst

def finish (start : S) : RecordedEdges S A → S
  | [] => start
  | (_, middle) :: rest => finish middle rest

/-- Certification constrains the stored trajectory, rather than selecting one. -/
def Valid (system : LTS S A) (start : S) : RecordedEdges S A → Prop
  | [] => True
  | (event, middle) :: rest => system.step start event middle ∧ Valid system middle rest

def realize (system : LTS S A) (start : S) (edges : RecordedEdges S A)
    (legal : Valid system start edges) : Execution system start (finish start edges) :=
  match edges with
  | [] => .nil start
  | (event, middle) :: rest => .cons event legal.1 (realize system middle rest legal.2)

def ofExecution {system : LTS S A} {first last : S}
    (execution : Execution system first last) : RecordedEdges S A :=
  match execution with
  | .nil _ => []
  | @Execution.cons _ _ _ _ middle _ event _ rest =>
      (event, middle) :: ofExecution rest

theorem word_append (earlier suffix : RecordedEdges S A) :
    word (earlier ++ suffix) = word earlier ++ word suffix := by
  exact List.map_append

theorem finish_append (start : S) (earlier suffix : RecordedEdges S A) :
    finish start (earlier ++ suffix) = finish (finish start earlier) suffix := by
  induction earlier generalizing start with
  | nil => rfl
  | cons edge rest ih => exact ih edge.2

theorem valid_append {system : LTS S A} {start : S}
    {earlier suffix : RecordedEdges S A} (head : Valid system start earlier)
    (tail : Valid system (finish start earlier) suffix) :
    Valid system start (earlier ++ suffix) := by
  induction earlier generalizing start with
  | nil => exact tail
  | cons edge rest ih => exact ⟨head.1, ih head.2 tail⟩

/-- Realization copies all selected labels and states, regardless of the certificate. -/
theorem ofExecution_realize (system : LTS S A) (start : S) (edges : RecordedEdges S A)
    (legal : Valid system start edges) :
    ofExecution (realize system start edges legal) = edges := by
  induction edges generalizing start with
  | nil => rfl
  | cons edge rest ih =>
      exact congrArg (edge :: ·) (ih edge.2 legal.2)

theorem realize_word (system : LTS S A) (start : S) (edges : RecordedEdges S A)
    (legal : Valid system start edges) :
    (realize system start edges legal).word = word edges := by
  induction edges generalizing start with
  | nil => rfl
  | cons edge rest ih => exact congrArg (edge.1 :: ·) (ih edge.2 legal.2)

theorem path {system : LTS S A} {start : S} {edges : RecordedEdges S A}
    (legal : Valid system start edges) : system.Path (word edges) start (finish start edges) := by
  have result := (realize system start edges legal).path
  rw [realize_word] at result
  exact result

theorem ofExecution_word {system : LTS S A} {first last : S}
    (execution : Execution system first last) : word (ofExecution execution) = execution.word := by
  induction execution with
  | nil => rfl
  | cons event legal rest ih => exact congrArg (event :: ·) ih

theorem ofExecution_finish {system : LTS S A} {first last : S}
    (execution : Execution system first last) : finish first (ofExecution execution) = last := by
  induction execution with
  | nil => rfl
  | cons event legal rest ih => exact ih

theorem ofExecution_valid {system : LTS S A} {first last : S}
    (execution : Execution system first last) : Valid system first (ofExecution execution) := by
  induction execution with
  | nil => exact True.intro
  | cons event legal rest ih => exact ⟨legal, ih⟩

theorem ofExecution_append {system : LTS S A} {first middle last : S}
    (earlier : Execution system first middle) (suffix : Execution system middle last) :
    ofExecution (earlier.append suffix) = ofExecution earlier ++ ofExecution suffix := by
  induction earlier with
  | nil => rfl
  | cons event legal rest ih => exact congrArg ((_ , _) :: ·) (ih suffix)

/-- The endpoint of a nonempty retained prefix is the reached state on its last edge. -/
theorem finish_take_succ (initial : S) (edges : RecordedEdges S A) (k : Nat)
    (bound : k < edges.length) :
    finish initial (edges.take (k + 1)) = edges[k].2 := by
  induction edges generalizing initial k with
  | nil => simp at bound
  | cons head tail ih =>
      cases k with
      | zero => rfl
      | succ k => exact ih head.2 k (by simpa using bound)

/-- Legality at an index uses exactly the preceding retained prefix and stored edge. -/
theorem step_getElem {system : LTS S A} (initial : S) (edges : RecordedEdges S A)
    (legal : Valid system initial edges) (k : Nat) (bound : k < edges.length) :
    system.step (finish initial (edges.take k)) edges[k].1 edges[k].2 := by
  induction edges generalizing initial k with
  | nil => simp at bound
  | cons head tail ih =>
      cases k with
      | zero => exact legal.1
      | succ k => exact ih head.2 legal.2 k (by simpa using bound)

end RecordedEdges

/-- The endpoint is derived from the current start and these selected edges. -/
structure FragmentReply (S : Type u) (A : Type v) (M : Type w) where
  edges : RecordedEdges S A
  memory : M

namespace FragmentReply

variable {S : Type u} {A : Type v} {M : Type w} {N : Type x}

def append (earlier suffix : FragmentReply S A M) : FragmentReply S A M :=
  ⟨earlier.edges ++ suffix.edges, suffix.memory⟩

def toReply (reply : FragmentReply S A M) (start : S) : Reply S A M :=
  ⟨RecordedEdges.word reply.edges, RecordedEdges.finish start reply.edges, reply.memory⟩

def mapMemory (map : M → N) (reply : FragmentReply S A M) : FragmentReply S A N :=
  ⟨reply.edges, map reply.memory⟩

theorem append_assoc (one two three : FragmentReply S A M) :
    (one.append two).append three = one.append (two.append three) := by
  simp only [append, List.append_assoc]

theorem toReply_append (earlier suffix : FragmentReply S A M) (start : S) :
    (earlier.append suffix).toReply start =
      (earlier.toReply start).append
        (suffix.toReply (RecordedEdges.finish start earlier.edges)) := by
  simp only [append, toReply, Reply.append, RecordedEdges.word_append,
    RecordedEdges.finish_append]

end FragmentReply

/-- Like `Selector`, this consumes only the recorded step and current matching data. -/
structure FragmentSelector (C : Type u) (A : Type v) (D : Type w) (B : Type x)
    (M : Type q) where
  reply : C → D → M → A → C → FragmentReply D B M

/-- Intermediate state and both memories survive an entire composed reply. -/
structure CompositionMemory (D : Type u) (M : Type v) (N : Type w) where
  middle : D
  first : M
  second : N

namespace CompositionMemory

variable {C : Type u} {D : Type w} {E : Type y} {M : Type q} {N : Type r} {P : Type s}

def Related (first : C → D → M → Prop) (second : D → E → N → Prop)
    (concrete : C) (abstract : E) (memory : CompositionMemory D M N) : Prop :=
  first concrete memory.middle memory.first ∧ second memory.middle abstract memory.second

def reassociate (memory : CompositionMemory E (CompositionMemory D M N) P) :
    CompositionMemory D M (CompositionMemory E N P) :=
  ⟨memory.first.middle, memory.first.first, ⟨memory.middle, memory.first.second, memory.second⟩⟩

def unreassociate (memory : CompositionMemory D M (CompositionMemory E N P)) :
    CompositionMemory E (CompositionMemory D M N) P :=
  ⟨memory.second.middle, ⟨memory.middle, memory.first, memory.second.first⟩, memory.second.second⟩

theorem unreassociate_reassociate (memory : CompositionMemory E (CompositionMemory D M N) P) :
    unreassociate (reassociate memory) = memory := by
  rfl

theorem reassociate_unreassociate (memory : CompositionMemory D M (CompositionMemory E N P)) :
    reassociate (unreassociate memory) = memory := by
  rfl

end CompositionMemory

namespace FragmentSelector

variable {C : Type u} {A : Type v} {D : Type w} {B : Type x} {M : Type q} {O : Type l}

def toSelector (selector : FragmentSelector C A D B M) : Selector C A D B M where
  reply first state memory event last := (selector.reply first state memory event last).toReply state

/-- Every stored edge invokes the selector, including edges with no observations. -/
def runEdges (selector : FragmentSelector C A D B M) (first : C)
    (edges : RecordedEdges C A) (state : D) (memory : M) : FragmentReply D B M :=
  match edges with
  | [] => ⟨[], memory⟩
  | (event, middle) :: rest =>
      let head := selector.reply first state memory event middle
      head.append (selector.runEdges middle rest (RecordedEdges.finish state head.edges) head.memory)

def run (selector : FragmentSelector C A D B M) {system : LTS C A} {first last : C}
    (execution : Execution system first last) (state : D) (memory : M) : FragmentReply D B M :=
  selector.runEdges first (RecordedEdges.ofExecution execution) state memory

theorem runEdges_append (selector : FragmentSelector C A D B M) (first : C)
    (earlier suffix : RecordedEdges C A) (state : D) (memory : M) :
    selector.runEdges first (earlier ++ suffix) state memory =
      (selector.runEdges first earlier state memory).append
        (selector.runEdges (RecordedEdges.finish first earlier) suffix
          (RecordedEdges.finish state (selector.runEdges first earlier state memory).edges)
          (selector.runEdges first earlier state memory).memory) := by
  induction earlier generalizing first state memory with
  | nil => rfl
  | cons edge rest ih =>
      rcases edge with ⟨event, middle⟩
      simp only [List.cons_append, runEdges]
      rw [ih]
      simp only [FragmentReply.append, RecordedEdges.finish, RecordedEdges.finish_append,
        List.append_assoc]

theorem run_append (selector : FragmentSelector C A D B M) {system : LTS C A}
    {first middle last : C} (earlier : Execution system first middle)
    (suffix : Execution system middle last) (state : D) (memory : M) :
    selector.run (earlier.append suffix) state memory =
      (selector.run earlier state memory).append
        (selector.run suffix (RecordedEdges.finish state (selector.run earlier state memory).edges)
          (selector.run earlier state memory).memory) := by
  simp only [run, RecordedEdges.ofExecution_append, runEdges_append,
    RecordedEdges.ofExecution_finish]

theorem edges_prefix (selector : FragmentSelector C A D B M) {system : LTS C A}
    {first middle last : C} (earlier : Execution system first middle)
    (suffix : Execution system middle last) (state : D) (memory : M) :
    ∃ tail, (selector.run (earlier.append suffix) state memory).edges =
      (selector.run earlier state memory).edges ++ tail := by
  rw [run_append]
  exact ⟨_, rfl⟩

/-- Projection agrees with the existing fold on the same recorded execution. -/
theorem run_toSelector (selector : FragmentSelector C A D B M) {system : LTS C A}
    {first last : C} (execution : Execution system first last) (state : D) (memory : M) :
    (selector.run execution state memory).toReply state = selector.toSelector.run execution state memory := by
  induction execution generalizing state memory with
  | nil => rfl
  | cons event legal rest ih =>
      change ((selector.reply _ state memory event _).append
        (selector.run rest (RecordedEdges.finish state (selector.reply _ state memory event _).edges)
          (selector.reply _ state memory event _).memory)).toReply state = _
      rw [FragmentReply.toReply_append, ih]
      rfl

theorem runEdges_toSelector (selector : FragmentSelector C A D B M) {system : LTS C A}
    {first : C} {edges : RecordedEdges C A} (legal : RecordedEdges.Valid system first edges)
    (state : D) (memory : M) :
    (selector.runEdges first edges state memory).toReply state =
      selector.toSelector.run (RecordedEdges.realize system first edges legal) state memory := by
  have result := selector.run_toSelector (RecordedEdges.realize system first edges legal) state memory
  simpa only [run, RecordedEdges.ofExecution_realize] using result

/-- Stored edges are certified separately from the unchanged erased matching contract. -/
structure Lawful (selector : FragmentSelector C A D B M) (concrete : LTS C A)
    (abstract : LTS D B) (related : C → D → M → Prop)
    (observeConcrete : A → List O) (observeAbstract : B → List O) : Prop where
  realizes : ∀ {first last : C} {state : D} {memory : M} {event : A},
    related first state memory → concrete.step first event last →
      RecordedEdges.Valid abstract state (selector.reply first state memory event last).edges
  correct : selector.toSelector.Correct concrete abstract related observeConcrete observeAbstract

private theorem lawful_runEdges_valid {selector : FragmentSelector C A D B M}
    {concrete : LTS C A} {abstract : LTS D B} {related : C → D → M → Prop}
    {observeConcrete : A → List O} {observeAbstract : B → List O}
    (lawful : selector.Lawful concrete abstract related observeConcrete observeAbstract)
    {first : C} {edges : RecordedEdges C A} (legal : RecordedEdges.Valid concrete first edges)
    {state : D} {memory : M} (initial : related first state memory) :
    RecordedEdges.Valid abstract state (selector.runEdges first edges state memory).edges := by
  induction edges generalizing first state memory with
  | nil => exact True.intro
  | cons edge rest ih =>
      rcases edge with ⟨event, middle⟩
      have headValid := lawful.realizes initial legal.1
      have headRelated := (lawful.correct.step initial legal.1).2.1
      change related middle
        (RecordedEdges.finish state (selector.reply first state memory event middle).edges)
        (selector.reply first state memory event middle).memory at headRelated
      exact RecordedEdges.valid_append headValid (ih legal.2 headRelated)

theorem Lawful.runEdges {selector : FragmentSelector C A D B M}
    {concrete : LTS C A} {abstract : LTS D B} {related : C → D → M → Prop}
    {observeConcrete : A → List O} {observeAbstract : B → List O}
    (lawful : selector.Lawful concrete abstract related observeConcrete observeAbstract)
    {first : C} {edges : RecordedEdges C A} (legal : RecordedEdges.Valid concrete first edges)
    {state : D} {memory : M} (initial : related first state memory) :
    let reply := selector.runEdges first edges state memory
    RecordedEdges.Valid abstract state reply.edges ∧
      related (RecordedEdges.finish first edges) (RecordedEdges.finish state reply.edges) reply.memory ∧
      (RecordedEdges.word edges).flatMap observeConcrete =
        (RecordedEdges.word reply.edges).flatMap observeAbstract := by
  have certified := lawful.correct.run (RecordedEdges.realize concrete first edges legal) initial
  rw [← selector.runEdges_toSelector legal state memory, RecordedEdges.realize_word] at certified
  exact ⟨lawful_runEdges_valid lawful legal initial, certified.2⟩

theorem Lawful.run {selector : FragmentSelector C A D B M}
    {concrete : LTS C A} {abstract : LTS D B} {related : C → D → M → Prop}
    {observeConcrete : A → List O} {observeAbstract : B → List O}
    (lawful : selector.Lawful concrete abstract related observeConcrete observeAbstract)
    {first last : C} (execution : Execution concrete first last) {state : D} {memory : M}
    (initial : related first state memory) :
    let reply := selector.run execution state memory
    RecordedEdges.Valid abstract state reply.edges ∧
      related last (RecordedEdges.finish state reply.edges) reply.memory ∧
      execution.word.flatMap observeConcrete = (RecordedEdges.word reply.edges).flatMap observeAbstract := by
  have certified := lawful.runEdges (RecordedEdges.ofExecution_valid execution) initial
  simpa only [FragmentSelector.run, RecordedEdges.ofExecution_finish,
    RecordedEdges.ofExecution_word] using certified

variable {E : Type y} {G : Type z} {N : Type r}

/-- Composition preserves the final layer's intermediate states for further matching. -/
def compose (first : FragmentSelector C A D B M) (second : FragmentSelector D B E G N) :
    FragmentSelector C A E G (CompositionMemory D M N) where
  reply concrete state memory event last :=
    let head := first.reply concrete memory.middle memory.first event last
    let tail := second.runEdges memory.middle head.edges state memory.second
    ⟨tail.edges, ⟨RecordedEdges.finish memory.middle head.edges, head.memory, tail.memory⟩⟩

/-- Nested folding agrees with one composed fold, including empty replies and memory changes. -/
theorem runEdges_compose (first : FragmentSelector C A D B M)
    (second : FragmentSelector D B E G N) (concrete : C) (edges : RecordedEdges C A)
    (state : E) (memory : CompositionMemory D M N) :
    (first.compose second).runEdges concrete edges state memory =
      let head := first.runEdges concrete edges memory.middle memory.first
      let tail := second.runEdges memory.middle head.edges state memory.second
      ⟨tail.edges, ⟨RecordedEdges.finish memory.middle head.edges, head.memory, tail.memory⟩⟩ := by
  induction edges generalizing concrete state memory with
  | nil => rfl
  | cons edge rest ih =>
      rcases edge with ⟨event, middle⟩
      simp only [runEdges]
      rw [ih]
      simp only [compose, FragmentReply.append]
      rw [second.runEdges_append]
      simp only [FragmentReply.append, RecordedEdges.finish_append]

theorem run_compose (first : FragmentSelector C A D B M)
    (second : FragmentSelector D B E G N) {system : LTS C A} {concrete last : C}
    (execution : Execution system concrete last) (state : E) (memory : CompositionMemory D M N) :
    (first.compose second).run execution state memory =
      let head := first.run execution memory.middle memory.first
      let tail := second.runEdges memory.middle head.edges state memory.second
      ⟨tail.edges, ⟨RecordedEdges.finish memory.middle head.edges, head.memory, tail.memory⟩⟩ :=
  first.runEdges_compose second concrete (RecordedEdges.ofExecution execution) state memory

theorem Lawful.compose {first : FragmentSelector C A D B M}
    {second : FragmentSelector D B E G N} {concrete : LTS C A} {middle : LTS D B}
    {abstract : LTS E G} {relatedFirst : C → D → M → Prop} {relatedSecond : D → E → N → Prop}
    {observeConcrete : A → List O} {observeMiddle : B → List O} {observeAbstract : G → List O}
    (lawfulFirst : first.Lawful concrete middle relatedFirst observeConcrete observeMiddle)
    (lawfulSecond : second.Lawful middle abstract relatedSecond observeMiddle observeAbstract) :
    (first.compose second).Lawful concrete abstract
      (CompositionMemory.Related relatedFirst relatedSecond) observeConcrete observeAbstract := by
  constructor
  · intro source target state memory event initial legal
    exact (lawfulSecond.runEdges (lawfulFirst.realizes initial.1 legal) initial.2).1
  · constructor
    intro source target state memory initial event legal
    have firstCertified := lawfulFirst.correct.step initial.1 legal
    have secondCertified := lawfulSecond.runEdges (lawfulFirst.realizes initial.1 legal) initial.2
    refine ⟨RecordedEdges.path secondCertified.1, ⟨firstCertified.2.1, secondCertified.2.1⟩, ?_⟩
    exact firstCertified.2.2.trans secondCertified.2.2

variable {F : Type t} {H : Type k} {P : Type s}

/-- Associativity is pointwise data equality after reassociating the intermediate memories. -/
theorem compose_assoc (first : FragmentSelector C A D B M)
    (second : FragmentSelector D B E G N) (third : FragmentSelector E G F H P)
    (concrete : C) (state : F) (memory : CompositionMemory E (CompositionMemory D M N) P)
    (event : A) (last : C) :
    FragmentReply.mapMemory CompositionMemory.reassociate
        (((first.compose second).compose third).reply concrete state memory event last) =
      (first.compose (second.compose third)).reply concrete state
        (CompositionMemory.reassociate memory) event last := by
  let head := first.reply concrete memory.first.middle memory.first.first event last
  let middleReply := second.runEdges memory.first.middle head.edges memory.middle memory.first.second
  let lastReply := third.runEdges memory.middle middleReply.edges state memory.second
  change
    (⟨lastReply.edges, ⟨RecordedEdges.finish memory.first.middle head.edges, head.memory,
        ⟨RecordedEdges.finish memory.middle middleReply.edges, middleReply.memory, lastReply.memory⟩⟩⟩ :
      FragmentReply F H (CompositionMemory D M (CompositionMemory E N P))) =
    ⟨((second.compose third).runEdges memory.first.middle head.edges state
        ⟨memory.middle, memory.first.second, memory.second⟩).edges,
      ⟨RecordedEdges.finish memory.first.middle head.edges, head.memory,
        ((second.compose third).runEdges memory.first.middle head.edges state
          ⟨memory.middle, memory.first.second, memory.second⟩).memory⟩⟩
  rw [runEdges_compose]

end FragmentSelector
end Minerva.Transition

/-- info: 'Minerva.Transition.RecordedEdges.word_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.RecordedEdges.word_append

/-- info: 'Minerva.Transition.RecordedEdges.finish_append' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RecordedEdges.finish_append

/-- info: 'Minerva.Transition.RecordedEdges.valid_append' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RecordedEdges.valid_append

/-- info: 'Minerva.Transition.RecordedEdges.ofExecution_realize' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RecordedEdges.ofExecution_realize

/-- info: 'Minerva.Transition.RecordedEdges.realize_word' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RecordedEdges.realize_word

/-- info: 'Minerva.Transition.RecordedEdges.path' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RecordedEdges.path

/-- info: 'Minerva.Transition.RecordedEdges.ofExecution_word' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RecordedEdges.ofExecution_word

/-- info: 'Minerva.Transition.RecordedEdges.ofExecution_finish' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RecordedEdges.ofExecution_finish

/-- info: 'Minerva.Transition.RecordedEdges.ofExecution_valid' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RecordedEdges.ofExecution_valid

/-- info: 'Minerva.Transition.RecordedEdges.ofExecution_append' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RecordedEdges.ofExecution_append

/-- info: 'Minerva.Transition.RecordedEdges.finish_take_succ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.RecordedEdges.finish_take_succ

/-- info: 'Minerva.Transition.RecordedEdges.step_getElem' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.RecordedEdges.step_getElem

/-- info: 'Minerva.Transition.FragmentReply.append_assoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FragmentReply.append_assoc

/-- info: 'Minerva.Transition.FragmentReply.toReply_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FragmentReply.toReply_append

/-- info: 'Minerva.Transition.CompositionMemory.unreassociate_reassociate' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.CompositionMemory.unreassociate_reassociate

/-- info: 'Minerva.Transition.CompositionMemory.reassociate_unreassociate' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.CompositionMemory.reassociate_unreassociate

/-- info: 'Minerva.Transition.FragmentSelector.runEdges_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FragmentSelector.runEdges_append

/-- info: 'Minerva.Transition.FragmentSelector.run_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FragmentSelector.run_append

/-- info: 'Minerva.Transition.FragmentSelector.edges_prefix' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FragmentSelector.edges_prefix

/-- info: 'Minerva.Transition.FragmentSelector.run_toSelector' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FragmentSelector.run_toSelector

/-- info: 'Minerva.Transition.FragmentSelector.runEdges_toSelector' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FragmentSelector.runEdges_toSelector

/-- info: 'Minerva.Transition.FragmentSelector.Lawful.runEdges' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FragmentSelector.Lawful.runEdges

/-- info: 'Minerva.Transition.FragmentSelector.Lawful.run' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FragmentSelector.Lawful.run

/-- info: 'Minerva.Transition.FragmentSelector.runEdges_compose' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FragmentSelector.runEdges_compose

/-- info: 'Minerva.Transition.FragmentSelector.run_compose' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FragmentSelector.run_compose

/-- info: 'Minerva.Transition.FragmentSelector.Lawful.compose' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FragmentSelector.Lawful.compose

/-- info: 'Minerva.Transition.FragmentSelector.compose_assoc' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.FragmentSelector.compose_assoc

/-- info: 'Minerva.Transition.RecordedEdges.realize' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RecordedEdges.realize

/-- info: 'Minerva.Transition.RecordedEdges.ofExecution' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RecordedEdges.ofExecution

/-- info: 'Minerva.Transition.FragmentReply.toReply' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FragmentReply.toReply

/-- info: 'Minerva.Transition.CompositionMemory.reassociate' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.CompositionMemory.reassociate

/-- info: 'Minerva.Transition.FragmentSelector.toSelector' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FragmentSelector.toSelector

/-- info: 'Minerva.Transition.FragmentSelector.runEdges' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FragmentSelector.runEdges

/-- info: 'Minerva.Transition.FragmentSelector.run' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FragmentSelector.run

/-- info: 'Minerva.Transition.FragmentSelector.compose' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.FragmentSelector.compose
