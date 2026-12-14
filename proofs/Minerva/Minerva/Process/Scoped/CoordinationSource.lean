import Minerva.Process.Scoped.CoordinationEncoding
import Minerva.Process.Scoped.Support

/-!
# Coordination encodings are finite sources

Vertex inputs occupy the first input interval; branch inputs occupy the second.
Output identities separate the initial token, vertex grants and edge departures.
Every edge occurs under its unique source server, even when destinations merge.
-/

namespace Minerva.Process.Scoped.CoordinationGraph

variable {vertices edges : ℕ} (graph : Graph vertices edges)

private theorem mem_parallel_prefixes {n : ℕ} (processes : List (Process n)) (occurrence : Prefix) :
    occurrence ∈ (processes.foldr Process.parallel Process.zero).prefixes ↔
      ∃ process ∈ processes, occurrence ∈ process.prefixes := by
  induction processes with
  | nil => simp [Process.prefixes]
  | cons process rest ih => simp [Process.prefixes, ih, or_and_right, exists_or]

private theorem parallel_nodup {α : Type*} {n : ℕ} (items : List α) (f : α → Process n)
    (unique : items.Nodup) (each : ∀ item ∈ items, (f item).prefixes.Nodup)
    (separate : ∀ a ∈ items, ∀ b ∈ items, a ≠ b → Disjoint (f a).prefixes (f b).prefixes) :
    ((items.map f).foldr Process.parallel Process.zero).prefixes.Nodup := by
  induction items with
  | nil => simp [Process.prefixes]
  | cons item rest ih =>
      simp only [List.nodup_cons] at unique
      simp only [List.map_cons, List.foldr_cons, Process.prefixes, Multiset.nodup_add]
      refine ⟨each item (by simp), ih unique.2 (fun x hx => each x (by simp [hx]))
        (fun a ha b hb ne => separate a (by simp [ha]) b (by simp [hb]) ne), ?_⟩
      refine Multiset.disjoint_left.mpr fun first second => ?_
      obtain ⟨process, member, contains⟩ := (mem_parallel_prefixes _ _).mp second
      obtain ⟨other, itemMem, rfl⟩ := List.mem_map.mp member
      exact Multiset.disjoint_left.mp
        (separate item (by simp) other (by simp [itemMem]) (fun eq => unique.1 (eq ▸ itemMem)))
        first contains

private theorem branch_member {n : ℕ} (names : Channels vertices n) (edge : Fin edges)
    (occurrence : Prefix) : occurrence ∈ (branch graph names edge).prefixes ↔
      occurrence = .input ⟨vertices + edge.val⟩ ∨ occurrence = .silent ⟨edge.val⟩ ∨
        occurrence = .output ⟨1 + vertices + edge.val⟩ := by
  simp [branch, successor, Ticket.output, Process.prefixes]

private theorem branch_disjoint {n : ℕ} (names : Channels vertices n)
    {first second : Fin edges} (different : first ≠ second) :
    Disjoint (branch graph names first).prefixes (branch graph names second).prefixes := by
  refine Multiset.disjoint_left.mpr fun hfirst hsecond => different ?_
  rcases (branch_member graph names first _).mp hfirst with rfl | rfl | rfl <;>
    rcases (branch_member graph names second _).mp hsecond with h | h | h <;>
    simp at h <;> exact Fin.ext (by omega)

private def Belongs (vertex : Fin vertices) (occurrence : Prefix) : Prop :=
  occurrence = .input ⟨vertex.val⟩ ∨ occurrence = .output ⟨1 + vertex.val⟩ ∨
    ∃ edge, graph.source edge = vertex ∧
      (occurrence = .input ⟨vertices + edge.val⟩ ∨ occurrence = .silent ⟨edge.val⟩ ∨
        occurrence = .output ⟨1 + vertices + edge.val⟩)

private theorem body_member {n : ℕ} (names : Channels vertices n) (vertex : Fin vertices)
    {occurrence : Prefix} (member : occurrence ∈ (vertexBody graph names vertex).prefixes) :
    occurrence = .output ⟨1 + vertex.val⟩ ∨ ∃ edge, graph.source edge = vertex ∧
      (occurrence = .input ⟨vertices + edge.val⟩ ∨ occurrence = .silent ⟨edge.val⟩ ∨
        occurrence = .output ⟨1 + vertices + edge.val⟩) := by
  unfold vertexBody at member
  split at member
  · simp [Process.prefixes] at member
  · simp only [Process.prefixes, Multiset.mem_add, Multiset.mem_cons,
      Multiset.notMem_zero, or_false] at member
    rcases member with same | member
    · exact Or.inl same
    · obtain ⟨process, member, contains⟩ := (mem_parallel_prefixes _ _).mp member
      obtain ⟨edge, edgeMem, rfl⟩ := List.mem_map.mp member
      exact Or.inr ⟨edge, (graph.mem_outgoing _ _).mp edgeMem,
        (branch_member graph names edge _).mp contains⟩

private theorem body_nodup {n : ℕ} (names : Channels vertices n) (vertex : Fin vertices) :
    (vertexBody graph names vertex).prefixes.Nodup := by
  unfold vertexBody
  split
  · simp [Process.prefixes]
  · simp only [Process.prefixes, Multiset.nodup_add]
    refine ⟨by simp, parallel_nodup _ _ (graph.outgoing_nodup vertex)
      (by intro edge _; simp [branch, successor, Process.prefixes])
      (by intro a _ b _ ne; exact branch_disjoint graph names ne), ?_⟩
    refine Multiset.disjoint_left.mpr fun first second => ?_
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at first
    subst first
    obtain ⟨process, member, contains⟩ := (mem_parallel_prefixes _ _).mp second
    obtain ⟨edge, _, rfl⟩ := List.mem_map.mp member
    rcases (branch_member graph names edge _).mp contains with h | h | h <;> simp at h
    omega

private theorem server_member {n : ℕ} (names : Channels vertices n) (vertex : Fin vertices)
    {occurrence : Prefix} (member : occurrence ∈ (server graph names vertex).prefixes) :
    Belongs graph vertex occurrence := by
  rcases Multiset.mem_cons.mp member with same | body
  · exact Or.inl same
  · exact Or.inr (body_member graph names.shift vertex body)

private theorem belongs_unique {first second : Fin vertices} {occurrence : Prefix}
    (left : Belongs graph first occurrence) (right : Belongs graph second occurrence) : first = second := by
  rcases left with rfl | rfl | ⟨a, source, rfl | rfl | rfl⟩ <;>
    rcases right with h | h | ⟨b, source', h | h | h⟩ <;>
    simp at h <;>
    first
    | contradiction
    | exact Fin.ext (by omega)
    | (have same : a = b := Fin.ext (by omega); simpa [same, source'] using source.symm)

private theorem server_nodup {n : ℕ} (names : Channels vertices n) (vertex : Fin vertices) :
    (server graph names vertex).prefixes.Nodup := by
  refine Multiset.nodup_cons.mpr ⟨?_, body_nodup graph names.shift vertex⟩
  intro member
  rcases body_member graph names.shift vertex member with h | ⟨edge, _, h | h | h⟩ <;>
    simp at h
  omega

private theorem close_prefixes (n : ℕ) (process : Process n) :
    (close n process).prefixes = process.prefixes := by
  induction n with
  | zero => rfl
  | succ n ih => rw [close, ih]; rfl

theorem encoded_prefixes_nodup : (encoded graph).prefixes.Nodup := by
  rw [encoded, close_prefixes]
  simp only [program, Process.prefixes, Multiset.nodup_add]
  refine ⟨by simp, parallel_nodup _ _ (List.nodup_finRange vertices)
    (fun vertex _ => server_nodup graph channels vertex) ?_, ?_⟩
  · intro first _ second _ ne
    exact Multiset.disjoint_left.mpr fun a b => ne
      (belongs_unique graph (server_member graph channels first a)
        (server_member graph channels second b))
  · refine Multiset.disjoint_left.mpr fun first second => ?_
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at first
    subst first
    obtain ⟨process, member, contains⟩ := (mem_parallel_prefixes _ _).mp second
    obtain ⟨vertex, _, rfl⟩ := List.mem_map.mp member
    rcases server_member graph channels vertex contains with h | h | ⟨edge, _, h | h | h⟩ <;>
      simp at h <;> omega

private theorem parallel_origins {n : ℕ} (processes : List (Process n))
    (empty : ∀ process ∈ processes, process.origins = 0) :
    (processes.foldr Process.parallel Process.zero).origins = 0 := by
  induction processes with
  | nil => rfl
  | cons process rest ih =>
      simp [Process.origins, empty process (by simp), ih (fun p hp => empty p (by simp [hp]))]

private theorem program_origins {n : ℕ} (names : Channels vertices n) :
    (program graph names).origins = 0 := by
  simp only [program, Process.origins, zero_add]
  apply parallel_origins
  intro process member
  obtain ⟨vertex, _, rfl⟩ := List.mem_map.mp member
  simp only [server, Process.origins, vertexBody]
  split
  · rfl
  · simp only [Process.origins, zero_add]
    apply parallel_origins
    intro process member
    obtain ⟨edge, _, rfl⟩ := List.mem_map.mp member
    rfl

private theorem close_origins (n : ℕ) (process : Process n) :
    (close n process).origins = ((List.range n).map Origin.mk : List Origin) + process.origins := by
  induction n with
  | zero => simp [close]
  | succ n ih =>
      rw [close, ih]
      simp [Process.origins, List.range_succ, List.map_append, ← Multiset.coe_add,
        ← Multiset.singleton_add, add_assoc]

theorem encoded_origins : (encoded graph).origins = allocation (vertices := vertices) := by
  rw [encoded, close_origins, program_origins, add_zero]
  rfl

def source : Source where
  process := encoded graph
  prefixes_unique := encoded_prefixes_nodup graph
  origins_unique := by
    rw [encoded_origins, allocation, Multiset.coe_nodup]
    exact List.nodup_range.map (fun _ _ equal => congrArg Origin.index equal)

theorem source_initial : (source graph).initial = state graph (initial graph) :=
  initial_state graph

theorem run_known {word : List Action} {next : State}
    (path : Scoped.system.Path word (source graph).initial next) : next.Known :=
  (source graph).run_known path

end Minerva.Process.Scoped.CoordinationGraph

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.encoded_prefixes_nodup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.encoded_prefixes_nodup

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.encoded_origins' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.encoded_origins

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.source_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.source_initial

/-- info: 'Minerva.Process.Scoped.CoordinationGraph.run_known' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.CoordinationGraph.run_known
