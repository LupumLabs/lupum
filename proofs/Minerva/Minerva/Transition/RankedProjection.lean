import Minerva.Transition.InfiniteLifting

set_option autoImplicit false

/-!
# Ranked projection

A concrete system `D` has labels `Option A`. The label `none` marks an administrative
step; `some a` marks a matched step with label `a`. A projection `proj` maps each
concrete state to a state of `C`, which has labels `A` and no administrative steps.

`Projection` has four fields. An administrative step keeps the image. A matched step
projects to a `C` step with the same label. A terminal concrete state projects to a
terminal state. `C` is deterministic: one label and one successor per state.
`Ranked` adds a natural rank that each administrative step decreases.

Under `Ranked`:
* `finite_run_corresponds`: every finite `D` path projects to a `C` path with the
  matched word, and every `C` path from the image lifts to a `D` path (S1 to S3);
* `terminal_corresponds`: `D` reaches a terminal state iff `C` does from the image,
  with corresponding endpoints and words;
* `infinite_run_corresponds`: an infinite recorded `D` run projects to an infinite
  recorded `C` run, and conversely, with equal matched words at every matched index;
  `mustComplete_iff` follows;
* `diverges_iff`: for each Boolean `loud` predicate on `A`, an eventually quiet
  infinite run exists on one side iff it exists on the other (S4).

Reverse lifting is derived, not a field: rank descent reaches a state with no
administrative step; the terminal field excludes a stuck state; determinism of `C`
identifies the projected step with the given one. `D` needs no determinism.
Infinite runs reuse `InfiniteLifting.lift` with two fixed fragment selectors.

`Pins` shows two drops. Without the rank, an administrative loop diverges and its
image cannot move. Without determinism of `C`, a `C` branch has no lift.

Non-claims. This module has no machine, no erasure, no wrapper, no eta law and no
congruence. It is the S1 to S4 abstraction (report section 5.2 and 5.3) as
a lemma over the existing `LTS`. A later reference-machine slice must supply `proj`,
`rank` and the four fields; this module does not check them for any machine. Public
observations other than the matched word and a `loud` predicate are out of scope.
-/

namespace Minerva.Transition

open MinervaOrder.Spine

universe u v w x

namespace RankedProjection

open InfiniteRecording

/-! ## Matched words -/

section Words

variable {A : Type v}

/-- The matched word: administrative labels erase, matched labels stay. -/
def visible (word : List (Option A)) : List A := word.flatMap Option.toList

theorem visible_nil : visible ([] : List (Option A)) = [] := rfl

theorem visible_cons_none (word : List (Option A)) : visible (none :: word) = visible word := by
  simp [visible]

theorem visible_cons_some (a : A) (word : List (Option A)) :
    visible (some a :: word) = a :: visible word := by
  simp [visible]

theorem visible_append (earlier suffix : List (Option A)) :
    visible (earlier ++ suffix) = visible earlier ++ visible suffix := by
  simp [visible]

theorem flatMap_singleton_self (word : List A) : word.flatMap (fun a => [a]) = word := by
  induction word with
  | nil => rfl
  | cons a word ih => simp [ih]

/-- A loud predicate on concrete labels: administrative labels are quiet. -/
def loudAdmin (loud : A → Bool) (label : Option A) : Bool := label.any loud

theorem countP_visible (loud : A → Bool) (word : List (Option A)) :
    (visible word).countP loud = word.countP (loudAdmin loud) := by
  induction word with
  | nil => rfl
  | cons label word ih =>
      cases label with
      | none =>
          rw [visible_cons_none, ih, List.countP_cons]
          simp [loudAdmin]
      | some a =>
          rw [visible_cons_some, List.countP_cons, List.countP_cons, ih]
          simp [loudAdmin]

end Words

/-! ## Premises -/

/-- The unranked premises. Label `none` marks an administrative step of `D`. -/
structure Projection {S : Type u} {T : Type w} {A : Type v}
    (D : LTS S (Option A)) (C : LTS T A) (proj : S → T) : Prop where
  admin_proj : ∀ {d d' : S}, D.step d none d' → proj d' = proj d
  semantic : ∀ {d d' : S} {a : A}, D.step d (some a) d' → C.step (proj d) a (proj d')
  terminal : ∀ {d : S}, D.Terminal d → C.Terminal (proj d)
  deterministic : ∀ {c c₁ c₂ : T} {a b : A}, C.step c a c₁ → C.step c b c₂ → a = b ∧ c₁ = c₂

/-- The premises with a rank that each administrative step decreases. -/
structure Ranked {S : Type u} {T : Type w} {A : Type v}
    (D : LTS S (Option A)) (C : LTS T A) (proj : S → T) (rank : S → Nat) : Prop
    extends Projection D C proj where
  admin_rank : ∀ {d d' : S}, D.step d none d' → rank d' < rank d

variable {S : Type u} {T : Type w} {A : Type v}
  {D : LTS S (Option A)} {C : LTS T A} {proj : S → T} {rank : S → Nat}

/-! ## Local projection and reverse lifting (S1, S2) -/

/-- Rank descent reaches a state with no administrative step and the same image. -/
theorem admin_normal (H : Ranked D C proj rank) (d : S) :
    ∃ edges : RecordedEdges S (Option A), RecordedEdges.Valid D d edges ∧
      visible (RecordedEdges.word edges) = [] ∧
      proj (RecordedEdges.finish d edges) = proj d ∧
      ∀ e, ¬ D.step (RecordedEdges.finish d edges) none e := by
  induction d using (measure rank).wf.induction with
  | h d ih =>
      by_cases blocked : ∀ e, ¬ D.step d none e
      · exact ⟨[], True.intro, rfl, rfl, blocked⟩
      · simp only [not_forall, not_not] at blocked
        obtain ⟨e, step⟩ := blocked
        obtain ⟨edges, valid, word, same, normal⟩ := ih e (H.admin_rank step)
        refine ⟨(none, e) :: edges, ⟨step, valid⟩, ?_, same.trans (H.admin_proj step), normal⟩
        change visible (none :: RecordedEdges.word edges) = []
        rw [visible_cons_none, word]

/-- S2, step part: a `C` step from the image lifts to administrative steps and one
matched step with the same label. -/
theorem step_lifts (H : Ranked D C proj rank) {d : S} {a : A} {c' : T}
    (step : C.step (proj d) a c') :
    ∃ edges : RecordedEdges S (Option A), RecordedEdges.Valid D d edges ∧
      visible (RecordedEdges.word edges) = [a] ∧ proj (RecordedEdges.finish d edges) = c' := by
  obtain ⟨edges, valid, word, same, normal⟩ := admin_normal H d
  by_cases terminal : D.Terminal (RecordedEdges.finish d edges)
  · have image := H.terminal terminal
    rw [same] at image
    exact absurd step (image a c')
  · simp only [LTS.Terminal, not_forall, not_not] at terminal
    obtain ⟨label, e', move⟩ := terminal
    cases label with
    | none => exact absurd move (normal e')
    | some b =>
        have projected := H.semantic move
        rw [same] at projected
        obtain ⟨rfl, rfl⟩ := H.deterministic step projected
        refine ⟨edges ++ [(some a, e')],
          RecordedEdges.valid_append valid ⟨move, True.intro⟩, ?_, ?_⟩
        · rw [RecordedEdges.word_append, visible_append, word]
          rfl
        · rw [RecordedEdges.finish_append]
          rfl

/-- S2, terminal part: a terminal image lifts to administrative steps and a terminal
concrete state. -/
theorem terminal_lifts (H : Ranked D C proj rank) {d : S} (terminal : C.Terminal (proj d)) :
    ∃ edges : RecordedEdges S (Option A), RecordedEdges.Valid D d edges ∧
      visible (RecordedEdges.word edges) = [] ∧
      proj (RecordedEdges.finish d edges) = proj d ∧
      D.Terminal (RecordedEdges.finish d edges) := by
  obtain ⟨edges, valid, word, same, normal⟩ := admin_normal H d
  refine ⟨edges, valid, word, same, ?_⟩
  intro label e' move
  cases label with
  | none => exact normal e' move
  | some b =>
      have projected := H.semantic move
      rw [same] at projected
      exact terminal b _ projected

/-! ## Finite runs (S3) -/

/-- S1 along a path: a concrete path projects with its matched word. -/
theorem path_projects (H : Projection D C proj) {word : List (Option A)} {d e : S}
    (path : D.Path word d e) : C.Path (visible word) (proj d) (proj e) := by
  induction path with
  | nil => exact LTS.Path.nil _
  | @cons label p q r word step rest ih =>
      cases label with
      | none =>
          rw [visible_cons_none, ← H.admin_proj step]
          exact ih
      | some a =>
          rw [visible_cons_some]
          exact LTS.Path.cons (H.semantic step) ih

theorem path_lifts_aux (H : Ranked D C proj rank) {word : List A} {c₀ c : T}
    (path : C.Path word c₀ c) :
    ∀ d, proj d = c₀ → ∃ (concrete : List (Option A)) (e : S),
      D.Path concrete d e ∧ visible concrete = word ∧ proj e = c := by
  induction path with
  | nil p => exact fun d image => ⟨[], d, LTS.Path.nil d, rfl, image⟩
  | @cons a p q r word step rest ih =>
      intro d image
      subst image
      obtain ⟨edges, valid, edgesWord, reached⟩ := step_lifts H step
      obtain ⟨concrete, e, tail, tailWord, tailEnd⟩ := ih _ reached
      refine ⟨RecordedEdges.word edges ++ concrete, e, (RecordedEdges.path valid).append tail,
        ?_, tailEnd⟩
      rw [visible_append, edgesWord, tailWord]
      rfl

/-- S2 iterated: a `C` path from the image lifts with the same word. -/
theorem path_lifts (H : Ranked D C proj rank) {word : List A} {d : S} {c : T}
    (path : C.Path word (proj d) c) :
    ∃ (concrete : List (Option A)) (e : S),
      D.Path concrete d e ∧ visible concrete = word ∧ proj e = c :=
  path_lifts_aux H path d rfl

/-- S3: finite runs correspond in both directions with the same matched word. -/
theorem finite_run_corresponds (H : Ranked D C proj rank) (d : S) :
    (∀ {word : List (Option A)} {e : S}, D.Path word d e →
      C.Path (visible word) (proj d) (proj e)) ∧
    (∀ {word : List A} {c : T}, C.Path word (proj d) c →
      ∃ (concrete : List (Option A)) (e : S),
        D.Path concrete d e ∧ visible concrete = word ∧ proj e = c) :=
  ⟨fun path => path_projects H.toProjection path, fun path => path_lifts H path⟩

/-- A terminating concrete path projects to a terminating `C` path. -/
theorem terminates_projects (H : Projection D C proj) {word : List (Option A)} {d e : S}
    (path : D.Path word d e) (terminal : D.Terminal e) :
    C.Path (visible word) (proj d) (proj e) ∧ C.Terminal (proj e) :=
  ⟨path_projects H path, H.terminal terminal⟩

/-- A terminating `C` path from the image lifts to a terminating concrete path. -/
theorem terminates_lifts (H : Ranked D C proj rank) {word : List A} {d : S} {c : T}
    (path : C.Path word (proj d) c) (terminal : C.Terminal c) :
    ∃ (concrete : List (Option A)) (e : S),
      D.Path concrete d e ∧ visible concrete = word ∧ proj e = c ∧ D.Terminal e := by
  obtain ⟨concrete, e, lifted, liftedWord, image⟩ := path_lifts H path
  rw [← image] at terminal
  obtain ⟨edges, valid, edgesWord, same, final⟩ := terminal_lifts H terminal
  refine ⟨concrete ++ RecordedEdges.word edges, RecordedEdges.finish e edges,
    lifted.append (RecordedEdges.path valid), ?_, same.trans image, final⟩
  rw [visible_append, edgesWord, liftedWord, List.append_nil]

/-- Terminal correspondence: `D` terminates from `d` iff `C` terminates from `proj d`. -/
theorem terminal_corresponds (H : Ranked D C proj rank) (d : S) :
    (∃ (word : List (Option A)) (e : S), D.Path word d e ∧ D.Terminal e) ↔
      ∃ (word : List A) (c : T), C.Path word (proj d) c ∧ C.Terminal c := by
  constructor
  · rintro ⟨word, e, path, terminal⟩
    exact ⟨visible word, proj e, terminates_projects H.toProjection path terminal⟩
  · rintro ⟨word, c, path, terminal⟩
    obtain ⟨concrete, e, lifted, -, -, final⟩ := terminates_lifts H path terminal
    exact ⟨concrete, e, lifted, final⟩

/-! ## Recorded labels -/

section Labels

variable {X : Type u} {L : Type v} {system : LTS X L} {start : X}
  {run : system.InfiniteRun start}

/-- The first `n` supplied labels. -/
def labels (recording : Recording run) (n : Nat) : List L :=
  (List.range n).map recording.label

theorem labels_succ (recording : Recording run) (n : Nat) :
    labels recording (n + 1) = labels recording n ++ [recording.label n] := by
  simp [labels, List.range_succ]

theorem prefix_word (recording : Recording run) (n : Nat) :
    (recording.prefix n).word = labels recording n := by
  rw [← RecordedEdges.ofExecution_word]
  change RecordedEdges.word (recording.edges n) = _
  induction n with
  | zero => rw [Recording.edges_zero]; rfl
  | succ n ih =>
      rw [Recording.edges_succ, RecordedEdges.word_append, ih, labels_succ]
      rfl

/-- Labels chosen from `Move` for a run given without a recording. -/
noncomputable def recordingOf (run : system.InfiniteRun start) : Recording run where
  label n := Classical.choose (run.next n)
  step n := Classical.choose_spec (run.next n)

theorem countP_labels_succ (recording : Recording run) (loud : L → Bool) (n : Nat) :
    (labels recording (n + 1)).countP loud =
      (labels recording n).countP loud + if loud (recording.label n) then 1 else 0 := by
  rw [labels_succ, List.countP_append]
  simp

theorem countP_labels_mono (recording : Recording run) (loud : L → Bool) :
    Monotone fun n => (labels recording n).countP loud := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [countP_labels_succ]
  exact Nat.le_add_right _ _

/-- Eventual quiet is a uniform bound on loud labels in every prefix. -/
theorem eventually_quiet_iff (recording : Recording run) (loud : L → Bool) :
    (∃ after, ∀ n, after ≤ n → loud (recording.label n) = false) ↔
      ∃ bound, ∀ n, (labels recording n).countP loud ≤ bound := by
  constructor
  · rintro ⟨after, quiet⟩
    refine ⟨after, fun n => ?_⟩
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih =>
        by_cases early : n < after
        · calc (labels recording (n + 1)).countP loud
              ≤ (labels recording (n + 1)).length := List.countP_le_length
            _ = n + 1 := by simp [labels]
            _ ≤ after := early
        · rw [countP_labels_succ, quiet n (Nat.le_of_not_lt early)]
          simpa using ih
  · rintro ⟨bound, bounded⟩
    by_contra never
    simp only [not_exists, not_forall, Bool.not_eq_false] at never
    have grows : ∀ k, ∃ n, k ≤ (labels recording n).countP loud := by
      intro k
      induction k with
      | zero => exact ⟨0, Nat.zero_le _⟩
      | succ k ih =>
          obtain ⟨n, enough⟩ := ih
          obtain ⟨m, later, isLoud⟩ := never n
          refine ⟨m + 1, ?_⟩
          rw [countP_labels_succ, isLoud]
          have mono : (labels recording n).countP loud ≤ (labels recording m).countP loud :=
            countP_labels_mono recording loud later
          simp only [if_true]
          omega
    obtain ⟨n, enough⟩ := grows (bound + 1)
    have := bounded n
    omega

end Labels

/-! ## Infinite runs (S4) -/

/-- An infinite recorded run whose labels are eventually not loud. -/
def Diverges {X : Type u} {L : Type v} (system : LTS X L) (loud : L → Bool) (start : X) :
    Prop :=
  ∃ (run : system.InfiniteRun start) (recording : Recording run) (after : Nat),
    ∀ n, after ≤ n → loud (recording.label n) = false

/-- Administrative edges reply nothing; a matched edge replies its label and image. -/
def projectSelector (proj : S → T) : FragmentSelector S (Option A) T A Unit where
  reply _ _ _ label last := ⟨label.toList.map fun a => (a, proj last), ()⟩

theorem projectSelector_lawful (H : Projection D C proj) :
    (projectSelector (A := A) proj).Lawful D C (fun d c _ => proj d = c)
      Option.toList (fun a => [a]) where
  realizes := by
    intro first last c memory label related step
    subst related
    cases label with
    | none => exact True.intro
    | some a => exact ⟨H.semantic step, True.intro⟩
  correct := ⟨by
    intro first last c memory related label step
    subst related
    cases label with
    | none => exact ⟨LTS.Path.nil _, H.admin_proj step, rfl⟩
    | some a => exact ⟨LTS.Path.cons (H.semantic step) (LTS.Path.nil _), rfl, rfl⟩⟩

/-- The rank bounds administrative runs: every suffix has a matched edge. -/
theorem infinitely_matched (H : Ranked D C proj rank) {d : S} {run : D.InfiniteRun d}
    (recording : Recording run) (n : Nat) :
    ∃ m, n ≤ m ∧ ∃ a, recording.label m = some a := by
  by_contra never
  simp only [not_exists, not_and] at never
  have descent : ∀ k, rank (run.state (n + k)) + k ≤ rank (run.state n) := by
    intro k
    induction k with
    | zero => exact Nat.le_refl _
    | succ k ih =>
        have step := recording.step (n + k)
        cases label : recording.label (n + k) with
        | some a => exact absurd label (never (n + k) (Nat.le_add_right n k) a)
        | none =>
            rw [label] at step
            have smaller := H.admin_rank step
            show rank (run.state (n + k + 1)) + (k + 1) ≤ rank (run.state n)
            omega
  have := descent (rank (run.state n) + 1)
  omega

theorem project_length_succ {d : S} {run : D.InfiniteRun d} (recording : Recording run)
    (n : Nat) :
    (recording.selected (projectSelector proj) (proj d) () (n + 1)).edges.length =
      (recording.selected (projectSelector proj) (proj d) () n).edges.length +
        (recording.label n).toList.length := by
  rw [Recording.selected_edges_succ, List.length_append]
  simp [projectSelector]

theorem project_productive (H : Ranked D C proj rank) {d : S} {run : D.InfiniteRun d}
    (recording : Recording run) :
    InfiniteLifting.Productive recording (projectSelector proj) (proj d) () := by
  intro k
  induction k with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ k ih =>
      obtain ⟨n, enough⟩ := ih
      obtain ⟨m, later, a, matched⟩ := infinitely_matched H recording n
      refine ⟨m + 1, ?_⟩
      rw [project_length_succ, matched]
      have := InfiniteLifting.selected_edges_length_mono recording (projectSelector proj)
        (proj d) () n m later
      simp only [Option.toList_some, List.length_singleton]
      omega

/-- S4 forward: an infinite concrete run projects to an infinite `C` run. The index of
each concrete prefix is its count of matched edges. -/
theorem infinite_projects (H : Ranked D C proj rank) {d : S} {run : D.InfiniteRun d}
    (recording : Recording run) :
    ∃ (run' : C.InfiniteRun (proj d)) (recording' : Recording run') (index : Nat → Nat),
      Monotone index ∧ (∀ k, ∃ n, k ≤ index n) ∧
      ∀ n, proj (run.state n) = run'.state (index n) ∧
        visible (labels recording n) = labels recording' (index n) := by
  have productive := project_productive H recording
  have lawful := projectSelector_lawful H.toProjection
  have reached : (fun (d : S) (c : T) (_ : Unit) => proj d = c) d (proj d) () := rfl
  refine ⟨InfiniteLifting.lift recording (projectSelector proj) (proj d) () productive lawful
      reached,
    InfiniteLifting.outputRecording recording (projectSelector proj) (proj d) () productive lawful
      reached,
    fun n => (recording.selected (projectSelector proj) (proj d) () n).edges.length,
    fun n m order => InfiniteLifting.selected_edges_length_mono recording
      (projectSelector proj) (proj d) () n m order,
    productive, fun n => ?_⟩
  obtain ⟨image, word⟩ := InfiniteLifting.prefix_correspondence recording (projectSelector proj)
    (proj d) () productive lawful reached n
  refine ⟨image, ?_⟩
  rw [prefix_word, prefix_word, flatMap_singleton_self] at word
  exact word

/-- One `C` edge replies its chosen lift from the current concrete state. -/
noncomputable def liftSelector (H : Ranked D C proj rank) : FragmentSelector T A S (Option A) Unit
    where
  reply _ state _ label last :=
    ⟨@dite _ (C.step (proj state) label last) (Classical.propDecidable _)
      (fun step => Classical.choose (step_lifts H step)) (fun _ => []), ()⟩

theorem liftSelector_reply (H : Ranked D C proj rank) {e : S} {a : A} {c c' : T}
    (step : C.step (proj e) a c') :
    ((liftSelector H).reply c e () a c').edges = Classical.choose (step_lifts H step) := by
  change @dite _ _ (Classical.propDecidable _) _ _ = _
  rw [dif_pos step]

theorem liftSelector_lawful (H : Ranked D C proj rank) :
    (liftSelector H).Lawful C D (fun c e _ => proj e = c) (fun a => [a]) Option.toList where
  realizes := by
    intro first last e memory a related step
    subst related
    cases memory
    rw [liftSelector_reply H step]
    exact (Classical.choose_spec (step_lifts H step)).1
  correct := ⟨by
    intro first last e memory related a step
    subst related
    cases memory
    have spec := Classical.choose_spec (step_lifts H step)
    change D.Path (RecordedEdges.word ((liftSelector H).reply _ e () a last).edges) e
        (RecordedEdges.finish e ((liftSelector H).reply _ e () a last).edges) ∧
      proj (RecordedEdges.finish e ((liftSelector H).reply _ e () a last).edges) = last ∧
      [a] = (RecordedEdges.word ((liftSelector H).reply _ e () a last).edges).flatMap
        Option.toList
    rw [liftSelector_reply H step]
    exact ⟨RecordedEdges.path spec.1, spec.2.2, spec.2.1.symm⟩⟩

theorem lift_length_succ (H : Ranked D C proj rank) {d : S} {run' : C.InfiniteRun (proj d)}
    (recording' : Recording run') (n : Nat) :
    (recording'.selected (liftSelector H) d () n).edges.length <
      (recording'.selected (liftSelector H) d () (n + 1)).edges.length := by
  have related := (recording'.selected_lawful
    (related := fun (c : T) (e : S) (_ : Unit) => proj e = c) (liftSelector_lawful H)
    (state := d) (memory := ()) rfl n).2.1
  rw [Recording.selected_edges_succ, List.length_append]
  have step := recording'.step n
  rw [← related] at step
  rw [liftSelector_reply H step]
  have word := (Classical.choose_spec (step_lifts H step)).2.1
  cases edges : Classical.choose (step_lifts H step) with
  | nil => rw [edges] at word; exact absurd word (by simp [RecordedEdges.word, visible])
  | cons edge rest => simp

/-- S4 backward: an infinite `C` run from the image lifts to an infinite concrete run.
Each lifted segment is finite and nonempty. -/
theorem infinite_lifts (H : Ranked D C proj rank) {d : S} {run' : C.InfiniteRun (proj d)}
    (recording' : Recording run') :
    ∃ (run : D.InfiniteRun d) (recording : Recording run) (index : Nat → Nat),
      StrictMono index ∧
      ∀ m, proj (run.state (index m)) = run'.state m ∧
        visible (labels recording (index m)) = labels recording' m := by
  have strict : StrictMono fun n => (recording'.selected (liftSelector H) d () n).edges.length :=
    strictMono_nat_of_lt_succ (lift_length_succ H recording')
  have productive : InfiniteLifting.Productive recording' (liftSelector H) d () :=
    fun k => ⟨k, strict.id_le k⟩
  have lawful := liftSelector_lawful H
  have reached : (fun (c : T) (e : S) (_ : Unit) => proj e = c) (proj d) d () := rfl
  refine ⟨InfiniteLifting.lift recording' (liftSelector H) d () productive lawful reached,
    InfiniteLifting.outputRecording recording' (liftSelector H) d () productive lawful reached,
    fun n => (recording'.selected (liftSelector H) d () n).edges.length, strict, fun m => ?_⟩
  obtain ⟨image, word⟩ := InfiniteLifting.prefix_correspondence recording' (liftSelector H)
    d () productive lawful reached m
  refine ⟨image, ?_⟩
  rw [prefix_word, prefix_word, flatMap_singleton_self] at word
  exact word.symm

/-- S4: infinite runs correspond in both directions with equal matched words. -/
theorem infinite_run_corresponds (H : Ranked D C proj rank) (d : S) :
    (∀ {run : D.InfiniteRun d} (recording : Recording run),
      ∃ (run' : C.InfiniteRun (proj d)) (recording' : Recording run') (index : Nat → Nat),
        Monotone index ∧ (∀ k, ∃ n, k ≤ index n) ∧
        ∀ n, proj (run.state n) = run'.state (index n) ∧
          visible (labels recording n) = labels recording' (index n)) ∧
    (∀ {run' : C.InfiniteRun (proj d)} (recording' : Recording run'),
      ∃ (run : D.InfiniteRun d) (recording : Recording run) (index : Nat → Nat),
        StrictMono index ∧
        ∀ m, proj (run.state (index m)) = run'.state m ∧
          visible (labels recording (index m)) = labels recording' m) :=
  ⟨fun recording => infinite_projects H recording, fun recording' => infinite_lifts H recording'⟩

/-- Every maximal run of `D` from `d` is finite iff every one of `C` from `proj d` is. -/
theorem mustComplete_iff (H : Ranked D C proj rank) (d : S) :
    D.MustComplete d ↔ C.MustComplete (proj d) := by
  rw [LTS.mustComplete_iff_no_infinite, LTS.mustComplete_iff_no_infinite, not_iff_not]
  constructor
  · rintro ⟨run⟩
    obtain ⟨run', -⟩ := infinite_projects H (recordingOf run)
    exact ⟨run'⟩
  · rintro ⟨run'⟩
    obtain ⟨run, -⟩ := infinite_lifts H (recordingOf run')
    exact ⟨run⟩

/-- S4, divergence: an eventually quiet run exists on one side iff on the other. -/
theorem diverges_iff (H : Ranked D C proj rank) (loud : A → Bool) (d : S) :
    Diverges D (loudAdmin loud) d ↔ Diverges C loud (proj d) := by
  constructor
  · rintro ⟨run, recording, quiet⟩
    obtain ⟨bound, bounded⟩ := (eventually_quiet_iff recording (loudAdmin loud)).1 quiet
    obtain ⟨run', recording', index, -, unbounded, corresponds⟩ := infinite_projects H recording
    refine ⟨run', recording', (eventually_quiet_iff recording' loud).2 ⟨bound, fun m => ?_⟩⟩
    obtain ⟨n, enough⟩ := unbounded m
    calc (labels recording' m).countP loud
        ≤ (labels recording' (index n)).countP loud := countP_labels_mono recording' loud enough
      _ = (labels recording n).countP (loudAdmin loud) := by
          rw [← (corresponds n).2, countP_visible]
      _ ≤ bound := bounded n
  · rintro ⟨run', recording', quiet⟩
    obtain ⟨bound, bounded⟩ := (eventually_quiet_iff recording' loud).1 quiet
    obtain ⟨run, recording, index, strict, corresponds⟩ := infinite_lifts H recording'
    refine ⟨run, recording, (eventually_quiet_iff recording (loudAdmin loud)).2
      ⟨bound, fun n => ?_⟩⟩
    calc (labels recording n).countP (loudAdmin loud)
        ≤ (labels recording (index n)).countP (loudAdmin loud) :=
          countP_labels_mono recording _ (strict.id_le n)
      _ = (labels recording' n).countP loud := by
          rw [← countP_visible, (corresponds n).2]
      _ ≤ bound := bounded n

/-! ## Pins -/

namespace Pins

/-- Two states and one administrative loop. -/
def loop : LTS Bool (Option Unit) where
  step b label b' := label = none ∧ b' = !b

/-- One state and no step. -/
def still : LTS Unit Unit where
  step _ _ _ := False

theorem loop_projection : Projection loop still (fun _ => ()) where
  admin_proj _ := rfl
  semantic step := nomatch step.1
  terminal _ := fun _ _ step => step
  deterministic step := step.elim

/-- No rank decreases along both loop edges. -/
theorem loop_unranked (rank : Bool → Nat) : ¬ Ranked loop still (fun _ => ()) rank := by
  intro H
  have forth := H.admin_rank (d := false) (d' := true) ⟨rfl, rfl⟩
  have back := H.admin_rank (d := true) (d' := false) ⟨rfl, rfl⟩
  omega

/-- The alternating state stream. -/
def alternate : Nat → Bool
  | 0 => false
  | n + 1 => !alternate n

/-- The loop as an infinite run from `false`. -/
def loopRun : loop.InfiniteRun false where
  state := alternate
  start := rfl
  next _ := ⟨none, rfl, rfl⟩

/-- Every loop label is administrative. -/
def loopRecording : Recording loopRun where
  label _ := none
  step _ := ⟨rfl, rfl⟩

theorem loop_diverges : Diverges loop (loudAdmin fun _ => true) false :=
  ⟨loopRun, loopRecording, 0, fun _ _ => rfl⟩

theorem still_converges (loud : Unit → Bool) : ¬ Diverges still loud () :=
  fun ⟨_, recording, _⟩ => recording.step 0

/-- Pin: with the rank dropped, the other premises hold, `D` diverges, `C` does not. -/
theorem rank_needed :
    Projection loop still (fun _ => ()) ∧
      (∀ rank, ¬ Ranked loop still (fun _ => ()) rank) ∧
      Diverges loop (loudAdmin fun _ => true) false ∧
      ¬ Diverges still (fun _ => true) () :=
  ⟨loop_projection, loop_unranked, loop_diverges, still_converges _⟩

/-- One matched step from `false` to `true`. -/
def single : LTS Bool (Option Bool) where
  step b label b' := b = false ∧ label = some false ∧ b' = true

/-- A branch from `0` to `1` under `false` and to `2` under `true`. -/
def fork : LTS (Fin 3) Bool where
  step c a c' := c = 0 ∧ ((a = false ∧ c' = 1) ∨ (a = true ∧ c' = 2))

/-- `false` projects to `0`, `true` to `1`. -/
def forkProj (b : Bool) : Fin 3 := if b then 1 else 0

/-- Pin: all premises except determinism of `C` hold, and a `C` path has no lift. `single`
has no administrative step, so the administrative fields hold for every rank. -/
theorem determinism_needed :
    (∀ {d d' : Bool}, ¬ single.step d none d') ∧
      (∀ {d d' : Bool} {a : Bool}, single.step d (some a) d' →
        fork.step (forkProj d) a (forkProj d')) ∧
      (∀ {d : Bool}, single.Terminal d → fork.Terminal (forkProj d)) ∧
      fork.Path [true] (forkProj false) 2 ∧
      ¬ ∃ (concrete : List (Option Bool)) (e : Bool),
        single.Path concrete false e ∧ visible concrete = [true] := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro d d' step
    exact absurd step.2.1 (by simp)
  · rintro d d' a ⟨rfl, label, rfl⟩
    cases label
    exact ⟨rfl, Or.inl ⟨rfl, rfl⟩⟩
  · intro d terminal
    cases d with
    | false => exact absurd ⟨rfl, rfl, rfl⟩ (terminal (some false) true)
    | true => exact fun _ _ step => absurd step.1 (by simp [forkProj])
  · exact LTS.Path.cons ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩ (LTS.Path.nil _)
  · rintro ⟨concrete, e, path, word⟩
    cases path with
    | nil => exact absurd word (by simp [visible])
    | cons step rest =>
        obtain ⟨-, rfl, rfl⟩ := step
        cases rest with
        | nil => exact absurd word (by simp [visible])
        | cons step' _ => exact absurd step'.1 (by simp)

end Pins

end RankedProjection

end Minerva.Transition

/-! ## Axiom guards -/

/-- info: 'Minerva.Transition.RankedProjection.visible' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.visible

/-- info: 'Minerva.Transition.RankedProjection.visible_nil' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.visible_nil

/-- info: 'Minerva.Transition.RankedProjection.visible_cons_none' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.visible_cons_none

/-- info: 'Minerva.Transition.RankedProjection.visible_cons_some' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.visible_cons_some

/-- info: 'Minerva.Transition.RankedProjection.visible_append' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.visible_append

/-- info: 'Minerva.Transition.RankedProjection.flatMap_singleton_self' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.flatMap_singleton_self

/-- info: 'Minerva.Transition.RankedProjection.loudAdmin' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.loudAdmin

/-- info: 'Minerva.Transition.RankedProjection.countP_visible' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.countP_visible

/-- info: 'Minerva.Transition.RankedProjection.Projection' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.Projection

/-- info: 'Minerva.Transition.RankedProjection.Ranked' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.Ranked

/-- info: 'Minerva.Transition.RankedProjection.admin_normal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.admin_normal

/-- info: 'Minerva.Transition.RankedProjection.step_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.step_lifts

/-- info: 'Minerva.Transition.RankedProjection.terminal_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.terminal_lifts

/-- info: 'Minerva.Transition.RankedProjection.path_projects' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.path_projects

/-- info: 'Minerva.Transition.RankedProjection.path_lifts_aux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.path_lifts_aux

/-- info: 'Minerva.Transition.RankedProjection.path_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.path_lifts

/-- info: 'Minerva.Transition.RankedProjection.finite_run_corresponds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.finite_run_corresponds

/-- info: 'Minerva.Transition.RankedProjection.terminates_projects' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.terminates_projects

/-- info: 'Minerva.Transition.RankedProjection.terminates_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.terminates_lifts

/-- info: 'Minerva.Transition.RankedProjection.terminal_corresponds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.terminal_corresponds

/-- info: 'Minerva.Transition.RankedProjection.labels' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.labels

/-- info: 'Minerva.Transition.RankedProjection.labels_succ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.labels_succ

/-- info: 'Minerva.Transition.RankedProjection.prefix_word' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.prefix_word

/-- info: 'Minerva.Transition.RankedProjection.recordingOf' depends on axioms: [Classical.choice] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.recordingOf

/-- info: 'Minerva.Transition.RankedProjection.countP_labels_succ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.countP_labels_succ

/-- info: 'Minerva.Transition.RankedProjection.countP_labels_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.countP_labels_mono

/-- info: 'Minerva.Transition.RankedProjection.eventually_quiet_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.eventually_quiet_iff

/-- info: 'Minerva.Transition.RankedProjection.Diverges' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.Diverges

/-- info: 'Minerva.Transition.RankedProjection.projectSelector' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.projectSelector

/-- info: 'Minerva.Transition.RankedProjection.projectSelector_lawful' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.projectSelector_lawful

/-- info: 'Minerva.Transition.RankedProjection.infinitely_matched' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.infinitely_matched

/-- info: 'Minerva.Transition.RankedProjection.project_length_succ' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.project_length_succ

/-- info: 'Minerva.Transition.RankedProjection.project_productive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.project_productive

/-- info: 'Minerva.Transition.RankedProjection.infinite_projects' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.infinite_projects

/-- info: 'Minerva.Transition.RankedProjection.liftSelector' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.liftSelector

/-- info: 'Minerva.Transition.RankedProjection.liftSelector_reply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.liftSelector_reply

/-- info: 'Minerva.Transition.RankedProjection.liftSelector_lawful' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.liftSelector_lawful

/-- info: 'Minerva.Transition.RankedProjection.lift_length_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.lift_length_succ

/-- info: 'Minerva.Transition.RankedProjection.infinite_lifts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.infinite_lifts

/-- info: 'Minerva.Transition.RankedProjection.infinite_run_corresponds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.infinite_run_corresponds

/-- info: 'Minerva.Transition.RankedProjection.mustComplete_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.mustComplete_iff

/-- info: 'Minerva.Transition.RankedProjection.diverges_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.diverges_iff

/-- info: 'Minerva.Transition.RankedProjection.Pins.loop' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.Pins.loop

/-- info: 'Minerva.Transition.RankedProjection.Pins.still' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.Pins.still

/-- info: 'Minerva.Transition.RankedProjection.Pins.loop_projection' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.Pins.loop_projection

/-- info: 'Minerva.Transition.RankedProjection.Pins.loop_unranked' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.Pins.loop_unranked

/-- info: 'Minerva.Transition.RankedProjection.Pins.alternate' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.Pins.alternate

/-- info: 'Minerva.Transition.RankedProjection.Pins.loopRun' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.Pins.loopRun

/-- info: 'Minerva.Transition.RankedProjection.Pins.loopRecording' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.Pins.loopRecording

/-- info: 'Minerva.Transition.RankedProjection.Pins.loop_diverges' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.Pins.loop_diverges

/-- info: 'Minerva.Transition.RankedProjection.Pins.still_converges' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.Pins.still_converges

/-- info: 'Minerva.Transition.RankedProjection.Pins.rank_needed' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.Pins.rank_needed

/-- info: 'Minerva.Transition.RankedProjection.Pins.single' does not depend on any axioms -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.Pins.single

/-- info: 'Minerva.Transition.RankedProjection.Pins.fork' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.Pins.fork

/-- info: 'Minerva.Transition.RankedProjection.Pins.forkProj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.Pins.forkProj

/-- info: 'Minerva.Transition.RankedProjection.Pins.determinism_needed' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Minerva.Transition.RankedProjection.Pins.determinism_needed
