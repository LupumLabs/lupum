import Minerva.Verification.PeerRelativeSummary

/-! Rekeying a covered `DotMap<K, DotFun<V>>`. Disjoint children put a live
dot under just one key. A conflict between keys in two different frames
is possible even though both frames are individually well formed.
`DotMapRekeyChildren` checks this model against the generated child calls. -/

namespace Minerva.Verification.DotMapRekey

variable {D K V L W : Type}

/-- A dot is unseen, seen without a payload, or held by one child. -/
inductive Cell (K V : Type) where
  | unseen
  | removed
  | live (binding : K × V)
  deriving DecidableEq, Repr

abbrev Frame (D K V : Type) := D → Cell K V

def Cell.status : Cell K V → PeerRelativeSummary.DotState
  | .unseen => .unseen
  | .removed => .removed
  | .live _ => .present

/-- Both children read the global contexts. A dot offered under another
key is covered but absent in each of the two relevant child merges. -/
def Cell.merge [DecidableEq K] : Cell K V → Cell K V → Cell K V
  | .unseen, b => b
  | a, .unseen => a
  | .live x, .live y => if x.1 = y.1 then .live x else .removed
  | _, _ => .removed

def merge [DecidableEq K] (a b : Frame D K V) : Frame D K V :=
  fun d => (a d).merge (b d)

def project (f : D → K × V → L × W) (s : Frame D K V) : Frame D L W :=
  fun d => match s d with
    | .unseen => .unseen
    | .removed => .removed
    | .live x => .live (f d x)

/-- Keep both the global context and the live dots, allowing new keys and values. -/
def PreservesShape (p : Frame D K V → Frame D L W) : Prop :=
  ∀ s d, (p s d).status = (s d).status

def Compatible (a b : Frame D K V) : Prop :=
  ∀ d x y, a d = .live x → b d = .live y → x = y

/-- The only key comparisons that matter are between two offers of the same dot. -/
def SameKeyTests (f : D → K × V → L × W) (a b : Frame D K V) : Prop :=
  ∀ d x y, a d = .live x → b d = .live y → ((f d x).1 = (f d y).1 ↔ x.1 = y.1)

variable [DecidableEq K] [DecidableEq L]

/-- Exact on a given pair, including conflicting bindings. A key collision
can revive a dot, and splitting one key by payload can erase a surviving dot. -/
theorem pair_iff (f : D → K × V → L × W) (a b : Frame D K V) :
    project f (merge a b) = merge (project f a) (project f b) ↔ SameKeyTests f a b := by
  constructor
  · intro square d x y left right
    have atDot := congrFun square d
    by_cases source : x.1 = y.1 <;> by_cases target : (f d x).1 = (f d y).1 <;>
      simp [merge, project, left, right, Cell.merge, source, target] at atDot ⊢
  · intro tests
    funext d
    cases left : a d <;> cases right : b d <;>
      simp [merge, project, left, right, Cell.merge]
    next x y =>
      simp only [tests d x y left right]
      by_cases same : x.1 = y.1 <;> simp [same]

def Commutes (p : Frame D K V → Frame D L W) : Prop :=
  ∀ a b, p (merge a b) = merge (p a) (p b)

noncomputable def probe (d : D) (x : K × V) : Frame D K V := by
  classical
  exact fun e => if e = d then .live x else .unseen

omit [DecidableEq K] in
private theorem at_probe (d : D) (x : K × V) : probe d x d = .live x := by
  simp [probe]

/-- Only the order with the singleton as receiver is needed. Its value wins. -/
def LocalTests (p : Frame D K V → Frame D L W) : Prop :=
  ∀ s d x, s d = .live x → p (merge (probe d x) s) = merge (p (probe d x)) (p s)

private theorem probe_merge {s : Frame D K V} {d : D} {x : K × V} (held : s d = .live x) :
    merge (probe d x) s = s := by
  funext e
  by_cases same : e = d
  · subst e
    simp [merge, at_probe, held, Cell.merge]
  · simp [merge, probe, same, Cell.merge]

omit [DecidableEq K] [DecidableEq L] in
private theorem live_image {p : Frame D K V → Frame D L W} (shape : PreservesShape p)
    {s : Frame D K V} {d : D} {x : K × V} (held : s d = .live x) :
    ∃ y, p s d = .live y := by
  have status := shape s d
  rw [held] at status
  cases h : p s d <;> simp [h, Cell.status] at status ⊢

private theorem local_of_tests {p : Frame D K V → Frame D L W}
    (shape : PreservesShape p) (tests : LocalTests p) :
    ∃ f, p = project f := by
  choose f image using fun d x => live_image shape (at_probe d x)
  refine ⟨f, ?_⟩
  funext s d
  have status := shape s d
  cases held : s d with
  | unseen | removed =>
    cases h : p s d <;> simp [h, held, Cell.status, project] at status ⊢
  | live x =>
    obtain ⟨y, hy⟩ := live_image shape held
    have atDot := tests s d x held
    rw [probe_merge held] at atDot
    have equal := congrFun atDot d
    simp only [merge, image, hy, Cell.merge] at equal
    split at equal
    · simpa [project, held, hy] using equal
    · contradiction

/-- Restricting the square to immutable shared bindings allows arbitrary
many-to-one regrouping, even a route selected from the value. -/
theorem compatible_iff {p : Frame D K V → Frame D L W} (shape : PreservesShape p) :
    (∀ a b, Compatible a b → p (merge a b) = merge (p a) (p b)) ↔
      ∃ f, p = project f := by
  constructor
  · intro law
    apply local_of_tests shape
    intro s d x held
    apply law
    intro e y z fromProbe fromFrame
    by_cases same : e = d
    · subst e
      rw [at_probe] at fromProbe
      exact Cell.live.inj (fromProbe.symm.trans (held.symm.trans fromFrame))
    · simp [probe, same] at fromProbe
  · rintro ⟨f, rfl⟩ a b compatible
    apply (pair_iff f a b).mpr
    intro d x y left right
    rw [compatible d x y left right]
    simp

/-- The second family of tests compares singleton offers at the same dot.
Unlike the local tests, it includes conflicts. -/
def CollisionTests (p : Frame D K V → Frame D L W) : Prop :=
  ∀ d x y, p (merge (probe d x) (probe d y)) = merge (p (probe d x)) (p (probe d y))

private theorem key_law {f : D → K × V → L × W} (tests : CollisionTests (project f))
    (d : D) (x y : K × V) : (f d x).1 = (f d y).1 ↔ x.1 = y.1 :=
  (pair_iff f _ _).mp (tests d x y) d x y (at_probe d x) (at_probe d y)

/-- A failure always has a held-singleton witness or a pair of singletons. -/
theorem complete_tests {p : Frame D K V → Frame D L W} (shape : PreservesShape p) :
    Commutes p ↔ LocalTests p ∧ CollisionTests p := by
  constructor
  · exact fun law => ⟨fun _ _ _ _ => law _ _, fun _ _ _ => law _ _⟩
  · rintro ⟨locality, collisions⟩
    obtain ⟨f, rfl⟩ := local_of_tests shape locality
    exact fun a b => (pair_iff f a b).mpr (fun d x y _ _ => key_law collisions d x y)

/-- Over *all* covered frames, the new key is independent of the old value,
and injective per dot. Nothing forces the payload transformation to be injective. -/
theorem characterization [Nonempty V] {p : Frame D K V → Frame D L W}
    (shape : PreservesShape p) :
    Commutes p ↔ ∃ (route : D → K → L) (value : D → K → V → W),
      (∀ d, Function.Injective (route d)) ∧
        p = project (fun d x => (route d x.1, value d x.1 x.2)) := by
  constructor
  · intro law
    obtain ⟨locality, collisions⟩ := (complete_tests shape).mp law
    obtain ⟨f, rfl⟩ := local_of_tests shape locality
    obtain ⟨base⟩ := ‹Nonempty V›
    refine ⟨fun d k => (f d (k, base)).1, fun d k v => (f d (k, v)).2, ?_, ?_⟩
    · exact fun d k l => (key_law collisions d (k, base) (l, base)).mp
    · apply congrArg project
      funext d x
      exact Prod.ext ((key_law collisions d x (x.1, base)).mpr rfl) rfl
  · rintro ⟨route, value, injective, rfl⟩ a b
    apply (pair_iff _ _ _).mpr
    exact fun d _ _ _ _ => (injective d).eq_iff

end Minerva.Verification.DotMapRekey

/-- info: 'Minerva.Verification.DotMapRekey.pair_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.pair_iff

/-- info: 'Minerva.Verification.DotMapRekey.compatible_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.compatible_iff

/-- info: 'Minerva.Verification.DotMapRekey.complete_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.complete_tests

/-- info: 'Minerva.Verification.DotMapRekey.characterization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Verification.DotMapRekey.characterization
