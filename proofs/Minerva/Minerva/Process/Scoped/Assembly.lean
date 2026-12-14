import Minerva.Process.Scoped.Zipper

/-!
# Closed source assembly at a declared public interface

A component and peer resolve the same finite public binder indices. Closing the
interface allocates every declared public origin once, including unused names.
Admission checks joint prefix and complete private-origin uniqueness, including
dormant restrictions, and separates private origins from the public interface.
The resulting source uses the existing raw semantics and exact zipper paths.
-/

namespace Minerva.Process.Scoped.Assembly

/-- The declared public binder inventory, in increasing index order. -/
def publicOrigins : {k : ℕ} → Environment k → Multiset Origin
  | 0, _ => 0
  | k + 1, pub => pub 0 ::ₘ publicOrigins (fun i : Fin k => pub i.succ)

/-- Close all declared public binders. Public index zero is innermost. -/
def closePublic : {k : ℕ} → Environment k → Process k → Process 0
  | 0, _, body => body
  | k + 1, pub, body =>
      closePublic (fun i : Fin k => pub i.succ) (.restrict (pub 0) body)

/-- Expose each side with one shared public allocation history. -/
def initialCut {k : ℕ} (pub : Environment k) (component peer : Process k) : Zipper.Cut :=
  let left := expose component pub
  let right := expose peer pub
  ⟨left.active, right.active, publicOrigins pub + left.allocated + right.allocated⟩

/-- Exactly the source uniqueness obligations for a shared declared interface. -/
structure Valid {k : ℕ} (pub : Environment k) (component peer : Process k) : Prop where
  public_injective : Function.Injective pub
  prefixes_unique : (component.prefixes + peer.prefixes).Nodup
  origins_unique : (component.origins + peer.origins).Nodup
  public_private : Disjoint (publicOrigins pub) (component.origins + peer.origins)

theorem mem_publicOrigins {k : ℕ} (pub : Environment k) (origin : Origin) :
    origin ∈ publicOrigins pub ↔ ∃ i, pub i = origin := by
  induction k with
  | zero => simp [publicOrigins]
  | succ k ih =>
      rw [publicOrigins, Multiset.mem_cons, ih, Fin.exists_fin_succ]
      exact or_congr eq_comm Iff.rfl

theorem publicOrigins_card {k : ℕ} (pub : Environment k) :
    (publicOrigins pub).card = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [publicOrigins, ih]

theorem publicOrigins_nodup_iff {k : ℕ} (pub : Environment k) :
    (publicOrigins pub).Nodup ↔ Function.Injective pub := by
  induction k with
  | zero => simp [publicOrigins, Function.Injective]
  | succ k ih =>
      rw [publicOrigins, Multiset.nodup_cons, ih]
      calc
        (pub 0 ∉ publicOrigins (fun i : Fin k => pub i.succ) ∧
            Function.Injective (fun i : Fin k => pub i.succ)) ↔
            pub 0 ∉ Set.range (fun i : Fin k => pub i.succ) ∧
              Function.Injective (fun i : Fin k => pub i.succ) := by
          simp only [mem_publicOrigins, Set.mem_range]
        _ ↔ Function.Injective (Fin.cons (pub 0) (fun i : Fin k => pub i.succ)) :=
          Fin.cons_injective_iff.symm
        _ ↔ Function.Injective pub := by
          rw [show Fin.cons (pub 0) (fun i : Fin k => pub i.succ) = pub from
            Fin.cons_self_tail pub]

theorem closePublic_prefixes {k : ℕ} (pub : Environment k) (body : Process k) :
    (closePublic pub body).prefixes = body.prefixes := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simpa only [closePublic, Process.prefixes] using
        ih (fun i : Fin k => pub i.succ) (.restrict (pub 0) body)

theorem closePublic_origins {k : ℕ} (pub : Environment k) (body : Process k) :
    (closePublic pub body).origins = publicOrigins pub + body.origins := by
  induction k with
  | zero => simp [closePublic, publicOrigins]
  | succ k ih =>
      simpa only [closePublic, publicOrigins, Process.origins,
        Multiset.add_cons, Multiset.cons_add] using
        ih (fun i : Fin k => pub i.succ) (.restrict (pub 0) body)

private theorem extend_tail {k : ℕ} (pub : Environment (k + 1)) :
    Environment.extend (fun i : Fin k => pub i.succ) (pub 0) = pub := by
  funext i
  cases i using Fin.cases <;> rfl

theorem expose_closePublic {k : ℕ} (pub : Environment k) (body : Process k) :
    expose (closePublic pub body) Fin.elim0 =
      ⟨(expose body pub).active, publicOrigins pub + (expose body pub).allocated⟩ := by
  induction k with
  | zero =>
      have empty : pub = Fin.elim0 := by
        funext i
        exact Fin.elim0 i
      subst pub
      simp [closePublic, publicOrigins]
  | succ k ih =>
      rw [closePublic, ih]
      simp only [expose, extend_tail, publicOrigins, Multiset.add_cons, Multiset.cons_add]

/-- Assembly validation is equivalent to the existing closed source admission. -/
theorem valid_iff {k : ℕ} (pub : Environment k) (component peer : Process k) :
    Valid pub component peer ↔
      (closePublic pub (.parallel component peer)).prefixes.Nodup ∧
        (closePublic pub (.parallel component peer)).origins.Nodup := by
  rw [closePublic_prefixes, closePublic_origins]
  change Valid pub component peer ↔ (component.prefixes + peer.prefixes).Nodup ∧
    (publicOrigins pub + (component.origins + peer.origins)).Nodup
  constructor
  · intro h
    exact ⟨h.prefixes_unique, Multiset.nodup_add.mpr
      ⟨(publicOrigins_nodup_iff pub).mpr h.public_injective, h.origins_unique, h.public_private⟩⟩
  · rintro ⟨prefixes, origins⟩
    obtain ⟨publicUnique, privateUnique, disjoint⟩ := Multiset.nodup_add.mp origins
    exact ⟨(publicOrigins_nodup_iff pub).mp publicUnique, prefixes, privateUnique, disjoint⟩

/-- Finite validation uses the existing decidable closed-source uniqueness tests. -/
instance instDecidableValid {k : ℕ} (pub : Environment k) (component peer : Process k) :
    Decidable (Valid pub component peer) :=
  decidable_of_iff
    ((closePublic pub (.parallel component peer)).prefixes.Nodup ∧
      (closePublic pub (.parallel component peer)).origins.Nodup)
    (valid_iff pub component peer).symm

/-- Assemble the two open terms into an existing validated closed source. -/
def source {k : ℕ} (pub : Environment k) (component peer : Process k)
    (h : Valid pub component peer) : Source :=
  ⟨closePublic pub (.parallel component peer), (valid_iff pub component peer).mp h |>.1,
    (valid_iff pub component peer).mp h |>.2⟩

theorem source_initial {k : ℕ} (pub : Environment k) (component peer : Process k)
    (h : Valid pub component peer) :
    (source pub component peer h).initial = (initialCut pub component peer).erase := by
  change expose (closePublic pub (.parallel component peer)) Fin.elim0 = _
  rw [expose_closePublic]
  simp only [initialCut, Zipper.Cut.erase, expose, State.merge, add_assoc]

/-- Source-rooted raw words are exactly the erasures of zipper paths. -/
theorem path_iff {k : ℕ} (pub : Environment k) (component peer : Process k)
    (h : Valid pub component peer) (word : List Action) (after : State) :
    Scoped.system.Path word (source pub component peer h).initial after ↔
      ∃ events next, events.map Zipper.Event.action = word ∧
        Zipper.system.Path events (initialCut pub component peer) next ∧ next.erase = after := by
  rw [source_initial]
  exact Zipper.zip_path_iff (initialCut pub component peer) word after

end Minerva.Process.Scoped.Assembly

/-- info: 'Minerva.Process.Scoped.Assembly.mem_publicOrigins' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Assembly.mem_publicOrigins

/-- info: 'Minerva.Process.Scoped.Assembly.publicOrigins_card' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Assembly.publicOrigins_card

/-- info: 'Minerva.Process.Scoped.Assembly.publicOrigins_nodup_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Assembly.publicOrigins_nodup_iff

/-- info: 'Minerva.Process.Scoped.Assembly.closePublic_prefixes' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Assembly.closePublic_prefixes

/-- info: 'Minerva.Process.Scoped.Assembly.closePublic_origins' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Assembly.closePublic_origins

/-- info: 'Minerva.Process.Scoped.Assembly.expose_closePublic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Assembly.expose_closePublic

/-- info: 'Minerva.Process.Scoped.Assembly.valid_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Assembly.valid_iff

/-- info: 'Minerva.Process.Scoped.Assembly.instDecidableValid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Assembly.instDecidableValid

/-- info: 'Minerva.Process.Scoped.Assembly.source_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Assembly.source_initial

/-- info: 'Minerva.Process.Scoped.Assembly.path_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Minerva.Process.Scoped.Assembly.path_iff
