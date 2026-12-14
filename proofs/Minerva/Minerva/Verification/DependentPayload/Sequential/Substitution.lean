import Minerva.Verification.DependentPayload.Sequential.SubstitutionCheck
import DependentPayload.Sequential.Execution

/-! Accepted native construction represents substitution of pure Boolean inputs. -/

namespace DependentPayload.Sequential.Substitution

open Aeneas Aeneas.Std Result WP dependent_sequential Vav.Indexed
open MinervaExtract.ResultModel.State

/-- Each replacement denotes its corresponding component, including the head input. -/
def EncodesSubstitution {a b : Nat} (raw : Slice vav_core.core.Term) (σ : Vav.Indexed.Substitution a b) : Prop :=
  raw.val.length = a ∧ ∀ i : Fin a, ∃ g, raw.val[i.val]? = some g ∧ Encodes g (σ i)

theorem copy_identity (g : vav_core.core.Term) (depth remaining after : Usize) (target : vav_core.core.Term)
    (accepted : copyModel g depth remaining = (.Ok target, after)) : target = g := by
  induction g generalizing depth remaining after target with
  | Literal | Parameter =>
      obtain ⟨d, s, _, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      exact (core.result.Result.Ok.inj (congrArg Prod.fst accepted)).symm
  | Choose c y n ihc ihy ihn =>
      obtain ⟨d, s, _, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      obtain ⟨c', sc, hc, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      obtain ⟨y', sy, hy, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      obtain ⟨n', sn, hn, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      have hc := ihc d s sc c' hc
      have hy := ihy d sc sy y' hy
      have hn := ihn d sy sn n' hn
      simpa only [hc, hy, hn] using (core.result.Result.Ok.inj (congrArg Prod.fst accepted)).symm

theorem term_represents {a b : Nat} {raw : vav_core.core.Term} {g : Term a} (encoded : Encodes raw g)
    {replacements : Slice vav_core.core.Term} {σ : Vav.Indexed.Substitution a b}
    (reps : EncodesSubstitution replacements σ) (depth remaining after : Usize) (target : vav_core.core.Term)
    (accepted : termModel raw replacements depth remaining = (.Ok target, after)) :
    Encodes target (g.substitute σ) := by
  induction encoded generalizing depth remaining after target with
  | literal v =>
      obtain ⟨d, s, _, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      cases core.result.Result.Ok.inj (congrArg Prod.fst accepted)
      exact .literal v
  | parameter index bound =>
      obtain ⟨d, s, _, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      obtain ⟨g, found, encoded⟩ := reps.2 ⟨index.val, bound⟩
      simp only [found] at accepted
      rw [copy_identity g depth s after target accepted]
      exact encoded
  | conditional hc hy hn ihc ihy ihn =>
      obtain ⟨d, s, _, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      obtain ⟨c, sc, hc, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      obtain ⟨y, sy, hy, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      obtain ⟨n, sn, hn, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      cases core.result.Result.Ok.inj (congrArg Prod.fst accepted)
      exact .conditional (ihc d s sc c hc) (ihy d sc sy y hy) (ihn d sy sn n hn)

theorem source_represents {a b : Nat} {i j : RetainedSource.Stage} {raw : Source}
    {p : RetainedSource.Command a i j} (rep : Represents raw p)
    {replacements : Slice vav_core.core.Term} {σ : Vav.Indexed.Substitution a b}
    (reps : EncodesSubstitution replacements σ) (depth remaining after : Usize) (target : Source)
    (accepted : sourceModel raw replacements depth remaining = (.Ok target, after)) :
    Represents target (p.substitute σ) := by
  induction rep generalizing depth remaining after target with
  | identity | collect | select | advance =>
      obtain ⟨d, s, _, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      cases core.result.Result.Ok.inj (congrArg Prod.fst accepted)
      constructor
  | sequence hp hq ihp ihq =>
      obtain ⟨d, s, _, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      obtain ⟨p, sp, hp, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      obtain ⟨q, sq, hq, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      cases core.result.Result.Ok.inj (congrArg Prod.fst accepted)
      exact .sequence (ihp d s sp p hp) (ihq d sp sq q hq)
  | branch encoded hp hq ihp ihq =>
      obtain ⟨d, s, _, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      obtain ⟨g, sg, hg, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      obtain ⟨p, sp, hp, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      obtain ⟨q, sq, hq, accepted⟩ := (andThen_ok _ _ _ _).mp accepted
      cases core.result.Result.Ok.inj (congrArg Prod.fst accepted)
      exact .branch (term_represents encoded reps d s sg g hg) (ihp d sg sp p hp) (ihq d sp sq q hq)

private theorem bind_success {A B : Type} (r : Result A) (f : A → Result B) (b : B)
    (accepted : (do let a ← r; f a) = ok b) : ∃ a, r = ok a ∧ f a = ok b := by
  cases r with
  | fail | div => cases accepted
  | ok a => exact ⟨a, rfl, accepted⟩

theorem build_total (program : Program) (replacements : Slice vav_core.core.Term)
    (captures remaining : Usize) : ∃ result, substitution.build program replacements captures remaining = ok result := by
  rw [substitution.build]
  simp only [core.slice.Slice.is_empty, bind_tc_ok]
  by_cases empty : replacements.val.length = 0
  · simp [empty]
  · have nonempty : ¬ replacements.length = 0 := empty
    simp only [nonempty, decide_false, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨count, counted, _⟩ := spec_imp_exists
      (Usize.sub_spec (x := replacements.len) (y := 1#usize) (by simp; omega))
    rw [counted, bind_tc_ok]
    split
    · exact ⟨_, rfl⟩
    · obtain ⟨r, after, checked, _, _⟩ := check_total replacements captures remaining
      rw [checked, bind_tc_ok]
      cases r with
      | Err e => exact ⟨_, rfl⟩
      | Ok u =>
          simp only [core.result.Result.Insts.CoreOpsTry.branch]
          exact ⟨_, source_exact _ _ _ _⟩

theorem build_stages {program : Program} {replacements : Slice vav_core.core.Term}
    {captures remaining after : Usize} {target : Source}
    (accepted : substitution.build program replacements captures remaining = ok (.Ok target, after)) :
    ∃ middle, substitution.check_replacements replacements captures remaining = ok (.Ok (), middle) ∧
      sourceModel program.source replacements 32#usize middle = (.Ok target, after) := by
  rw [substitution.build] at accepted
  obtain ⟨empty, _, accepted⟩ := bind_success _ _ _ accepted
  cases empty with
  | true => cases accepted
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at accepted
      obtain ⟨count, _, accepted⟩ := bind_success _ _ _ accepted
      split at accepted
      · cases accepted
      · obtain ⟨⟨r, middle⟩, checked, accepted⟩ := bind_success _ _ _ accepted
        cases r with
        | Err e => cases accepted
        | Ok u =>
            simp only [core.result.Result.Insts.CoreOpsTry.branch] at accepted
            cases u
            exact ⟨middle, checked, Result.ok.inj ((source_exact _ _ _ _).symm.trans accepted)⟩

theorem build_source {program : Program} {replacements : Slice vav_core.core.Term}
    {captures remaining after : Usize} {target : Source}
    (accepted : substitution.build program replacements captures remaining = ok (.Ok target, after)) :
    ∃ middle, sourceModel program.source replacements 32#usize middle = (.Ok target, after) := by
  obtain ⟨middle, _, built⟩ := build_stages accepted
  exact ⟨middle, built⟩

theorem build_represents {a b : Nat} {i j : RetainedSource.Stage} {program : Program}
    {p : RetainedSource.Command a i j} (rep : Represents program.source p)
    {replacements : Slice vav_core.core.Term} {σ : Vav.Indexed.Substitution a b}
    (reps : EncodesSubstitution replacements σ) {captures remaining after : Usize} {target : Source}
    (accepted : substitution.build program replacements captures remaining = ok (.Ok target, after)) :
    Represents target (p.substitute σ) := by
  obtain ⟨middle, built⟩ := build_source accepted
  exact source_represents rep reps 32#usize middle after target built

theorem build_executes {a : Nat} {program : Program} {p : RetainedSource.Command a .start .advanced}
    (rep : Represents program.source p) (captures : Slice Bool)
    {replacements : Slice vav_core.core.Term} {σ : Vav.Indexed.Substitution a (captures.val.length + 1)}
    (reps : EncodesSubstitution replacements σ) {remaining after : Usize} {target : Source}
    (accepted : substitution.build program replacements captures.len remaining = ok (.Ok target, after))
    (head : Bool) (effectWork : Usize) :
    Program.run ⟨target, captures⟩ head effectWork =
      Chronological.map RetainedSource.eraseAdvanced ExecutionError.Effect
        (RetainedSource.execute (σ.inputs (head, Dispatcher.captureEnv captures)) p () effectWork) := by
  rw [program_executes captures (build_represents rep reps accepted), RetainedSource.execute_substitute]

end DependentPayload.Sequential.Substitution

/-- info: 'DependentPayload.Sequential.Substitution.EncodesSubstitution' depends on axioms: [propext] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Substitution.EncodesSubstitution
/-- info: 'DependentPayload.Sequential.Substitution.copy_identity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Substitution.copy_identity
/-- info: 'DependentPayload.Sequential.Substitution.term_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Substitution.term_represents
/-- info: 'DependentPayload.Sequential.Substitution.source_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Substitution.source_represents
/-- info: 'DependentPayload.Sequential.Substitution.build_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Substitution.build_total
/-- info: 'DependentPayload.Sequential.Substitution.build_stages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Substitution.build_stages
/-- info: 'DependentPayload.Sequential.Substitution.build_source' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Substitution.build_source
/-- info: 'DependentPayload.Sequential.Substitution.build_represents' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Substitution.build_represents
/-- info: 'DependentPayload.Sequential.Substitution.build_executes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms DependentPayload.Sequential.Substitution.build_executes
