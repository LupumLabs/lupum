import Vav.Funs

open Aeneas Aeneas.Std Result
open vav_core

namespace Vav.Owned

theorem arity_eq (program : owned.Program) :
    arity_owned program = ok program.arity := rfl

theorem first_eq (program : owned.Program) :
    first_owned program = ok (program.first, program.argument) := rfl

theorem then_eq (program : owned.Program) :
    then_owned program = ok (program.«then», program.body) := rfl

def quotePure : owned.Pure → owned.Argument
  | .Constant bit => .Constant bit
  | .Parameter index => .Parameter index

def quoteBody : owned.Body → owned.Argument
  | .Pure argument => quotePure argument
  | .CursorParity => .CursorParity .AfterFirst

/-- Owner variables denote successive binders, not physical resource slots. -/
def quote (program : owned.Program) : owned.Source :=
  { arity := program.arity,
    first := ⟨.Input, program.first, quotePure program.argument⟩,
    «then» := ⟨.AfterFirst, program.«then», quoteBody program.body⟩,
    result := .AfterSecond, cursor := .AfterSecond }

def PureScoped (arity : Nat) : owned.Pure → Prop
  | .Constant _ => True
  | .Parameter index => index.val < arity

def BodyScoped (arity : Nat) : owned.Body → Prop
  | .Pure argument => PureScoped arity argument
  | .CursorParity => True

def Scoped (program : owned.Program) : Prop :=
  program.arity.val ≤ 8 ∧ PureScoped program.arity.val program.argument ∧
    BodyScoped program.arity.val program.body

theorem admit_quote (program : owned.Program) (scope : Scoped program) :
    owned.Program.admit (quote program) = ok (.Ok program) := by
  have bound : ¬ program.arity > 8#u8 := by simpa using Nat.not_lt.mpr scope.1
  rcases program with ⟨arity, first, argument, second, body⟩
  cases argument <;> cases body with
  | Pure tail =>
    cases tail <;>
      simp_all [Scoped, PureScoped, BodyScoped, quote, quotePure, quoteBody,
        owned.Program.admit, owned.pure, core.result.Result.Insts.CoreOpsTry.branch]
  | CursorParity =>
    simp_all [Scoped, PureScoped, BodyScoped, quote, quotePure, quoteBody,
      owned.Program.admit, owned.pure, core.result.Result.Insts.CoreOpsTry.branch]

theorem admit_sound (source : owned.Source) (program : owned.Program)
    (accepted : owned.Program.admit source = ok (.Ok program)) :
    source = quote program ∧ Scoped program := by
  unfold owned.Program.admit at accepted
  repeat' first
    | simp_all [owned.pure, quote, quotePure, quoteBody, Scoped, PureScoped, BodyScoped,
        core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | split at accepted
  all_goals subst program
  all_goals rcases source with ⟨arity, ⟨fo, fop, fa⟩, ⟨so, sop, sa⟩, ro, co⟩
  all_goals simp_all

theorem admit_iff (source : owned.Source) (program : owned.Program) :
    owned.Program.admit source = ok (.Ok program) ↔ source = quote program ∧ Scoped program := by
  constructor
  · exact admit_sound source program
  · rintro ⟨rfl, scope⟩
    exact admit_quote program scope

/-- Rejection is a returned domain result; checking cannot panic or diverge. -/
theorem admit_total (source : owned.Source) :
    ∃ result, owned.Program.admit source = ok result := by
  unfold owned.Program.admit
  repeat' first
    | simp_all [owned.pure, core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
    | split

end Vav.Owned

/-- info: 'Vav.Owned.arity_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Owned.arity_eq

/-- info: 'Vav.Owned.first_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Owned.first_eq

/-- info: 'Vav.Owned.then_eq' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Owned.then_eq

/-- info: 'Vav.Owned.quotePure' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Owned.quotePure

/-- info: 'Vav.Owned.quoteBody' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Owned.quoteBody

/-- info: 'Vav.Owned.quote' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Owned.quote

/-- info: 'Vav.Owned.PureScoped' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Owned.PureScoped

/-- info: 'Vav.Owned.BodyScoped' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Owned.BodyScoped

/-- info: 'Vav.Owned.Scoped' does not depend on any axioms -/
#guard_msgs in
#print axioms Vav.Owned.Scoped

/-- info: 'Vav.Owned.admit_quote' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Owned.admit_quote

/-- info: 'Vav.Owned.admit_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Owned.admit_sound

/-- info: 'Vav.Owned.admit_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Owned.admit_iff

/-- info: 'Vav.Owned.admit_total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Vav.Owned.admit_total
