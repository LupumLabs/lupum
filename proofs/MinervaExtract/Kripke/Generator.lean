import Kripke.Exact
import MinervaOrder.SpineChecked

/-! Finite choice rows at the extracted callback boundary. The sequence contains
    enabled and disabled choices; only its end can produce `End`. Construction
    costs and finite reachability are separate from finite row exhaustion. -/

open Aeneas Aeneas.Std Result
open minerva MinervaOrder.Spine

namespace Kripke

variable {M I S A E V : Type}

/-- The length bound leaves an addressable exhaustion slot, including empty rows. -/
structure Generator (S A : Type) where
  roots : Slice S
  choices : S → Slice (Option (A × S))

namespace Generator

variable (g : Generator S A)

def initial (i : Std.Usize) : Option S := g.roots.val[i.val]?

def successor (s : S) (i : Std.Usize) : kripke.Successor S A :=
  match (g.choices s).val[i.val]? with
  | none => .End
  | some none => .Disabled
  | some (some (a, t)) => .Step a t

def system : LTS S A := ⟨fun s a t => some (a, t) ∈ (g.choices s).val⟩

theorem initial_none_iff (i : Std.Usize) :
    g.initial i = none ↔ g.roots.val.length ≤ i.val := by
  simp [initial]

theorem successor_end_iff (s : S) (i : Std.Usize) :
    g.successor s i = .End ↔ (g.choices s).val.length ≤ i.val := by
  unfold successor
  cases h : (g.choices s).val[i.val]? with
  | none => simp_all
  | some choice =>
    have hlt := (List.getElem?_eq_some_iff.mp h).choose
    cases choice <;> simp [Nat.not_le.mpr hlt]

theorem successor_step_iff (s : S) (i : Std.Usize) (a : A) (t : S) :
    g.successor s i = .Step a t ↔ (g.choices s).val[i.val]? = some (some (a, t)) := by
  unfold successor
  cases h : (g.choices s).val[i.val]? with
  | none => simp
  | some choice => cases choice with
    | none => simp
    | some pair => cases pair; simp

theorem initial_exhausts : ∃ i, g.initial i = none := by
  let i : Std.Usize := Usize.ofNatCore g.roots.val.length
    (by have := g.roots.property; scalar_tac)
  exact ⟨i, (g.initial_none_iff i).mpr (by simp [i])⟩

theorem row_exhausts (s : S) : ∃ i, g.successor s i = .End := by
  let i : Std.Usize := Usize.ofNatCore (g.choices s).val.length
    (by have := (g.choices s).property; scalar_tac)
  exact ⟨i, (g.successor_end_iff s i).mpr (by simp [i])⟩

/-- Callback agreement binds a generator to the implementation a run actually uses. -/
structure Binding (MI : kripke.Model M S A E) (model : M) : Prop where
  initial : ∀ i, MI.initial model i = ok (.Ok (g.initial i))
  successor : ∀ s i, MI.successor model s i = ok (.Ok (g.successor s i))

variable {g} {MI : kripke.Model M S A E} {model : M}

theorem Binding.root_iff (binding : g.Binding MI model) (s : S) :
    Root MI model s ↔ s ∈ g.roots.val := by
  constructor
  · rintro ⟨i, hi, _⟩
    rw [binding.initial] at hi
    have h : g.roots.val[i.val]? = some s := core.result.Result.Ok.inj (Result.ok.inj hi)
    exact List.mem_of_getElem? h
  · intro hs
    obtain ⟨n, hn, hs⟩ := List.mem_iff_getElem.mp hs
    let i : Std.Usize := Usize.ofNatCore n (by have := g.roots.property; scalar_tac)
    have hi : i.val = n := by simp [i]
    refine ⟨i, ?_, ?_⟩
    · rw [binding.initial]
      simp [Generator.initial, hi, List.getElem?_eq_getElem hn, hs]
    · intro j hj
      have hjn : j.val < g.roots.val.length := by omega
      refine ⟨g.roots.val[j.val], ?_⟩
      rw [binding.initial]
      simp [Generator.initial, List.getElem?_eq_getElem hjn]

theorem Binding.open_iff (binding : g.Binding MI model) (s : S) (i : Std.Usize) :
    Open MI model s i ↔ i.val ≤ (g.choices s).val.length := by
  constructor
  · intro ho
    by_contra h
    let j : Std.Usize := Usize.ofNatCore (g.choices s).val.length
      (by have := (g.choices s).property; scalar_tac)
    have hj : j.val = (g.choices s).val.length := by simp [j]
    obtain ⟨x, hx, hne⟩ := ho j (by omega)
    have he := (g.successor_end_iff s j).mpr (by omega)
    have hx' : g.successor s j = x := by
      have := hx
      rw [Slot, binding.successor] at this
      exact core.result.Result.Ok.inj (Result.ok.inj this)
    exact hne (hx'.symm.trans he)
  · intro hi j hj
    refine ⟨g.successor s j, binding.successor s j, ?_⟩
    intro he
    have := (g.successor_end_iff s j).mp he
    omega

theorem Binding.step_iff (binding : g.Binding MI model) (s : S) (a : A) (t : S) :
    (enumerated MI model).step s a t ↔ g.system.step s a t := by
  constructor
  · rintro ⟨i, hs, _⟩
    have he : g.successor s i = .Step a t := by
      rw [Slot, binding.successor] at hs
      exact core.result.Result.Ok.inj (Result.ok.inj hs)
    exact List.mem_of_getElem? ((g.successor_step_iff s i a t).mp he)
  · intro hs
    obtain ⟨n, hn, he⟩ := List.mem_iff_getElem.mp hs
    let i : Std.Usize := Usize.ofNatCore n (by have := (g.choices s).property; scalar_tac)
    have hi : i.val = n := by simp [i]
    refine ⟨i, ?_, (binding.open_iff s i).mpr (by omega)⟩
    rw [Slot, binding.successor]
    have hstep : g.successor s i = .Step a t := by
      rw [g.successor_step_iff]
      simp [hi, List.getElem?_eq_getElem hn, he]
    rw [hstep]

def Binding.exact (binding : g.Binding MI model) :
    Exact MI model g.system (· ∈ g.roots.val) :=
  ⟨binding.root_iff, binding.step_iff⟩

variable (g)

/-- The same finite rows supply the existing exact table checker. -/
def enumerator [DecidableEq S] [DecidableEq A] : Checked.Enumerator g.system where
  successors s := ((g.choices s).val.filterMap id).toFinset
  exact s a t := by simp [system]

/-- A proof-language instance of the extracted interface, not a Rust extraction claim. -/
def toModel [DecidableEq S] : kripke.Model Unit S A Empty where
  corecmpEqInst := { partialEqInst := { eq := fun a b => ok (decide (a = b)) } }
  initial _ i := ok (.Ok (g.initial i))
  successor _ s i := ok (.Ok (g.successor s i))

def binding [DecidableEq S] : g.Binding g.toModel () := ⟨fun _ => rfl, fun _ _ => rfl⟩

theorem eq_iff [DecidableEq S] (a b : S) :
    g.toModel.corecmpEqInst.partialEqInst.eq a b = ok true ↔ a = b := by
  simp [toModel]

theorem eq_sound [DecidableEq S] : EqSound g.toModel := by
  exact fun a b => (g.eq_iff a b).mp

theorem total [DecidableEq S] (II : kripke.Invariant I S V) (invariant : I)
    (holds : ∀ s, ∃ r, II.holds invariant s = ok r)
    (cancelled : ∃ b, II.cancelled invariant = ok b) : Total g.toModel II () invariant :=
  ⟨cancelled, holds, fun _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩, fun _ _ => ⟨_, rfl⟩⟩

end Generator
end Kripke

/-- info: 'Kripke.Generator.initial_none_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Kripke.Generator.initial_none_iff

/-- info: 'Kripke.Generator.successor_end_iff' depends on axioms: [propext, Classical.choice] -/
#guard_msgs in
#print axioms Kripke.Generator.successor_end_iff

/-- info: 'Kripke.Generator.successor_step_iff' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Kripke.Generator.successor_step_iff

/-- info: 'Kripke.Generator.Binding.root_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Generator.Binding.root_iff

/-- info: 'Kripke.Generator.Binding.open_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Generator.Binding.open_iff

/-- info: 'Kripke.Generator.Binding.step_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Generator.Binding.step_iff

/-- info: 'Kripke.Generator.Binding.exact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Generator.Binding.exact

/-- info: 'Kripke.Generator.enumerator' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Generator.enumerator

/-- info: 'Kripke.Generator.binding' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Kripke.Generator.binding

/-- info: 'Kripke.Generator.eq_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Generator.eq_sound

/-- info: 'Kripke.Generator.total' depends on axioms: [propext] -/
#guard_msgs in
#print axioms Kripke.Generator.total

/-- info: 'Kripke.Generator.initial_exhausts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Generator.initial_exhausts

/-- info: 'Kripke.Generator.row_exhausts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Generator.row_exhausts

/-- info: 'Kripke.Generator.eq_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms Kripke.Generator.eq_iff
